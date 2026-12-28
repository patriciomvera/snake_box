import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xee1cc33837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd159b244)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xea1941a825)) (.fork (leaf 0x17a2844e895) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x103e003fe)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x14224446889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1298a2)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xb155b2b4)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11c63126e)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63dc79873)) (.fork (leaf 0x19224444809) (leaf 0x145683286))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x12689c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3345688d)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x110619268)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf8dea25a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x11e88c)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12be50278)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd85a9248)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xee19c2b847)) (.fork (leaf 0x17e2844f89b) (leaf 0x2bf))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10a60d418)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2744c895) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf05d9256)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb956b236)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13a8c4)) (leaf 0x1f636c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2744680d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe3dc024e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1722dc5a8b3)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11562326a)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b62744d893) (leaf 0x152874))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfedf63ea)) (leaf 0x1a2334658c5))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x120890)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x133e6027c)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 18 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 37 5 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d239454869)) (.fork (leaf 0x1021e43b875) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd4da2246)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0xea1cc1a833)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x107607262)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x13625449883) (leaf 0x14a864))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xecdd2254)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xb5563234)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x139842)) (leaf 0x1be3746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f63cc59873)) (.fork (leaf 0x15a2744688b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe0dba24c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x14227c4e89b)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1358ba)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x14620c11803)) (.fork (leaf 0x1b22644a889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xfbdf03de)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11f88e)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12fe5827a)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 24 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 17 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x12622c41803) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdbdb035e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x20238440861)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10d613424)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x4e01c)) (.fork (leaf 0x13e2644b893) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xf45e1258)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13b8c6)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19e27c4788b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe65c5388)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1a233c668cb)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11862926c)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xee15c1b817)) (.fork (leaf 0x1b627c4d88b) (leaf 0x154878))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x101dfc260)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0xcd593242)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x13666527e)) (leaf 0x1ca38c62865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 38 3 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23a4728c9)) (.fork (leaf 0xee19c2b837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xd2d9e33a)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x13a2544681d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x105e04262)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a228448889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xeadce252)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb355f2bc)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x11e635270)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x11e23445883) (leaf 0x146685286))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xdfdb824c)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba3544e895)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x11161b268)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722644b889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfadee25c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xc3d802fe)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x12de54278)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3dc3f8780ef1d43986706e)) (.fork (leaf 0x1021fc3b83f) (leaf 0x142854))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12581a)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a233c2884f)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10c611266)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x5)) (.fork (leaf 0x1aa2744a815) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xf25dd256)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xbc5712e0)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x10a16d) (leaf 0x125e44274)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x128820)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ba354668c5)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x116e2626c)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62744d81b) (leaf 0x153876))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xffdf83ee)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcb58f240)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x134e6227c)) (leaf 0x1d239471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(bitC h 53 0 4 (by decide)),(inc h 33 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 37 7 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfa1ec3583b) (leaf 0x141852))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd65a5348)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xda19426845)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x2b7))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10960b414)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x110a1f)) (.fork (leaf 0x1aa2644a893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xae15429813) (leaf 0xee5d53a8)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x11b806)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x12263d272)) (leaf 0x1be36c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15a2744888d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xe2dbe24e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x17a2d4568a5)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11462126a)) (leaf 0x1e636c69853)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x15222414809)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x12f82e)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc758730c)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13e84c)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 25 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 32 5 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1f63d4798b3)) (.fork (leaf 0x18624c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdcdb2362)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023f44087d)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x10e615428)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x6a054)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x12d8aa)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xc05792f0)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x108a0f) (leaf 0x129e4c276)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x19e27c4780f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe75c738c)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11a62d26e)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15587a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x102dfe3fa)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xcf597242)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x108175) (leaf 0x1376674cc)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 23 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(prev h 38 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e23a4728a9)) (.fork (leaf 0xfe1dc33857) (leaf 0x1408d0))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd1d9c336)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2844e81d) (leaf 0x1568fc))) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x1318b2)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a224446889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe9dcc252)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xb255d2b8)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x102169) (leaf 0x1388c0)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1ee3cc71873)) (.fork (leaf 0x19226444809) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xdf5b724c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de33c5788f)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xd219422825) (leaf 0x110e1a268)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x2402803004003004)) (.fork (leaf 0x13225c4a889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12e82c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xc357f23c)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x12ce52278)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(bitC h 51 0 0 (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1021f43a86d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd95ab248)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xda1ac2684b)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xd619431823) (leaf 0x10ae0e41a)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2023e478881)) (.fork (leaf 0x1aa2d44c895) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf15db256)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xba56d236)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x125643274)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f23d4798d5)) (.fork (leaf 0x19a2b44680d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe45c124e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3cc5b8b3)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13683c)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62744d88b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xff5f73ec)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0xca58d240)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x13466127c)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 33 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1021e43a869) (leaf 0x13be70280))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd5da4246)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1722dc1c837)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x2b3))) (.fork (.fork (leaf 0x10aa13) (leaf 0x108e0a264)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x13a2644a893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xae15429843) (leaf 0xeddd4254)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xb6565234)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x12163b272)) (leaf 0x1f63746d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2b44688b) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x12781e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1be36c4f89b)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x113e2026a)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x12222408809)) (.fork (leaf 0x1b22844c889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xfcdf225c)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc6d8623e)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x130e5a27a)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 32 3 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x18622c41803) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdc5b1360)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023c440871)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10de14426)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x5702e)) (.fork (leaf 0x16e27c4c897) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xf55e3258)) (leaf 0x38c3986b0ce19031c43046))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xbf57723a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x128e4a276)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1478de))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe6dc638a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be36c678cb)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13783e)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1025fd3f8)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xce595242)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x136e664ca)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(prev h 38 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f23a472869)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x123896)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1622b41882d)) (.fork (leaf 0x17a2744681d) (leaf 0x1578fe))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x106605262)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3ec798db)) (.fork (leaf 0x340580a012223846010) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe214426811) (leaf 0x12a824)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xb4561234)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x11f637270)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f63cc71873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x144858))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xe05b924c)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1be35c4f897)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x111e1c268)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x11620c05803)) (.fork (leaf 0x1422644a889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xfb5ef3dc)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc4d82302)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13d8ca)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023c4778e9)) (.fork (leaf 0x2022043f87d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xdb5af24a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xea1cc2a853)) (leaf 0x13e26c4b81f)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10ce12422)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x7)) (.fork (leaf 0x10e195) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x12c8a8)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x126e46274)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe5dc4250)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3946a8c5)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11762744c)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b627c4d893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x130830)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x121812)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x13f84e)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 33 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3946686d)) (.fork (leaf 0xf61cc3583b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x124898)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbe15c27847)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x2bb))) (.fork (.fork (leaf 0xce19431843) (leaf 0x109e0c416)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2744a893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12b826)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb8569236)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x12363f272)) (leaf 0x1f636c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x14585a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe35bf24e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x17e2dc578a7)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x114e2226a)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4e89b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xfe5f525e)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc8589310)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x13365f27c)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 32 7 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 37 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x13224444809) (leaf 0x1438d6))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xdd5b3364)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x17a2b44e88d)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1348b8)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x72064)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf7de825a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xc157b2f4)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x13c848)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x14224447889) (leaf 0x148860))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3cc728e3)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x11b62f26e)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x14227c1081f)) (.fork (leaf 0x13a26c4681d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1035ff3fc)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x122894)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x137e684ce)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e23a4728c9)) (.fork (leaf 0xee1cc2b837) (leaf 0x140850))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd1d9c244)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xde19c17827)) (.fork (leaf 0x1422744a81d) (leaf 0x15687c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x131832)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23dc798b7)) (.fork (leaf 0x16224446889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe95cb252)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xb1d5c2b6)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x138840)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x15226444809) (leaf 0x145683504))) (.fork (.fork (leaf 0xda14426845) (leaf 0xdedb624c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x17e2bc4f88f)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x110619430)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x610a212422843084)) (.fork (leaf 0x16e27c4b817) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf95eb25a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc2d7e23c)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x12c651278)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 16 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e23bc678af)) (.fork (leaf 0x102a03) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd8daa248)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xa213c2684b)) (.fork (leaf 0x14227c4d81f) (leaf 0x63e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10ae0e264)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023f478881)) (.fork (leaf 0x1aa2744c895) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xf0dda256)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xb9d6c236)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x124e42274)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19a2744680d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe3dc037e)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3cc5a8b3)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x115623444)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762744d88b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xff5f725e)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0x10813f) (leaf 0xc9d8c240)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x133e604be)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 18 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 33 3 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 3 (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 37 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1021e43b839) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd55a3246)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1328b4)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x107151) (leaf 0xed5d3254)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xb5d64234)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1398c2)) (leaf 0x1f637c6e8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e638c69873)) (.fork (leaf 0x19a2744688b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe0dba372)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ba36c4e89b)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11361f26a)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x18620c21803)) (.fork (leaf 0x1722844c889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xfc5f13e0)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xc658523e)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13065927a)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 10 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x14622c41803) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xd219c32863)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10de14266)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x5602c)) (.fork (leaf 0x16e2644b893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xf4de2258)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0x11d88a)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x128649276)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe6dc6250)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ba36c668cb)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x118e2a26c)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x4207c0e81b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1025fd260)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xcdd94242)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x136e6627e)) (leaf 0x1ea394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 34 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 23 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 38 4 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x105145) (leaf 0x123816)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17a2744a81d) (leaf 0x15787e))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x105e04406)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1a22c448889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc214426811) (leaf 0xeb5cf252)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x11a804)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x11ee36270)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f63cc718b3)) (.fork (leaf 0x13623445883) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xdfdb836e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x17e2dc4f897)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x11161b434)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b22644b889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xfb5ef25c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xc4581300)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13d84a)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1161ef)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12589a)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xb215c2a853)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10ce12266)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x85)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x14c868))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x12c828)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xbcd722e2)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x126645274)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19e27c4888f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1288a0)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da394668c5)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11762726c)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xea1541a815)) (.fork (leaf 0x17627c4d893) (leaf 0x1538f6))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1005f93f0)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xcbd9031e)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x134e624c2)) (leaf 0x1da394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 33 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 37 7 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da394668ad)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x124818)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xea1942a845)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x2b9))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x109e0c264)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2744a893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xeedd63aa)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb7d68236)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x122e3e272)) (leaf 0x1f637c6d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2744888d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da394568a5)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x114621440)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19222424809)) (.fork (leaf 0x13e2744d893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12f8ae)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc7d8830e)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x132e5e27c)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 32 6 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 37 3 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f63d479873)) (.fork (leaf 0x18628c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xdd5b324a)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023fc4087f)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x134838)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x6d05a)) (.fork (leaf 0x16e27c4b893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf75e725a)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xc0d7a2f2)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x12a64d276)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe7dc8250)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f63cc6d8d3)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11ae2e26e)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1422741081d)) (.fork (leaf 0x1422744d895) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1035ff260)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x122814)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x137e6827e)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 20 3 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 38 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e23a472869)) (.fork (leaf 0xfe1dc33837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd259d338)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x10215d) (leaf 0x105603262)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16228448889) (leaf 0x149862))) (.fork (.fork (leaf 0xe214426849) (leaf 0xea5cd252)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xb2d5e2ba)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x11de34270)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1922a444809) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xdf5b736c)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x17a2d44e895)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x110e1a432)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x640a813024043084)) (.fork (leaf 0x1422644b889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12e8ac)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc357f2fc)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x12d653278)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 2 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1de33c5786f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd9dac248)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xde1ac2784b)) (leaf 0x14227c4b81f)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x133836)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2023c460881)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xf1ddc256)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xbbd702de)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x10616d) (leaf 0x125643484)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x13e2444788b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe45c1380)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f63cc5d8b3)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1368bc)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xffdf825e)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xcad8e240)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x1346614c0)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(bitC h 53 0 2 (by decide)),(prev h 33 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13be704de))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xd5da4346)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x20230440841)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x2b5))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x10960b264)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x10ea1b)) (.fork (leaf 0x16a2644a893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xee5d5254)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb6d66234)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x121e3c272)) (leaf 0x1f63746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2344580d) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe25bd24e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f636c5d89b)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x113e2043e)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1322240c809)) (.fork (leaf 0x1b22e44c889) (leaf 0x151872))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xfcdf23e2)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc758723e)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13165b27a)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 32 4 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 36 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ee3d479873)) (.fork (leaf 0x14624c41803) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdcdb224a)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023e440879)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x10e615266)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x6704e)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xf5de4258)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xbfd782ee)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x12964b276)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15e27c4780f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe75c7250)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ba36c6a8d3)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1378be)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x102dfe260)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xced96242)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x13766727e)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 19 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(prev h 4 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 38 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d239464869)) (.fork (leaf 0x106a0b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xae12423843) (leaf 0xd45a1246)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ba2744681d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x106e06262)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x12e25449883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12a8a4)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xb4d62234)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x11fe38270)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f63cc69873)) (.fork (leaf 0x15a2444688b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe05b9370)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee35c5b897)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x111e1c436)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x12620c09803)) (.fork (leaf 0x1722644a889) (leaf 0x150870))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xfbdf025c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x11f80e)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f65727a)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 1 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x2022043f861) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdbdb024a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xee1cc2b853)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10d613266)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x87)) (.fork (leaf 0x10f195) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xf3de0258)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xbdd742e6)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13b846)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15e27c4788b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe65c5250)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be35c678c7)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x117e2826c)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x13e25c0f817)) (.fork (leaf 0x17627c4d88b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1308b0)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x121892)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x13f8ce)) (leaf 0x1ca38c628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 12 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3945686d)) (.fork (leaf 0x1f61ec3983b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd7da8248)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4d897) (leaf 0x2bd))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10a60d264)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023fc78881)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12b8a6)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb8d6a236)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13a844)) (leaf 0x1f636c6989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe35bf37c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1622bc568ab)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x114e22442)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xfedf625e)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x120810)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13365f4bc)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 37 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x15224444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x12681c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba3344e88d)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x10fe18268)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x79072)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf85e925a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11e80c)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x13c8c8)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1a224447889) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe214427811) (leaf 0x129822)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xb0d5a2b2)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11be3026e)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x15a29416825)) (.fork (leaf 0x17a2744d81d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x103e00260)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xd0d9a244)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x13866927e)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 23 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 38 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1636119841e8b17036406d84288b13100c1e64587879a1616150829f083d160e38888b687431d941d087688b0322c417e806b016d15fe1358271085115966898d22890f121c5ce4563890e2e6a2b0c4871731157e2438b968aa7121c5ca444388862ada2a8c443156914ae2218ab28a53110c558452788862aba223c447155114962238aa68a1b111c5524505888e2a8a27fc4471541112e2258a8a89df112c54444eb88962a1a271c44b150913762258a8289af002c53d44d588fe2892269c47f1445134623f8a20899f11fc50f44cd83da280a230c46113e5132e23089f088f711ec4f2448188f6278a224c9d5090211244e344c98902270a263c8af0d6912ae45584aa821f22b40874089915a0222022c8ad008913163dd88ba894322ec3d289750f51126e43984a70c2512561178390892322d42e389450b89123e27988930ca9122e45b83b1043a0972244c5510aa6232a047c08f083d121e5c880011725121631d863d0c7e1904216847d8e621cd4465445b916616d449e85b288af27ec4fe84a8889729fc2198a80888f2a7454f810d8afe043445a4445951a23fc5474139957204c609881391166165c45a4443955610dc55641ef94d629a451f88fb1481030e0618a548017002c5328a550882002c229847f14ca07bc50a8a25146e002c23f81ed14ca07bc5338a4d149e28fc5208a33144612145094441945223e451541ef94aa282c4778a0c8017121c0f7847f144e114c50c847d141211844fc84450886111c22584570882002c6908d1f1311002e0058996888311044d2445788ae26ba225c44b1379111e22389cc8887110c4ee444588b627aa0f7c47f08a607b4230847b147628f45158a25142a285c5068a0513e627942448449088a27144e389c1136a07bc4d9448993aa14ac4e8448788fe114c0f68a5114a628fc5208483146e289450b8485940627ec47489fc8907290451f8a2911ee28aa240c481136210bc4d94481888a26d223fca1b086a2872229c1ed08fa281a0f6c47f0902114c224844513ae27644e889c5138e27044da81ed1365120623d89e688ff11844fa447d88fa11ec22d89e888fb11844fb447b93be000c4f0446193da10c44f7445b8886114c4ed4443888e110c4e544478896111c4dd444b88ae112c4d6445788ae116c68f8d1d130d116e005899488af11044d14453888611244e44443888e110c4dc44478896111c4d5444b8896114c68e8d1b1309114e0058992889711044d04449888611144db4443888e110c4d44447888e112468d8d19130511260058990888f11044cf44458886269c22284471a2e34544bf444780162632222c4411335110e22184451a32345c4c044458016263a221c99d088322b44cc400b9152262a004c0091276002a21fc0091272002a21ec009126e002a21dc009126a002a21cc0091262002a003c009122e002a002c00511b6001a21bc00511b2001a21ac00511ae001a001c00511aa001a000c00111a6000a219c00111a2000a218c001119e000a217c001119a000a216c8af1156231a214c8ad11522312212c8ab115e230a20fc8a9115a230220cc00b114e002220ac00b114a0022209c00b11460022208c00b114200221f9c00b113e00221ecc88b00150f1e416800a877f1f8400543bd8d9e001a1ddc6cd000d0ea6365800687471b2400343a18d8e001a1c2c6c5000d0e0e3618006868f1b0400343458d7e001a18bc6bd000d0c56347800286031a3400142e78d16000a16bc68900050b563438002859f1a1400142c98b1a001a163c589000d0b162c280068587160c00342c18b02001a15fc56500050ade2b18002856b157c00142ad89ae001a155c4d5000d0a8e2698006853b1344003429b899e001a12dc4cd000d09262658006848b1324003422b898e001a114c4c5000d089e2488002844b123c00142238916001a110c489000d083e2438006841b121400342078906001a0ffc481000d07ce23f800683e311f400341ef8896000a0f6c449000507ae00384470009079e003844500090796003844300090716003844100090656003843f00090646003843d0009063e001843b0001061600184390001060e0018437000105a60018435000104fe0018433000104ce0018431000104b6004842f001504ae004842d001504a62148008824b10940044123882a0022090c4130011047e2088008823b0efc004411b8776002208cc3170011045e1158004820f08a400240f9844a001207ac1f3000103ce0f7800081e307b400040ef83d60002068c1e7001103360f28008813f0494002409d8246001204dc1210009026608f8004812f0474002409582360012049c1190009024608b8004811f03cc000408d81e20002043c0ef000101e604f800480e70274002407181360012033c0990009017e04b800480bb0254002405b8126001202cc0910009015e047800480ab0234002405380be0002028c05d0001013e02d8000809b0164000404b80ae001201fc055000900e60298004806f01440024033809e0012015c04d000900a60258004804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800f0005) (q (ReplayFast.packedGroup 6 0x26fc47089c0926b134452a89171162290452280a908f5110651f8a45088211ea054ca29015228aa498c2370472107a496c8bb0f4625cc3d445d195da174457746898d1222f2389c8b70fae1b4c3894325864a107a20dc009083610aa226c42f0daa11cc22647858f0a1e2c46548f191e2274a268c4d114b90f8e1f18ce692370f8c672491789a2297a22bc45713fd15762ae8a0e92271a943e38764922305c4480817492071a943b648ff980609cc60246439676190c59e4781989a1e0462746499676192459e45bd916a11d441185bc91fb08ec3d248fb96ee19ec5ba48f996922cec48a8b3c91ef300c38f8c0491e71e1c46548678986021431647df916202dc47980b48efb000414a88c68e8308741b446cf894a1f1c2d2c5e10fbe10b227dc8bf0d7e232c433885a89af22ec2cd87a889a722f410283f106a513363be87791195120e2d288be88ff22c405f88df0175114e26086728897115437a416182c6058420f4447898214ca222c6cf117d07fe0ff82210de5110e23a847704c7098c45b4283876e22b2080c42f089903fe07f8101116507b63a287410849030e6018283180902ce45d87a712ee1e8a005c44511ee110c22384611536112c26984cd001607b4229847f14f629a453e8a290906030c5158a2914d629a44fd89fd016613ec45840c39406285c0618a2b14d6147c50640c3944a284c5118a39149a030c53044cd899a28cc26b81ef1491134e26b81ef09a62934531800b14f923de09c8ac2888b2b5c56a88f7158a111456348f788c22a5c292855109df04e4560446189de23dc2688a6308c2134c52748f794f2134452e8a5514ee29ac47e8a6889a311845258a49090611ee2248a2e88c311242668a348893134447b88f908c211ec478844891f3115c50048f78aba2842478c8f1139e11e44e848f1916e23c44e88477139d23c645a89d10086273a477cb83000e2e12474cbbd000a2efa46dc8bb179608ec5e648d998e60c3c63a47cb8f9622f4660881d197d1f2e65f839d19810f8e3e58ce307c633823e5c7cb117d235e681843f1a09135668580091a19134e2668a3909aa15742298a14899b134c46b84570999235e2ae8a1288af27ec22b88b100ee27f246acbb1043e2eba469c8bd063219fa0d7cb3b035e2cf22aeca0b098628322adca6914d615742ad842c80db01b403048d1917e22ec42a87a50db21af2467c42d086a10a2466c7bf08be1b5c37a48c7842e08dc0fa48c588b216da3efc69f0df91c86390872708591aee3ef86ba854712d429a82a30c650b0645a85c10582088c21648c384920aac29a42c1916a16f416085c0918322d433b857d0b791e366268c4f0f1912561d8849487c70f8c45cc3e7117922be45b857f085200ec13048ad843a0d7a2d8c5b1116522ae45b830d007a0972438c74711750f9e43883e7117d229e29b822b114b150c21648a3872a0e7c46445198a3222c2450c58b085200c4060489f87d6067c0b8488b86e20dcc2144335815602b420f4333866a0ccc20f4739916e0c3c133472f8e5e1ce421648798d4a1ed43a186df90da1d9211dc6df047622da43bc76912da1daa115c537045614ca43ac095013e0d92435c3df06420f5a3fbc7f711791ea63d488ba909f067421448358b2e0b74416c7890f1e10b240fc8bb0f56255c3d6481982de23940b945bd8b7a22d2409c21506e21fc61b4890306c50f4614b83d08fc31f343ea88ca8bcf085417982dc834b2cec0d28b3c8bcb179c2f288ca8d031d5c34047dd8dae10923e7c8bb0eaa1b5c3d247cb99c2338c43a47c98c9e232a3ddcaf31611068659d81a116791e663eb87ae87ab0c6c1ea4569916617242c885690b651e4e2be862c8d7f220c35f47918ada159a3acc22904b614e23a8cccf08763342376c8bb0f7e1bb23a6c22904b614fa39ac6d30f550bb662682ed189d1cc6216869f0ed91c5644188870d1d1c466138c388e0f31f421c8c7e8dcb33b437246f1864e0f32377c92d07a51bb645d84df0da61eac356c97b0d5910f621e8cf68dcb10f467a430f8fba0c3c45b43d587be0f52367c3d512220f32366c6cd0a7116ee1d183bb0de516e645985b90b7616c2366c9430a75136e26d849287a30f7c1e846cb864222f208ac3b902291b2645d84e711261ea2363c5cb0b9e232a362ccab06ea32b2361c715128a1c4a349c6f512e21bca21eccf1087a33ca303c6d70eaa1a4c34846058c0e181421246c18a66254429a43d98d6a18b41ec86bf910e232a35ec6030c021092342c8bb0da61a1235ac63712ca18ba356c8bb09be1aa63eb87a68b7f16f44af85be8d1f1c6438d88ca8d1b1a7c37945ad916616bc4af85ac8d170ef421641a39676068c59e46898d4a21b43fb44e18eae180c27084928d0f0d9449083668d0b22ec3a787d10f591a063aa842484c322dc132891f04c1099613288b68af317fc45f4101820215e445e42318d321bd2116c231045a107a33fc8bd06a60d6c04d83710851163611a858c8ce72224316465b886617dc2b585668c2721cc42b42eb838e054c0df42e985d60ba42144611911a21ac410889a8c1f198433388ca8c1b22fc42e897b10b117ce4588075038e02ea2f0c71d0e2e10b22efc31b07ad145e28b88b08baf0c9c2d2c4010799165e3bd85968b371edc3d888ca8b330e843b485978efe10b228dc51b1161) (ReplayFast.packedGroup 6 0x86c49b43d587aa22fa4a3c1fd126d0cc6198832f083d25163f287e70849191634786450bc1250e3f2893f8d621a4249dcc5518ae0bb46208c2918611ef63da87648ccf0e6418c84948c230dbc1fe8368887f1ef421f86670c21239e45880bf11ce02e2490c40902120d7a35cc6b9188523ee6168c4291e330b461f48ef9812307a474c4cb17e5236e5ee8bf291af2f745fc48d591de236a467cb4116a9226e5a08b5a913313fc5954897962e2caa3e5cb17166112b62568b08827304e4572475195962b92394c13915bd1c965658ade8d731ae44a38c2e8d73154c4a28c208aa7141447d8c0a8a0b132c4748bf489971ae426585050aa62e9a35cc8d517bd132e35c84cb12862db235cc563127e2d5a2b1c52712762d0a293c4ff12422cb227fc4ff11e22c6227fc4ad11ae2c2a256c28f0a4e2bd2147c13909fe2b8209cc4dd02722b32030c431015601ac0ae806085130a3c39287290512233a211c667087e1f0c410887d1135103e44c86b88773225c256429387720a4a024c3b90091082e207820a8227103c089430788460c1a0d9c4230365112622489628903112452c84810f9629c226ec44909ba1d4452d43e38ac60f8a4a6c5631299236646c894c933b329c65a499b995232ca4cccca71965265e6478c9c932b323c64d499398ca157a4c8cc4b18b5263e6248c5a931b312c62c498b989231624c4cc271875261e5ff8c14930b300460a49839802305a4c0c52b17d1121e5b0848692ff2d8c243497796722d324bacb37169925ce59c8b4e92e32c44591400b80162c024b6c00b15fd258e52c84dc8893258c2248a3092c728b452344d599f613522a8ccf909a9149667d8cfe89df33e467f40a981522ba2264c0a915cd002e054800b15d511862648ace8153258c27785510a4a02a42308a9892c71324569495f89922b4226accfd09a910f6677843c87c7337c1f1494d99ba0f8a48dccdb1235158e65e856291b332ec2b14561997215822afcc710abd1576637855c8e0f31b438388d918ed1c1e3838c80928f30744a2cc0711f72fc4474c8d517b514ae5d6852a8a532eac294450d9752143246dcba50a0923562a988db11d22e8c46a8bb291d323a45e048db91b62f3a243cb73090d138e5b884e2899f2dbc26748ef96d6132a2a9c9430aa623bc5b488fb16f123be4778b8692872d4c49fcb3f12772ca4490cb1511e32c1c46bcaf10a4f2b7427fc13915911376537848082731f2c09c852709fe2a4453684dc827304e455d47cb94ae1d465168a4288af270422b4565937e115a26ac56509aa235c68444d589aa34422b2c5650ea2235c683475189aa343a2b1c563199a1f2c66245638ea233522b0c56119961f2c66145618ea2334a2afc55f11b231ea2afc707190915762ae88d918f115763838c828a5714ac2ae88d5177515764748bc88a57236c5eb45298a5214ac46a8bb88a5723a45e3452991b62f52286c50d0a5223545db452991d22f12286c8db17a51416282850d11aa2ed2286c8e91785141646d8bd0890f121c28288fb170114164778b8e89c7158c27188fb16fd138e4778b8c899f158426788fb16f9133e4778b8a8997157c26588fb16f5132e4778b888993132429580a9152a1432264c139157d120624085290a0a138c549448182722af222bc4cf0aba115c2658481099223c2484ccc7076a3322479c7e70ade17dc2b34587917e0ffc2c348ed917e100c2c348c7912a0e4409e808e89333134627878d11e5124e218849909252316218806900c122761ff874090af0004463482f9166173446243d187a222fa3c8c4330f2107d600081fb063a07d2412c43100d60a6403046078002181a26dc43109b5138621884e083c319ec0f045d7917e21bc3f288568b77175c45f446587460eec23285ba8f5b0b8449082e280db02bc218808305320544036407380ae01cc16f451b85ca23b416f4515916214544a4851a8f4b22ec3d289550f591f6e48481be801319f400488250fb62272361c6c3116d028621a80a08b83170445a45c78b8e22d21e9c3d3117d0f361e688be8d07001c34145c38b8622d22e2c5c5116916de2db88b28d230004348443b887620ba3fcc7f911791c3638688b6884f10fc21340bb817622c2289c5131161144628888b09273145445844d9886a1362087c10d021d02262618088926f00040fa448d800612323f1c4390fc51c3e38788b6926b1eb445d49178f4a22ea3d3c7a711750d4e1a988bc8b1f10dc2c748e18862018205ac0b5116102fe05f88b0816f02dc45840b9817222c205ec0bd11611eae3d588ba86b70d6c45e435786ae22f21aac35511790d661ac88bc878310ec1e045678866159a0f4c00703d11e8e3d188ba84bf097c45b47fb8ff622f23fec7fd117916ce2d988b28b6b16d445945af8b5e22ca3ffc7ff1179217e21f889a84cf099c45b425d84ba22da42cc859117d217642e88be90ab215445f47f58fea22f242dc85f117d1ad642d88be89d7215c45f43cf879e22fa268c431092510ae004842a88f718f435a446592e61be21f3c8bd10360f9c3fb4035806a119445940a989d602a45398a7514d629a40f7847b015229cc534854914d511ee45880e114aa2964522847b088328a451584f5117502a648b84d114aa11042688a55126a245c054847b148e28b4267855d08ae132c24088f10992))) (q (ReplayFast.packedGroup 6 0x22f421289451451037606e81e88c0f1aac30343a9916e23dc606420d8dfa08341d4842c8b1322d43378a12829322fc0af8588828f2bb45778147029210a2452c541114914ee29b894b0a7502660b6809902e129ee086836294f311d429b4a2d81ba037c464499f852a086c4cf4659822e10a223cc6750cb1010e0218479116d286645e839909a527b60f784dd145a29524f5c3e1143127563eb84f30f4526463e0830f1269242621b842c8b0722dc411871b0b05207640e87668acb24244f58565182630946068990932724244f6495f9212275246ac9eb13251c1e4f5870688c7118c4af44cb93d2235222bc46313d2115c2658bf88a1b27a4286456388c6115c2b18b5a8a5327a4294498193d22602264c4630991118623184608273115c23181388153118c054450588c627a422b850491d3115c23189e911d1226623184571131149e23184570a4d154e22b846313d2154c60f472988ae118c3944a7788ae118c2b18b54895b118c22b84ac851f118c22b828e89bb118c22b84dc83df118c22b81ee89ff118c22b84ff166125c600589708d73118c4f484570d71236648488d887c724241f1494d921225322b0c9090ac1265e2b28996932b15944ca455d93d615722afc9eb18ce157a53ac565191529ce2b28c8c94e322ec27687570f4529be21285b70d321d92536c13b027a107a533c90b0721229e0e28469114d299618787d70fa622dc10e82da94c704bc45948dd817a237405d49698ece25a43b445b78e921d2c21245b1916616dc4ad85b08513300c1448c0494c32cec0d68b3c85eb0bbc17a88c894bf071c3ed454994d615245344a5d81fe15dc0ba4a5b81ca038c4514a59928a109434e880094af10843d445af8cca16ba529ccab05fe32b2528c1d9014e06fa527c45708c60a3c3dd84ad0ba22b6a526c7c10f55292e03a80770ec9292636c88e58f6a245a233c8b10172239405e444f88ce113c0804a4780de06740ba4a4591fe2fdc4b6cbd917c125866068c0f11fe2f6446d46d58c5e258431646d18da21b54212400b88c625b45238ad9141629140054a478992002a505c14115891596643832d1911118e54680ff151d115e22b8a0b1162118c2b24a4588c202a2521c4ed09761342237c4f108de26b251ec5d1158d28ee10e8a3987620d7a1eac8bf07fe0f5217fc811101e10b217cc2f905fe232251bc7c10f4928d627684bb0a7928ce26184c105bd28c618787d305c915d62ba88bc945f13c42378100945b29ac0708a68945722f435086fd07761fd2514c69b0fed272e27684f108490af615c82bd017514e629c81f10a65252625a89ca8a8b15142a388ca903b25243b646f78976136a1cec81d073916b6459881b0aee16b21cec39d11790e1637b83850de924de10c89368b7f16fc45a45e58bca1232513c88b0d0d277603e89dc8a9715342a588ca93cb096c4f24a25916a17242bd85c6944722d42e4857b0921279e2f089e69323308c61b8c45132128861cd88bc943f0434248494192821bf250ec3b50e1d286e13c8428943310041eb4a178726232250ac5c90859284e2e585c094231b1465746958d2a1a4212dc25b045214d20a2caed028a2bba507cb3b0c9a2cf2240c5d115b61c92224c4bb0c5907be22481ef0901283601a845f016d282e2b2803508ad28265f08bf68bc72bb42f18aee940f15c424dc665093500de05d80b700e600dc2144a05995620446564a03817600dc05b414195da05045774a01989a0bdc627491f86c6247c1b349ff992a3282328c651085927f65898b1a93f70f841eb49f99676194459e482d989a20b462749f7855a0a6c3b449f581fa0d62161c633058618b24f9c76d053a1d924f8c21b06bd27be34c869082bb075c0ef89d282b7056c0ae841e92df053c0a8841e8b0722dc387896f0b0527b664f86c51332328c65789d493d731a43e38c6a93d32e7c3538ba093a70dbc4e941c38396070c46449d79112130422982c30c6526464c8893b132631844ca855d13ad277e31d89de93cf10b42d2869f1283250437d49e591861da2076c8b50b9204c42e340e794d629a407380ed0851278e2b3842493c310b42cb86af0eed277e32088ca8447311462a41f3844607cc2e349dd80c623824edcc5518c127661d8839092b325642d849d7933232344ea8c97194632ba4eac8d90ac210f448d84ef0dca15424e9c36d119108860f982210a69274631f842c939f16442ca8424939b2c6c59746f98dee25a437c49cb8c7e18ca4e4c4a50edd27163ec89c4938f000421249c5898211d429942c78fee0b1c3ff49c38af618f431a49c185920b1431a47318d4a083637a820d0df916662cc8597094a1cc24dfc541096e14e24dec45f10361bd24ddc8b10f8a117c45884a70cca144a4dcc1c303aa06fa45cc42d0b2e12943b5465d8cba26ca1fac3f5117126de25289a88aeb15d440887f4936b130c04185328cb319644d9c5930ca926c61da83b10e19192e35187f48c8b17843258644855712d43a6853f055621da2cfc4b50a8214fa2cec59f0b3a109234bc6970d561a424d7c8b51046173c2e042c18e1a1c3c1a282c0935b1154080431f863e0c7420f49ab893e21fc4d4c6a50f79269e45884a30a82145a1d1c7fd07461fda4d2c69b0d21268e2588492934321bc27544a9895222c2192c3230649267e0fc893692c7) (q (ReplayFast.packedGroup 6 0xe6c4fa4b15810a0b6a26ec54909b92c2e3da876c88df1b642374b098f361e842994b0780ee01d43b3490985e61e244844a89899e2d145ac495f852a107a495c2db12560b72271c8b108ce02fc3e08a4a899f265c2674487932e235459a8487169226045ae898709c61c442ec898b17f62a8c6088999184a2a244af44cb932e132a580c99709c525fe4cb897e95ff265c2434505932e1412474c99711d1154e4cb855295fb08743614afb89be1efc3d74909921210a250ec3b11439014e45b87d70581013e027805305b5016e172805b05b52bd622f88b28f4f1e9c4bd87aa8ddb22ec3eb86ec95e722c43e2845f0a252bc645f88730e7e2162309c8bf0e86184a575c1590542020c4624ae9917a03ec1b9835893fb1e0461e475f969223e432189fc8df328044168003111516962f085a508ba1be23aec29d0ebe1d741064ae787e205b2572c37b06fa10a2107c8b508da083a2f4caed0bd22bba543c37d150d271633b89c495c30f74213481f91761ed4369881e94371f4c56e40c3980630140618a1a95bf241c3fe45c58b8e171402183b504b92b7645d89cb084a1b643d54adb91761ed45614ad78d4612a256ac46d0b9a17022fac005085911e644985f508f12b4e17f891c950f0dec5434ad180ba2ab2567c38704cd022e024808a959b28e41d88acb812e0da228cc77b0a312b260868a3893c704fc0c185910ada15f44f14ac391761f4439a48e3833e06644644263916e099c47182628b9317dc2fc84248b1f300c3978c048ae315c431e85c90b1d2b0645b83b700820972547c8b1038e269e45880d9155924f61818a8e894722c4251893d134d265e5b381cf16c902a64cb80a9121e2b8a054c0a915f5243e5768aef15b6243c56c48719836306443849e3928a278a54dc54f0aaa10b24ecc7b50df925ae26085388ffb0c9c4ec47f9917a1fe44b587fc92670174038805501410a0e14183b7043a24cc1b04a89986a32bc6228ca314ff31545598a8c94e72b1c27088b315ee2be40a08ad90e4927a634c81ed0d21265638388f198a2314c3c08c3d11e116d645985c90ae616d22a0c2cf150221b41a38a890ec91466351881c894722c425185410a3123ae0b988eb02e925ce3a1897292ef2cec0d58b3c92e721b439b4915917e0f841e748d592ee25cc59d8b3d1666245459348098f6a1d0c3d74737917e13ac4b2885a8c97300c39b8c048b4f22f42e785cb0b4e17242cd842d1012192a334c8d50cd1157e2af86688a1b157c4ca44cf899e1432264c4c915f5265e0548afc8cd329cc4cb452b94e63262294c52913d214ac5f545db8a522f9a2ecc52917c91576631855c83a720b42ed85d90931073e0e788b303a619a44584a59859e29fa4b3c86d14b10cc6009833092a70cec19f89528c0b259c3024a7d838e25bc0df43259262107c1928a9a93ab0c3c55f459593aa22ea237c59508dd229e0ca88a6904f209c18c83909493292445d49438ea6250a4a3c31d0436251a1fbc3f507ed267e1198329133d22a63aa8a7c889b1154226475186460a540fe8856895701dc25542098d4e22a410444e188c61d4225fc49d097e138255fc8bb0f72137c3d44abd88421ad255dc69d0edd2ae643986b486570ca4195841e956f21b445f465d928a2162273c4e70ce217fc32e4ab5825e22ca559cc610ab92ac60e481c1119115be2be85ed0add0cc619889368b871cfc45f456f8ade159a107c5cd0b8507c610781f10b8d23d60e38170817b02f447a80b4816302bc058841e955f1a944de4aa391aa265213ec27d1546232223bc28f095a1eec0a08ad88087010c23b88b480ab015402c8170955b22c4037847e94eb3144383ca7518be1c1a555c807195928563da88fc80e3019c03c817080bb017403881708a2f22c428b893d0a3117f62e68a148bf717f42fd84249553007c00e80e70a9222c2553cc4513b7276c2ae4aa398062a8c602427d980a300c13e8aa591ee22da494cc0312523012140c27d05022322551c71f050222da168c2d118791f7636c87dc879f22fc1e7892f07a51c3e45b87d708ea1c3a509c7d70a65274e319895d0c61237646e88b081cb274c07280eb111527b642688530f49254e445805f82da017c0b947ad964e190c5978b448b5f22cc22f85ae85d30fc403a817684f322c452089ec84b3300c60280c304b209e421482e900fa1eb20d2c1a5117513a645d84e91425069649a89530f45068e0d281a31191213e0cd884e95430f941eb48d3917a15cc3fb4673897e180c3394203917a0fc410188d2942f0e5c50b48f9969623e45938b2e953f22dc117848a90d70a5c201886a953b22ec3a787d312592a6e10b8295128d239645d874311c92a661948962952f11cc2ca8a9588a20402507ca0f13f210b2226c595089924e645887bf08be24e248bc8bb0e861ee448b4a91815e2a42549c039009602d2548c08311c1029605180a5083d2a3e17d88c8951b29cc64b460591761f3c48b86d90c092a2e03a88789513128c21644f789f213dc212495b80ea01dc3de491d81fe1fd2170c2e1123a0b7a254c95b117901de03b84a8950f0bfc001842892b71fe44ad87fe950b000c1798428950703dc0b64a818d3a21b43b64a7f92860ec445b4a7d8fca2692514c1cd02d9284e3df8916934b1b5c4d2427f84fe2322359c6b306d1252e018842883d3) (ReplayFast.packedGroup 6 0x1a643de499394fe264a201c4030b0a0f5a3ccc8930f312ebe3dc8b60975b13d405389c48bd719c42f58b9c9757190c44d4ba988ea08aa4b4c8c304b625a25d3c9f3041a1db23ccc4f30f312e96628855c9747176c5fd4b8b9716163a5cec57b0c7a2e7242bc33310ad2e86120823f0fbd27263bf89c8929f253c31b455189ea15425b0c4df16c10f3e1fa886d079d15463eb87aa89df13bc2a84b1588062c525cfc49d0ec92d0e1ff8b430b0d2e7631b894f13852e562bd842c8bab29ac54d8a688ba7174c2ea88ca970707bc3924b5f97f62d3e6088b0096732e546184b0f97b2132a52cc8fb1329045e08b821105b91b863708c048f5b2c4c58d87cb0f5927a66238c548997235c5bf8b5311ee2fbc46d428b9626149c4678b4d09950a16471828b0509278e59d8b3d035e2ce2130c57f04c116ae6558a871959169e23485c0840f16ac10385a68def061409986f68ea71b5c0c789e885af0b5c3a98a5892ff063c30089e28a5325fc2944aff95fe14a24c0c97f1301149657f8980887b10f429244ef887a13ba4c4cb4f13112c365a78c3696032d3c61a44c989922c3a054c0a9161d2be65af8b008b8b2be4586454189221712173c2e70a81145628a88b0927f1cf449f447788ee22ea23cc4f308f10cc6007833092e725cc45f4203803e006c1014aeb8e8a2e0a438c8711175028e0518aea928f0a544a344c7843e131a595c07916552e260ac8a7780d205b2489ca6b14d22e24073407b87ea0f8448988bc80cb01ec03244cb94ee132a1bfc37f19552e6e5a2889a93b7311c4ed4285850a213a2b1c0ff02d9133e2b184ce97331eec3e544bd897a1b32539ca7316192d4e6078b52972f2a344c94b9597c22e1a5c9c64316890e0610e838085cb146c1728a33061e1b0229ec4690a792e4603c82dc94cb130c5324b8f94621eaa5bdca6b14d22dec0734b0b93ca1e5c11542db861a0b6a34fc69f0f122c2a3c7c4a50f1e25a25c6c69f0e2e1bea5c5c43701852e260028a9a8ab7156c47449298a56328a1d4cb5312520ea25c3cbf716fd1eb63d681a116891e763ce88be81d303a40724b5d96ba2c025c2c79713c92b966558ae519592bde57b8b0c845b08b45c042db85420b6a03fc07f05ee0b7258ac2a116292e0e24f8b7297031614198841e96ff30345a94b7d80de05aa5bdc4371535124e259849296f322ec3da84f709410a1614288e296ef1c943dd415782ae056420f42e180b201e41704b758f6a1e9211dc23b11752dce2f78a4285b7020c16d437f86fe32b25b8c7bb16392dbe52a854909fd1cce3dd88968c97300c602864b0e66232a484cc4d189e28044844b6d97c62fda484c78f12112dae6208b41981a2d4c618496192c22d4a597c1ad000a283a3d6cb1d164e1eb45978b4096b3310453a4b4b96b2133a570c7bb163a2cba032c06511c11966172805b0cb12b5651f88b114aa152444c4045808601121c0c05b0afd0dfe1bf8381085123be45a8671144521f6352886d13e511c66558b4b19590d4e14f8a9882cf2b5445a416582ca059c1a9410188e2040242bc857083d07460e8830315c121ee43e887b119523a6474850511de2da647f8bd88aa7154c45e434791b623ba18bc347062e1db25b3c1cb0606109a5b2c5ed0bde109237bc6bd0ded028617a80a096c705741ab46ab8d561a5228ac4590a8614522b3c57d0acd0d5e1ab88bc96af2b645ab88b496c31f5c3d545138f72144a5abc72916ad11ce2398100927f1a7449f4b5b940210a4179cc4d05e6313a5abc7bb147a0d6a4b0cbef116e2f8c5fb89608f5f1f843d74b5593e61782542cc4d189e2804542882c9287127437b485b8d3a250a206c40d0802216a0d6cb3b035a2cf2592c435085927de1d089f708592c4647488ee949f31341788c4e923722d423a88c0920322ec39d87d10f55215e2c288568dcb246c37248718f721cec23bc4df08831f4c3d5435b86b6110423b448790e22404243456590e224042b2499786b6110452749939202264a477c87111dd115e1ad8441132e115a2b1c44106b6158a4c4c87113111c4643887108273110409c48e988820d6c474489988820d6c44c452788820d6c293472988821ca253bc44106b629da256c44106b612b2147c441051d07be22081ee8f770d6c3dd44ff86b6110427f497186b625c2005c35b00162c4459246b990e20d6c22089970d7110f6480843c8dcb24043724b5390e2308a587c35b161d2c361ad8b0c969f21c461249d18c7a27422a9c0fd07c20d4a282c35b10e2110428288ef122a154a5a6c1a1164d2d2e572843505fd0ad615a82bf0fed2d0e45f844502ae16125a0cb471626225a014c02904d12cfe23a822b05812ce60d488c89137226c267481f8fae207a59bc30f0fa60b72598c0f715cd0b7e10d82de965b230436e4a798fae29e2595c117013e10a2215c30b08552c1625d86dc96071a945854ab9917e1d0c55c491597da24a45f7490199d2102c67548f9966a23e20d6c1ad035610a23cec15312290d6e581815516090d5e1ad890106ad1e563ce87950ed924e65468ca28dbb1b6c36e84248cc7166c3b645458a8a198c49c4b2983b202c40df4b238f721dba467c8cf09950186042829900c12a5e27286dd152d2c665358a690ab2155c46544dd888229542a4828e84f3110426e8278962f17645fd49f5917a)))) (q (q (ReplayFast.packedGroup 6 0x1e663698798983f052c0e381be983b1cec3b64c1b8b9a123260cc67709821b525a4cb331691305e01986589017201440588ca8cfb19bc33e88ca8ae315ec2b84b87916e2fb447b8b8687ab22fc14b83d4880322fc0af8400982b091c5ec44478cee111a607c8bb1126245a3fdc7fb11792c962f48b248a3b1ee4253851c9247248c45d4c0d86162322550c3ff154118d631a88be8ff703fc48e897d0ff50f3645f83ff07991d163a289428f8b12743ee4639885a274425c8638880322fc20083cc867322dc5f780c3130d0cde19b833902d908c63e2823087bf0f7c2ef46a991761b4c35449bb90361fd22b3c9cf0acd25461868a548b2b08bc45b823b0b29230e1d5836d01d1227607b801502ae0f8402f46f187620c9c44e45df87fe177a2bfc01f004222dc117857f04260ec4131463587fe1bc2122c635048a18b2424c475118518de31b88490c5d144645889bb0cca129c4a88510981711545f94c099166117c2d64b258bc62c940a14c0780ee16dc26844278396109a57dc7d70da62bea275c4eb117d2eae205888907992e5e4bf842496c322fc3a4827e89d7251443784ea86230c4420d4afd917e1d0c13f4a27843e2bf24f7c319144d207645b87d90d851d9e3b3881d00ee02da368c6d113dd2d0e48587ac93d71f1422f881b178526b645f8321083a1e722a9c6a70aa512c63eb872c892f125c25884d0932f087449045af84f216ba1adc99706b622ca483c21d120d1f0e45e8ae912321f0a4d5c1e703ca1752486c4df0fa61b32264c4c915da02a42308ac7158a24345774305898a0c121d2c39d074925e63ee89ac8eef1ddc267414d829a27aa256c4ad13550a36256828c84f709ec45d4481890222ea323cb43117d1046208864690bb22ec44988e48423084445b4417882e22da3e1c7c3117920a65b088ba80f70f9403d46ef876a20a21e6c8bf0dde0f32275c8bf10ba25e42754a738eae2eaa4a7c94f0c69197e410865e8ea705a43a943c1878229ca5abc01b002e050a560c021003a050a483c40905b903d645e8c93172d023e01a80b6804f03d4013808e8067099c019825c920b241c1c846df8732299a0fcc6a703f21b7a424c155081621241e6455d91e215721c0c381116d1cae2b9845a87030e0410e82668b5f2d5c5bb45338bfa1242074c369120a0d92072c71d0919038e07280e901c6222a10dc8b30ad616ba0fec1fd06a901ae0358a9083eb086c0fa4041916e0edc020872b1581038629980e10a7d3016187892c874722f42bb886f074530064a288be97ff21b449f48d3917608ec1178b61116d1a2e469868b0ffd2f760c881950e5d2dde56c88b511662b142e88b7695972b2c1af4bbf82d204cc09f8a1b11752eae3018a4287730ee42554a29945210a25c9c21d159919fe45e8429040219fa3efc8b10062036c05c428d93562d2a106c7b5117a21b440d8b0310fa0832143ca6102850a1645882fd005a1f7a0cec19b033a0a14143828d0851248e3a18abe9013232c406889c8cc721bc4a28860899b1334331472d8da62022395c92304bd169636985a4890b1cb43958484966b2c6c59a875e935b10944e589ac969b010c23a848a957b107455e4a5197ba22ea4fac21d00b526ae13c846315c62bdc58e84ff1726133a49fc8bf11261d0c27549278da224fa3bbc527175512de3ec84b70eed226e45e8319111627d2323c6470c891ff65ec8bbe84cb22dc12f892704c9051e11d86d30ffa22da0a2c7451355050e5768aef028e22cc2e888b5028a050a3ddc15114bd1eb60e3814b14a1133e13c846315c62bdc39287bb0f5a2c4c29384cf169a226a5fcc45d0b612fd64bb89128e5b277c396848497e7206c5e24a299116084c1b4451191621f1422f85108f8703ec1b98354882f0c34245427f917e21b413f40fd81fa28a213ac9e304ea06a213fc94509d509ee3da87dd0f4906ae07d81ab02d509ae4da8824842309ac10841d18e22262a0d7c41703a106a659d8b3d035e06b40d4827b04fd197e32f87c2903f207c45d42118422099a5f8c8bb0e761f4c2404beb94d6155c5344be98b9a16ca5f3cbef090d16664398598841b1a944368bc5041a11544a288d2955f1f145574bb3873a0e42227c84f089e10a2579c7c508be1a4a471c8bf10da2eca447c8bd103615b43f3868890bf213c07588e282df20640b7807715e5050e0a184288f871f0c447886910bd112e36c844a97cb026c0b54bdf8e7627225eec7d70dba02ca5edcb0b08592f5e3ee820c97ab0e741c84251849609442334bd3996e1582555caab195526f603780be92671f744de444f80de24ca164c44f08490b1616282c90c5d2f461ff8a3a89031ed43ee87aa83a30e7c0e843c189c22bdc24085c4874f228c1e0420b84160e9a5a2cb4515f12d7e2ec8b5e979f0d2c6494bc784f22f1a5dacc4117c62ed25e6c4c10c652f2e608898895ab28fc4588a5515aa15245e4c8cf0c860a2a44cc28b1132190c46745538d4a154a5e3c4e115ed192e325800704f92f1635286f497871a9437f4bc18da61c1437e4bbf916e2fb447b8346977b030c21a858e9327324c45e898d188e264a5ddc8b717de23fc5c349939546264a5dcc12f11652ede34b8424942711d450945518aa222ea5dacbf716812ece4a287369763233c53fca0f000606b226ac4b50c6d10f621e84d48f7b) (q (ReplayFast.packedGroup 6 0x137c62e808504760874204875710e2225461e892b162a32dc09781bf1852335c4598b4f155e2ac452780f4816322ec26f87bf0f4d02863df847681032d7458b4079917624ac1e88476807722ec11b823904761bb4458874300ce1ed43d2889514f900e6186803b03b202c406b88dd009622c43768264805300e401440679176224c2798a1480c722ec0408409021622d410e831916660ec403187b5014222ec279867506320ec43a188930c0a23f44968a670b422cdc1cd833b067e123c03380791166073c23c816a814322fc0af813d11d9018e2048063073622cc45d821d06322ccc19f833b002e28ec1d88213014206040c4806f038e05da0b7c15f10d5028645884df029605ba031c2ef17b22d44204810b15b2002c0b98a5515f21ddc46a852518ba22ec65b80811552280445a821d06322ccc1d889971476230c533823b046e08e4498815b11da1d0c18888bb0e86299c11d8997066a018c3da87a5112a056c05081cb031a06fa050c15b1372020453e81db02f2038c0504311916228fc26f86ed0f7e11dc3948a3d0f5623f45f788f9061e22545ae892b162a04bc2ec8b171852335c4598ac50e2214442e88aaf099e0a2c5f08bd90996235c6188a6313250bbe18c83b1045e1b7a0b9c173168622c20b9c21d07620bbc5a1817285df22fc0af813d11d905ce0a588bb09be005c10e831916660ec41098173010222ec186821d0e8610241d8831103b20c643088997118608ec11b80b10f7e1e9423b8895120e06fc1778ab082e7299c1cd833b067e22cc0b7c511109e05cc0e7816e947b2dc451e84628387072c0e18c230616106a1e8c74f117e05841e84bfd861e24d2487c30904cd23b645f8327083a248447647478c661d1c31a45c5917a0c641ab427984f22bdc2e2890f0e352f3646781430e652f1e5cc8a890f8e2dde0d08b00824f11840938ac496c329542a4872896972bdc50581ee968f1ccc50584e094730ca410c8a3896670ec407442db87fe087416d4157852e0ffc0ab83e496432d7448b4b1f8f0a17f2200c8bf083a100258ec66518112c3638d87328dfb1a943da86fc96032c9c399491986b224641aa4927924e10920f7c1ef15ee17144878b8295f330e457185c50efe2b1c5c14aa191662b142e88bc68a9b25c42a6464589be191209ccc390271298e6098b009313304c586494398262622392cc111619176e2ed8724913b176c5fe45d98bb21c9244bc5d917f91f2e5a38af88f8f2d1c5a544c989922c7a3bbc4c91641002e264800a815302a458f46d181522c82347c0a900150d6e1ad87ca89c30d6c44b446386b62c7213cc27909c1106613c846283df07bc27044138266301a1f9c41307e6106434786d3128115ae5b2856a8cd72f343fc4657831e1b42256c4ad0eed139e44984e68cab164c33586570ca91a4e1cc86928cb7164432d459f89be167a107c20f1169125e27684968b5f16bc45d47bd97fe22fa1efc29707bd0c460ef8310863706145b0406b853201aa0a6c31b029902f605e88b08ebf1d2c4a1400d801a2272354c46f03da1ef42124283850604dc45a454d91aa1532141c8bb0ebe29540f7828308f204bc45943c189ea1b4c2a8897b0d510a0e0978b5108c602a456283c116662bfc5ae8283026e2dda2a6c54d15fd1d7e531875f08f222ea3afca6316a22d0c0978137164e2b1455084610f8e1dfc57f875f16b930e60f7846285072c8458e88f88217042c1414bc9964e190c5a44bbb81522cce0058b2111a91d7e5908b330ebd2bd62c580c08f8f2c9c005897511aa190c5898b1e84270c6410946338e8622ea2acc52717910a6e535855914d103d6649898d15462a9c07a40bb8f8e02ea114c229053618ca349c39d07362bd43494b578bc22502478c8fb11e11b2e20e83f510da1b2c1eb41fd83fa22f2576c01f002e071c427806f02962442456c4f3112612c22eec3ff11590ba607d884f05d105066558cad101e0dec5768aef16ae2c9423888b30bba050445a43a997760ea45bf486b883a21aa61bc2c7174d30d620583ff10b12b9e03a8ae68ad710942b5856687cb0f945a9c41d064e0f5a46dcb7f16a6245446d4c2f919e30b65ab85e9165d30ae33b857d08a52fee0008a6c97a313b425d8a12888f1f4c22349438c06250a5e6c8bd0ada12a4582c69b08491cd645d87d70e692a8605484c908c22b640938ac494e30c9c20e840693230c9c5e84985820a0dcc1b1440782a6101a4aec32b1475227e03a889e841f059c4ae820e930713bc210843c8cb715f432d4787989a1e1c6274407852e2a82189c1d907620c4c203841a922f2fbc45b8725130e2da42ec48dd81b600ec06b48c192de2312414c889179907e60fd81f91179167e33b859e8d5b22ec35688288b3f11d43eb859e8eff22d456c85d1184d153659a8b5c89b3153426c44b78efe12da3abc23b122d16be3eb8a70892f1d5c24b432f8b5e225a154c2a9054e05b200ac015001e22fc19785868f9300cc21446598cb20da2109c21306e203a20d2c30f117626440d288dc8e4b260c4c2891517f51c6e13c87248c8b22dc45a847511821f5c32288b7116a11d433b859f05811916582853e88231c6c38c84110f921912613cae315ed26ce33889b28ecf1db42628766984b22c407080ba951701dc54545138a2622c2611c1d503b62322610c6ed1481) (ReplayFast.packedGroup 6 0x25bc0c5807d1189268661488049337308438d4997984210623d3c6e513050ea61d487a6932719dc509496b8fa625aa336c66d0d05252e2338aad1295214e429884d0fce1f944e587a2931f1224216493b927609e2359c80106ea1aca4bac9cb125925c601a80bc8593272c164495f9212088a242c485128125364c689e911e124ee5058c26925f31043838b40827307bc505813887c70f8c36288ee91db3254476491997da22dc47b898691fb2f6420d48f195462acc4cc893910f632bc27785610dc914ae2958ca491df2a344cd48ed951a329246ecc4718ad2366622898e91af311462b468f8d1e25d2005c00b12e923564b88974912f1a3c46a48958016235243dccd711b11e1e66b894c8dcb335c372456799b22362209ccd90dc90f7e44988be85d3006417441838306104a1d7c3af07bd10563c388bc87e710541f9418f8306063c2b34657830a195a27fc46309fd070e0e188b4892f246445e435b88c60d6a18dc5f9092d05a60b4831a8997132c21d446384f2118a435c9dd083d0d8e10f8362827304e457b48358e2226323d3cbd90f4d1e1e351880f0fe9106e5f08b8718610f7e202841a82c305841ef46df87320e742d245e58f1a1e1c484845d0e3a17920bbcaab02ee122436f480597b222dc5f688f716bd19664e087f4842b10a410a86588b4b1ed42d24085810a233a3d3cbe1170d1e666558cad140a0df4489478988622e022f4ca411131178e58289328287178c2f481428ed32b1438d4067987a24ec0338c448e4b30f44c7898b188a0bb4614807880cf1c94033898883a71e343c381d28ba71e245bd855883a7174c0e9443b97da22dc5d1843a87532f8c5fb83a88ec323dc58847578ab21ff23a5cb3d0c9a2cea3a4c021003e030a383c191032a163a0f5c1e703d6163a2fac0170032030a21dc8f7169d060621d88050301050e2fa81428dbf32ac6568aab14a620342a544d58c7e1352367c69708591b2656089128c0b267c20f45c589e6301205cc8b3158a178c05c45bd896610922d0c8db186116665718b4a8acb190c5a244d396fe2622267c73f0b31132e5d183da80f32f8403c448f96e22e6203cc89d00f1010645b821d061a0102243c74910da2aea201c8bd111617121fdcc5d15650f6e5a78a4514c50f460d08a88878323c438343539166206c2da85fd17f210b219ec8b101b226f2188c781187a3102171c8b7045e091c56742d1876627ba165c8b108fe02fc05d803517890a6611d830f0f450a365e48b13166909765f088968463285445d421b937622f2109c2dd125e0b8a0e5c8bb09be2a720e1c59311dd058e0b18a6c836f206c0f441b597c6235a0d1c5850bbd062e14c895e83130fec1ed8b52813f027c5f240af934222fa032c0af02a201920c3c90b037d0606401842c82ef32ac4068cac82e70ffc4fa415b8762299a061c0c31549042e5e58067128503de13c877f158d03d6069825c81db22f420f831f01ee134a06bc5d101732e0c39940a195b22be2042cb250e6501e65a78a6300cf24545fb406398521d82027c74b173d013622f846f0fba08c4212403b820a0daa01cc039043a0ec445f815f027a23b201cc8bb0e860c64204821d130a018c061803b11621bb40858ad900160ec41098143147e10645718af70eee235445d84df0f7e00e4599888b00660c3c1778bd90a920c3452a872916e223e44c0833917de0c2c461830914ce0e5c0d1839b158a2dbc5a28b1717960d04649861118460cf419f833b073a32dc0588c5d132e1b1464f86c914ae2d44098828d027a2f845fb814b0806335c2b2804f05a206dc49b841f086201343ee821b02d9013e55881be807722ec01c821d06322ccc031888b00060ec42048a3b021a042c45a8611118600ec3da874300ce10240858ad9061a295457c877707620c6410e88c30c220c24185830f117600ec3da8c2918ba00e44c280630186084c0a18b330016265c3628c9f196e0bbc5338bd907360e5c19e8341142e2b140d18c9317062dc402783531532335c16582d1189a01e40de84f507822d4452b8be680f3087418c8b3300720ec4187803b14ce0cf420489850426265c03188c30c220c241858a17072e308c0278a9905963134168835319ae042c56c830d14aa2be40a1839b158a2e0c5b883411926068c1778bd9196e1ddc45d80c300161b1464f890b00f2224c60f407991761ed46148c5d0f4a24b436984f317de2d44243406785de299c0198029169a0e6c1ce839706760cfc37686d30f32154445987a5112a224409880670cf6076c0c58179030e308c0da85410b7a03b40718835103210e405c85cb10f61b3c3b440678aa2307a027c8bb066a04f40ad890b137213cc4498c0480771d440308a6c80730c64204821d076218444cb8a3b118608ec11b823902b622ec4768039061e0c2405888b1066a1d0c0e180670f6a1e9444a818d037d00e61d88319132e087411b89310472056c47688bb0476102401c80ab009e22c43a780a08073102418c8a3b031a10240858ad9001608741d88319132e2ccc031888b046e08bc49880850472056c476803914aa2be43bb88d511762f6411d8985018622d430888c3083600ec5f78079117608dc11c823b0e86019c3da87a5112a29f203cc8b1147e152426f87bf0e5228f447c8981067201e46148c0f0e222d4404088bb1162))) (q (ReplayFast.packedGroup 6 0x30f45f788b11166084445d8b1b117e2b140208ad90e360c341f184cb11b22e8c1778c91117a317465b806688a321b445988b1094e17c43328577093618f44fb8131105d084645f88b111761d0c22c84510422108445888bb0ce60132108ca3f0832114458980a9129a22fc45d8743025e2a8459a84771162152452a8ac508c622cc2e884dd0a0214a43dc84df09460c94469804d05a230a461e875f12fe139c4fa8b5117de11ac0a184cb0e2223641084459916e1b4c5d74451916222fc1928451117a0bbc45b88bb0e861b4c5d74451929a114445d42d188b20b44192445188a204bc45944599176116445e894d064a22c445f87430f72234c18c83990ebe19dc1778a67116e0ed41d984750b3e04c4596805288b322ec09788b3116222fc4a6897f08b228fc20c8487162602a44a6812f15422cd4458854914aa2b1423188b30ba2137428084770a5222fc2738b510286176c4bf875f09be1ee425183250e86234c1768c3d13ea2fbc5d1896d13160844210867288b327d445b421197de2e8c62e832505de32445a8894d0ba232dc458854914aa28fc240830f00ce149c09b8ad880cf0ec410e894d193e0c944588b4d0066084413381ad119e2f8c4b0806711e2294c22c86f6890f253409788b3117611462bb88bf0be222c424d863d12fe19943af84a70f72137c289851708a2151c4528afd128a15ac4468891090e277c1de881512cd0b464cf806d14d9040e00e801902060b424a6c137116924362388a12920726942b54855987a0bb41114821917e208442a44998932088a288ca8504450c9645d812f1166240c23788b10a2201344668325117e25fc212875e920704dc45a48cd90361a6c466482192fa1ad23e2c86d12051bde2a18bdd183519ce26f88bf0e8629243af88e28ca708740194511825e22cc2884109881208e4498810912b90c96192812f1166144231fc4b90c7e274a1d6c5b915650e4e1d6839314cd194658e88b28bc71b1464845b985da27a22b4c64d0ca10c9609783248ab71f4c4df4325883a0c92235cbef130e245c3a481eb164a1402192c325064e04ec09e864685172c4c5628b2709c222cc617828a864b22c402688b3064a22ec538888f08d50c9609b88b3116a22c4508804d12fe22ec3df846f08d604f409d83250862178a235c8790f8a2aba1adc8bd06322862072c46b01c9013609b804c851f22f41cc840282872c4c5628279163622cc1ad828f151229845898bc7151227e40a145158a2a10b2295cc410bea2d0223ecb3b167a1924507865308f914065898b990f9511de054889687ab257c559410b80ba10a2026c90b1176284445e804d07aa00e408543d587aa22f2085c8bd14220bbc5898a3f01ee2c6c45a804d1042174445884e716a22b642b48a63178e2f645f08b27063204bc5628ad5161e10640548b3516ba15342ed889d021632dc52a845f076231743768bef0ab630cc23b8c5d17c2227445e823b047208dc05887d302c214aa23bcbd5027a11dc295875102c111de33b84df0e9e130423b8447121a19cc37b85010b7115a6508804d0ad222f2410c12f116515a63a8806d14d911de45d87bf0e9e2aa43ee84768a8b01b419243e38ba22f1c2738b50809b22f44d688bd009a0f840a985df05420a7c536404d917a0c643628a11076222d455585d11852324c5898a3f01ee2c6c20c80a9166a2b6445888bb18ba1d0c3dc84e716a215345ae812f0ebe137c56284a30e362f1c2ed8711009a1e0423b8cb705de08ec5ec8bd508be1bb45f88be100f22fbc2b48bf70b1e2dfc6188c9f129901360988b13147e03dc58d88b1155622d445d84e716a2174456c8a11117a04bc562871b178e199c5ec8be10dda2fbc5fb841901522cd45ae889d196e30a403c845f0a9a176c38887b909be128c3af8c5d0d8a324c0268b13147e03dc58d88b1155622d445d84e716a2174456c8a11117a04bc562871b178e199c5ec8be10dda2fbc5fb8cb7083202a459a8b5d185201e461e854d0bb61c443dc84df094619dc2a4874318ba0c641d8881710422f5411d8231016222442a2822307c631046188b0f16fe15642c78ab114a9013602685690b1e2dfc64f8a12957728f4467455b962628fc4588347151a07ac21b89770ab52ac62988a24955704bc4594aa98c0230aa546cb13068e1d242fa80c3035a2a32552cb4f07b61d242fa81ad151128f656c8a3d11692a36554850494c728fc5b088b0820b04144574a57962628041798a4f179925b65e5810b11fe25b2527c74b12ee2a12508ca11117e107450888bf02a6005431a82a114d928561cc882683db07b4249473d8e7a28523e5cb4516ee1f2a51ec8b3158a17445864a158d62195a1d4c3a91861284e61e806711b223c2508c8b7116222ec3a186d3175d27d645d874313ea2eba505c29f0f1b0a8453645459162137c3c6854509310f8e5598c93131a29d428683e29197223444888ca93eb1d7c36e49c18c9e1b7442d49bd8d4a206c5794009910e00224ddc6c709211d865f68761116d1d5645a8b3f116d1c9664f899c8c9f2a5c5cb45618c9e274a156c2ad13a514ae5f08c93187a1c9403382ed18822a8c5598a7507c7324c45e8c950a5628442b086e507c6260a07bc41901ed175e45f87550bad1cfe45f88890e7d26e645f888915e10b7e20f818b05bd1cfe39f86b480fb) (q (ReplayFast.packedGroup 6 0xc6464f855a8a3b229428e4657863222d445988a7169d156e64988bd0d8a214c1ff815313f604f409d8584895b26b445e440786ea15c437c407d80fa26b445e407d8842101c45e86c5193e2f6409b8ad90c862c9c0058ac508c222d445985d1184e1b4414689811176224c5a88b5d0bb2324c62e82ed113a30f42ad889d187a0bb445e86c5193e22ec18c8bd9026e2b643218b2700162b1423088b51166174461386d1051a26044498b5116ba17642f8897b0f6a324c62e821d00fa029c27a8a550e6a229c42d8bef15122c5c504845109a612b203ec21d117a1d4444e8c3d05da1b1464f88bb06322f6409b8ad90c862c9c0058ac508c222d445985d1184e1b44146898111262d445ae85d90be2324c62e8895117a22ec18c88b3043a17c44bd8137116a2bac33b847500fa17c445a857b1446270c2df89cf107a1c2c32b407d80fa252426a840b159101f645e83f10da61d443da86df13ce080c5748003027a04ec536807d085122565f78b17115e216c44a8a54915f2a2450483e310a62acc42a88a709a5156e45b8bed11ee266c58b8ae108a22a242ad8852880f0c9c20348a7876219dc453858f177a25242058acc914f270c2b8840b06ea0da244ec137116a22cc45d8891111a25ec242c8bb15d622242f888bb0f6a2aa43e984c10fba2b7424289d2912b01b453644858d321212440ca41157521ee61e82ed16b1218e56c88b511662b142e8899b0e6512b6256885290b7028456c88b511662b142e88b8315c11c46559871090a72a8c26e420d8e86223c3ee820c862327a418888dc888322ec27a8440909f22fc4378a9d09e213b427585f703d120be33b8bd1045916be4bf85ae845b22f440d897f08de07a205cca55158a2e0c05c822c8f4f1d0c5ba46c98dae272a116ca550e661b2411640af917e21bc2bb846f10361a0405781e88b5f1b4c2d7846f08491d264e58a508bf3272c39a455b9412156a1d6c04115462d041d684dc894f233c25345a19852168226ec93911de13722bfc2ed187a134c42a8ab30abe2d043d3456797da2ce22a1cbed1746150a0f5c07908b22a8c4cc847709de1b941838567127102be2fc80ae810b1d240f5857f01091c4653a87108f4f310453a872b08421c4226ec30709ba1e9a3e5cab316b21caa388c929133a11dc388843c8f0f0c1c372472b9252267423b84ef0e231b9437bc30709ca178c4ff45fb951230b41e841ed8bf607b421246739566191e49c83068b43088c46b8a571769167e26488948b33144c3bb43d1891e0f4458087c68aff1d242fa81ac8acf2acc11188d714ae129a2adc4d30959150e45b88f708a114f65f688b716da128a293c4df0cee229c532851488c706d42d04381870227f4231451998820ea65f683a88a2b150c29e44a7836a168462044a391ee134a222c8f705d1013647b8b4080830bb41c0403d808229c422288b10c6600f402688bb09be1ee409788b3094622c4253887309be1ee41d08514807b1114458803d0c660c9443688bb09be1ee44698137116a19dc508812f116625fc40d84a313ea0bbc09e81310276149c28c85488a4f010419388b310360ec44368633007a0c9445883ff043a1bc42c28211061e2754453884d0a4e0bfc56b45498cee137c4b5855b0a4f22cc2fe872b08591456458866503b2145228bcab30abe266424385171305111602083ff0a4e0c9c0a98445002a0a845364547891e1f2a293c41d0081145e49c83070825044e089810e83eb0a7c0fa44ad90aa2aca22bc4ad0ab22f8c22b4513883224ec07b4501814230e42cc44e599622f4a26eccaf0f0d0c1e6578bd2860b0c1c182449b97c62272243ccb70acd11de65b887a88d72f2c46c44639286236222cc71111b111465e5898a87c7250c4c5438192862632198cb7111f10c4e46d898885eb236c61942e996fe30ca047c08f11610b8e474876085b7214c45d42d180420ba2137cbaf117508b65a3832e83f3153448c408d90c62204430406589ca2a5201ec1f9064a22dc10e830d00820ffc1378327153e15fc1d8822f13222b3424a803d115e098c121808d045a1614032426f883a0102108cacb070107e6108826f008204bc4598137116a22c445d8211064e28444c8813d03f202340e4864683f3084445d804102a61d1c45887b9025e22cc09b88b5064a0b6c1178a6d0002005414f83310c9e12740fc426f917a01041f081530bbe0a7c1508a6c8423107402041d98be218f450340419162010445b86ed117d03962e680e480830c940ec80411175076617788bc839325fc25f89c0808322fc09788b3039225fc02088b1097e137c5f841c9826e22d20e0c06d133e29b20cbc8bf10e617c439f41398db6216a082c5cb0b9e2c7a033c13901ed0106508890b064a0bbc64888bd045e0ec4108830d043a22c44a682d111761ee445f874318ba32dc6148c9f147e1064097813b11662b14550845109ce1b445898b5116362cd42a68b5d008222c44a688bf064a0bbc45e812f116625fc4fa404197de01042bf88ab0066245c56c81ad0e221c6c1f184cb17460b8c24a83290656020c03383b1045e0874455896f04c609bc18680330afe10240ec83131652241c42781c103920bd4082819680cf2c9c51e88cf00ce2f8c4b081911219019e1688c29129a28fc192822f025e2a8420c86d10a9a2cd45ae89170e22) (ReplayFast.packedGroup 6 0x1094575441b97b204dc56c8643164e002c5628461116a22cc2e88c270eee0a344c08b5116ba17641df807d117a324c538841b15b22b1423088b511661744613885b15c229544cd806d116e1d44536441b95120c643628c9f0be2317445d825d0f4e1b4c45b8bef043a28244538484877f29c445f43bb8fae2ea203ec07d025e22ca1d1c5750de1050655182231566214c395814114ea1ccc25341ff941212120f2c4471552272a0e1c8bf02be16ec00a82a114d901f60e1807d03fe206c2bb88bb026e22d40f2889310de0e8c0ff81c3026e00e445b813102910e8e1ea83bb081201841d1813d06550eee45b88bb168620ba1d1c31b0aea29b4353877c83cb070c21088bf02be16ec150801514d9070e09b81ff1176070c03e886f12f622d42bb83a3026e21bc2f888b50ae222ec18c87e9186a07921d1c57b0cee08b423d822516e50c6e1d8874083cb22d44bf819503ca15c417f857b08de19dc23d84bb0fba240c10f8369076a0ec438785bf0e0622da0e1c137116a07fc03e8c9f032a07942b882ff15b21d2c593800b140a206c2e88bd918ba22ec45f81c30bd62d44292812f158a19442308a410efe166438d828d15c2159454485d9074604dc21081ff117e070c45a832706350e8e614814510fe1ed4352873b0f0201e460e844b135220d41dd857b0c7a1dd43b986310c120e8a1ddc9030fd2324428b89e90de2106a1d1c1310b690c6e2bd8c1902a62eaa0e1c137116a07fc03e88bf064e327c0ca81e50ae20bfc56c874b164e002c50285d108422f6462e8c3d0de222dc5f688f703862d442928987063629c445f431b985226f452080f70b320a345ae8b17100a11ac3ce8c910a2e235c6208b4114122a24097876915c107fe0ff88bb077601f443783a30aee04dc18d88b483ff22ec1dd897b00fa0e8c449888d03fe108409b8039116e21bc3d688bb0da6206c45a87d70f6a1a9425286fd07e61dbc1df878b0cfa21221eac14504190e8e1d1812f026e22d403e85cd08ba206c2bb81310b650e8e26a88bb077601f4437897b103615dc21686a107461fd41de846508aa25141ea44d583fe22ec03e881b007222dc2d243bb83fe10841dd449f88ba2fa21ddc8bf02be16ec00a82a114d907fe0ff83bb117604dc45a807d0aee21bc18d807d117604dc45a8319093d0c6e18d822c893f25fc2f8886f103615dc23786770636109426a8949128a22a434d840b043e20041ba8a7a8893051458187b50d4a2f5a1ddc137116a0eec03e85cd08ba206c2bb812f026216ca20ac3b1043a098a1ddc137116a22ec03e881b03fe10b4350897f0f6a112c40d857715d6259c3ee83bb0df90f563da849f0edd0b4633b8448856b21fc3da86a517bd07fe4d6813700fa108445d81f38f6a206c352844b0aee21fc3fa88bf116a19dc57582b50dae1b4c3ee89cf16ca22dc2be86f109aa105417f85fd08ba11a40ff81f309190ad6575881b10fe15dc35287f7065a1ed445f8a2b0e6210b44e884a5056a15f453886a8856b12d433b84d50c6e0ad414b86a8829322d433b8a2280fb0b4421088bd00fa052409b88b5007222dc33b813114450b4609788b283cf0e0461e848510a617d41ea4149829204bc459414985a201f40a484ff117a0c6409b88bb0da61ed448084090fa2147409b88bb0da61ed448084ed0e762efc3e88873116a279c0f389c90d322d9456e88890cee15f431c451d916a11d438e845d0b9a12345138a1d0a420d7c0988a1e89ff01f445e8039116d05260a488bc866317e445d4321993e00e4362848517da28220a4c8bf06420524150829f14d90b462ad88bb0a5a1b4c45e82d112ae21744d642d185a230a409b88b50ba214b461e807d192622f45ec8ad916a226b44cb877f025e1ddc5dd8ac50a4a266c1988b5d0bb200e418c880508b210243628c9f11761b4c61e8c5d0fae13fc42688531566088c4168a850e3a14722adc12f11651476513898489ff11bc57586d30f6a196c2b5851d0d322d5a168c137116a174432188bb0a5a23dc03e8c93117a2f6462e8ad902de22fc449899700722d443bf8bed0eee2eec2928987193e1b140978ac513360cc45ae8b17090a282454481c71686052c1688a5512261bb452084fe8a5b22f403e8039116d147643984a506361aa2256c033145101f6097807c890b30f4269846b10a62acc42a88d718522daa03ec137117622d445984ad12f622344488485117a0c6464f8bd9026e2b643218b2700162b1423088b51166174461386d1051a260445d84ad11262d445ae85d910e625ec03e8c2908421ed462e8c3d03b223dc4cd8ae1151201e422c851d189a0bcc203869f0ab62acc46b8c411682118c5048bed076208743438369021a102c2f48a550cee1cd429686d48bd32c9c3768b7b0bd1147645e86c51926317418c842104462acc42983ff0a39156e45e86c5193e324c62e83190842214c1ff851d82a6282c4fd41d9987a22f43628c9f17b204dc56c8643164e002c5628461116a22cc2e88c270da20a344c08b5116ba17642f888731852324c62e88bb116e2fbc10e8b170cae11642ad8c4d14021a7c3c78b8b080e1bc44298ab311ae31045a08a0915122b8438d8a4109be076422f86650a39156e61e8aa717b204dc56c8643164e002c5628461116a22cc2e88c270da20a344c08b5116ba176461e81d1117a))))) (q (q (q (ReplayFast.packedGroup 6 0x71c1cc8827046a08cc5368a7d00d2032c23f41b78dba11d42bb874310e6206c23789b712f210044a286ce82c7002c45e82ef001622f409b88b50cee065c3218b2716a20a0c45d8ad9116e11d464f812f158a11843bf877717922d7448c890b02c6029c5d68a5510b62a2416a8131135e06dc52082b482c704dc56c819716a222d459386430be2002c45e8677116e11d464f812f158a11843bf877717922d741418919121622ec3eb8743056e295442d8a8903ca04dc0cb800b12160adc0988163117907960988149135e06dc52081e505690b56055800b02be29b215acbed174630a421d88b7164e174462e88bb187a0b5c22c889908ca10fc36987a717d62acc448849883cb079426088890c7e1ac436d89e1044220720b1c8b50cee22dc23a815f07fe052418c88bb0fae0e6457585f10e8621cc4b487b5028e1e9c02985e113da21041da8827144e196c11a835f0d5204ec5368163021a01dc2c282b4856f065c1418b51026e2b640978ac508c21dfc48c88b50cee22dc23a8c9f11761f5c57585f10ba21d0c43982d5001622f40af82b685ab04c40a489af07462aa42608889105218fc4dc873f0dba278431d8641111a224416482d509990e8e6148c3d0eee2f245ae88b70c862c9c45d874318ba1ed421f86d30f4e266c39a889115c2148c544843b08b211945598223150a00642f241b7873222ec3a188b50f7227d44698827123505162bb8873028a06da1bacc9f08c90b5e64988bd0d8a2fb45b68c9f015d0ade0518a6c81af22cc56280d6856b219c47042af916a17342d3427f87761e7c5c241f5987a30a411188d70a5624220f3c4e5193e27fa0e1ca411479065e45f841d032e054c45f41978c6a00541508a6c82bf08cc0fa407d88ba2f0a005c15f001604dc45a807d08f222ea0afc12f1165023608689ee80fb22fc20e800b011a22ec09b88b5135a22f40a2807d0dae1f742ce84330ade0cb409e81bb0b0d01f645f88bb001601f420e81bb0e8d01f645d87b500fa1e92005c08d00fa22ec0af88bf0e86002c45e8145032e1b5c36c85c904fd065e03e815f117622fc3a187b50f49002e005803900fa22ec3da815f117e1d0c45b86d30f49057e45d808d032e057c0e1812f1165057e005815f083a0c9c2418015054229b20cbc00b135a065c45d807d0da61e9a0cbc039116d002e005819700fa22fc20d88bc815f079c3838484801702340cb807d117622fc2f8874310e61cdc19680af1572102c15788b706360dd410e8acd17de327c5ec8b51026e2b643218b270016149461e87b51852317445a812f11662b142e884070ae211846138bbd0eee0a344c38b5d03a22c5c32b82231566119443e87ed0fce1122157c8bb00fa065c45f86d30f4d07ce614807914120766614822311ae24bc4164197811a22ec0cb874310e6107405787b500fa04dc45a812f116607cc0ec88bb0da61e920ecc1d912fe206c43e844883e704dc09788b3117602340cb81c3116a1d0c3da807d0ae20dd437888b70da61e920cbc12f16a204dc057808d135a327c5ec8ad90c862c9c005852511662b14230877f0eee0a345ae85d9116a174461e88bb1852317445e865110fe1a9440d8a410e362b84544807908b2065c64888bd187a28141d18517116e235c47b85671881065e45e841d03e502be03e8197025e0ad403e808d055e22dc05788bb116600e40e142b5825e01f404680af0be20abc45b83b1064e107445d87b5026e22d415b823b02622f5415a84cf0cee2e7215bc8bb00fa1e9a15ac8b308ba17344ac840083870f5445e40af825e02bc2f785ed135a01f404688bb0e761ed43ee8935117a21fc3b88b0282df2e0c1e840af82de01f404682af116e04dc45a88b3084626b445988bb0e761ed445e887f0d4a15dc40d87f70fea02bc1d18ba682df10740e140af8d4a1ed443f8c1d0ef21dec459881b0aee1cec4d482b5028a1f7409882b706a61004330860b1172253c33c880a811b04bc45d80af079a1d3c03e8137116a22cc21f8a9d039613d404682d70da61a1423a8a370f661034057807d11760f3409b88b5093e22cc046846f02de00e445e440d8b0600244ef85f3081a17c427d440d8cc2172c2ab866c85af04dc45a807d015e0f3424f88b3011a22ec237816f117a00e445b416f91762a74276874f10de15dc40d894509d6213c20685c9063222a434d82d70d6502361e6807d015e04dc45a849f02de22ec54e84ed116611bc3a788bd10de15dc40d894503d21fdc2fb8663011a221425388b70da61a1423a87b30dd6160c30785ac894f17dc2c88791021a264224fc3cd026e22d405788bb0e9e01f454e8aa909da09ea200c49f11650f3645f841d064e054c1e643bf91761f4c4ba42af91761f4436987b50e7624d2057c3bf015e100403e88bb116e1b4c3d340af825e02ba14bc1070f9102be09b83bf0802018403e88bb116a22cc23780af007222f41d8821d0802102445d815f052e0c9c4c88b53027a04c45368921021a215c00088f3055e272c3408a31125902be01c88bd0aee11bc437821d081225fc11680af0d0213b41968c051476064c4954401917e0c9c200447b9566119645e8c930d8a214a225c97f139e25e220dc8bb0f4e1d0c57586d911c50efe0978137116a22ec45983bf08f229c409b88b51166106c1df807d0be222ec2eb897f08de) (q (ReplayFast.packedGroup 6 0x11642d0847a839b22ec36987a6834b04bc5624159917620c436987a681db2d544a040bb917a1a9461b40b5916a197c2c989ba80f72c4c61c80a901422cd456c88b511662b142e88b830a8d01ce43d872a80e32424238830680b71a3c44b8643162602a2014c21d076200a403884668097208c076402f97d60a6c58c880b10061752016c71510362762015c43b00f208bc5ec402584ba30a461e8a0909a611ac0168b41156631040db855f0e560d1c53a8c4d189e0bcc0e98aef0ba5003600688b7004a1b4c45d40278cf619c40c3402590821e9c45d400d876222ec420884700e608ec0068bfd0f690036205821d007a22ec0b3802500e6009c4208837108e0034193803d116600bc11d81cd0176016c02584f509d202d4549802b04be22ec36987d70f45012e01e802f039a016c025400d91760094459800d111220dc422840b064e10a401e8167039a08741b48a29042a0dec1e583c500f502ee4598a8b12b622f41cd855280b708ec3e087a48097030405b804b00562bec12f4027807a22cc0e68acb00b6009a03dc8bd0ff22a2c2b14073804a017c4594071809609a202fc41d15bd016e0ac803d00d22b2c1e18098804b0094150829f14d900962058845106e22ec0a9800d108e016c20e86f1064e27ec45e881b0f6a1a9443e802480bb025448f405b82a60f92012ca870ffd003645d8889043a2104423803d0816059c037805d007a071c01e81671112087442088470816264400684f500b60f2c1e2805f010e00942c2405b980a016a006c6f1007a059c422840b00e20f2c1e2805f001a03fc40d83490d11003645e800d00e604f42c2407382a62d4a038c03d02ce01bc00f801d11120874420884708160b8402d8073061e054c47a8a710746244418080370176083403d82270f51017645981cd05320f2c1e483c500ba01c402a8213034a2b7a14cc06f043a016c03981a5083a2b7a0d2c23b053213d40d243a38746016c4ea43a3878a01c402a89d504250c065568ad1078a01ca020cb4f168201042dc830086c72db41b14395899624545a7436389a62da4189435f88a229141f140d795b2035c45a435b89f2113218bc85500590c065518ab3133224e42438300860f088c4cc8ab308ee24e43c382d686030c1c20982d789de108421e402d941230f401642d5898a128206ec1d701b909a6015826884432db42318b69168108164e5899280a722dc45a847500a5008e01180c083e708845334197872a0eac1c84167825e065c45d8137116a002423c88b281db152c4c7402d83e606540fa4009832e04bc459800b00120bbc45e857710de04dc45a88bb045a2baa004c02d01560024005899f14d900b60168a71001100b6016812f001222ec0cb88bd10de22cc2bb8137116a002c4cf8a6d086208b2016c8b7026e04bc45988b50cee22ec3eb8475032e17c4076800b07320c6453383b50b7e15f40b38137116a22dc23a800b073203b418c8a67117600243eb802d133e018409d841e82cf2bac10286dd111a224450e89b102620d142c481670b8226bc02989d1020a252425a84a509b21afa102c8bb0fae2bac30987490dba0c044d8402d8732081417e802d04ae1b4c38f8a1c82c301844cf8a6c80d701ac53640ed832e22ec0768891111a10840058233046a08ec45b812f116600245a88137116a11d40988a6d086219dc0a489af05ae05840308aa905a90b5e45b8137116622d409886770292065c53688bb12f6002c17e897f12de10c43eb847500d6209413584c309be13c44e58535128a1a5c54d85f285ab19dc2f888b70fae2224414894913be1c8436186af0d620b244e842b597da22dc62e8a891746150c2328ab3044614f443188ce8507023c28786ac82af0d8c4d840ed8016065c09b88b5025e22cc07688b70be222ec0048283046608d40ab42838bae16ba076c00b032e002445e82d5117617c4076874f11121ad443940ed917a04bc005800905aa08cc11a892516a20a0c03080ec82c322f40058233046a0584030828385da30f445b81371166327c32188bd0016249411d8bed15b22b1423088b50ba2309c3bb81970506317445d8b2717922d7448c82d7046608d449282b485af295442d8a891746150c2328ab310aa14f43a1826f148222641ad820301f6039a16ac233046a10740b042b580da03b20b1c163117509fe3da873484430ed410741638da61e9a004c009025e22ca0a2cc2908b22a8c5a0815f1882281446e8a850e21002609b88b51176065c0b1800b00120bbc237888f0289057e6148b4f02bd06de61488fb11ba2acc33489950e55058e005800905de22f20afc38116821214429878113b5053619684948013242c09b88bb116a22dc0cb8aeb001225fc0988149025e06da004c8b7026e22d433b88bb032e17c43eb847502c61d0c43988bd029a04c44d78221096a2d0c13f89e50a6a2ae400487b702bd088609b800b032e22f445b88bb10e6058c45a84750fae17c45758677026205341cc82b5055e173441385c70476189c314857d0592183418086c31686088215ac197026e22dc0a488bb116a11d43a18873085a1ed42f083170e25057e441854a829b002c0b1814d02be1e320b1c197001604dc0b182b5116a15dc45d8aeb10e60bbc11642b7898222244f042b5826e22d445d819702c622dc575897f0262052409781b683cb) (ReplayFast.packedGroup 6 0x91c1ce831b023a22ec41e87a70db20c543da81c71066210c10e800d12ca254c45e87e711c62c0c35289cb0e8a0bdc4968b3700b2015c02a8175024604943fd83f710220fe4397829305221bcc08c89708047059c03781c712560a9c152829500b2015c0b58055010e25bc19a802280a3122c11d87a680430cb401688b708160c6c0d28889108620f4196802d08160dc445e87e70fca008460289cb1175008645b8a3b0762041c00f8021003608741328267042a045c067823900a2064c044808b00890696421883d065a00b445b821d08160edc3f88813020e22f43f387e51176069411d8739139624b20d2c7a7117506860548b3516920a1c6134101884a272c080418392de21aa016c02d025e22ca0c0c7b5017505a636987430f6a15420b0ca5516260f44544872902b31d2c5fa404b829e2cc2016c8bb007a071c44388830e86012c3da86d30aa204dc45a8159137a206c3528a8b17e61bf44bf82cb0e321e9c33b84750662223441e86910d8e00b420887010aae1a0c2d1858882b3012c09b800d1112102c45e83190d8a324c5ec8997007a059c58980a9112e1dfc59a8981116a174456c88bb0da61ed447b874318ba327c40f87d70e6a1bb45a88a4116ba14742ec80bf02b22d440b38b1307a21c6c0978ac482b309741908485164e06d40978aba817f1d2c4fc89e6809704dc05f8883110e00f445d874302c2073445a897f02d2223441e81a5164e060421085d115b22d440ac8167162627d452080f7139a0f445448729042600f4441888711761d0c0b088b512fe05a4446883d0e962cf430c861b0c2e012c0538649034210840e68159038e25943eb847513ea16fc3ef8823165e12241ec85cd0a7e1c9c4e5848d006a080a05fc883110e00f445d874302c2073445a897f02d2223441e81a5164e060c09780be8307058445a897f030627d452040bf807a059c0e68b5115b2058445a897f1106221c45d8169111a06043a1883d034a0704593842102b22c4c23a89f5017e29040f88aba838329544fa8a41051506965a186290c56188c02581310291060e4418887007a058445d8169111a060441e88b512fe05643a181c703a606940b4883d02c222d44bf81cd02b222ec3a1803d038e259452a867708ea27d405381c1007a029c0e387df151e22d423a867711761f5c210896508160c6444581e50b7e04343128a7b13de087c4d887a10dba060c61241c183821f5c3d086dd148612ec11341c183821ed43528a8b0f8a21f440d8a0d0d161c745e141a5834a2cf43a58a6112ee186430d86170096029c0f8846d165e283c00d87df0d46097c45041a5839a2d4401e816716262b6426480f7166a2d7424d81d30a9a176c0b48421116a174462e800d1112327c0fc84a3070206940b4883d117622342108161116a25fc3a18c5d007a071c0068889187a327c4438cab195a178c502880f06fa2a8c1448a8504462acc3958a7518822d04614807503821f5c33b847502ee2f4453c85350dba13d44e58625096a0a0c34e86910b7e294c2fe8701091906960578c9105de06940b38b1310aa2acc2af872b10f611143b0812f1589069661483a9036e06943b0425f8f72292a0f8c03d1106221c45d874302c222d44bf8169111a20f43a58b3d0c32186c30b804b014e19244fc81a102b2071c4b285bf10460f642cd87e10e4207c445a87830bfa04c424841f18fc6097c09881f084bf2cbc50787df0d46140c591404b916a264c10287d708ea1e8434b85bf009614d20c0c8b514d629a44d5867708ea2c642aa88230b9e06043918b950b7d089e03b8c2483a707345a8803d02ce2c4c56c84c901ee2cd45ae854d0bb605a42108161116a25fc2e8815918ba00344448c3d193e0bf461481d3195632b42f18a05101e0dec1be80e714fe0a2454281d11546084c19788cf093607e41ca8b4103b21f2a0e9c03d05fa30a40e68b5102ce2c4c56c84c901ee2cd45ae854d0bb605a42108c5d001a222461e8c9f03a604bc51e8227098a058445d86d300f9089e5978909119e074424d839504462acc2af88530e56324453a82ef0a31084e52a8475017d01f640d871d00f902fe01e80a711be22ec3a181c712ca1f5c33b89f50406272c52686dd148612ec03b80e1017d080e05381c700021a7427180cb027a29f20e9c03d05fa13140b4883d02c222d44bf815911761d0c00181d3007a058445a897f1176029c06d89f5007a071c545847e83a71f5c33b847513ca2f4436e87ab13961a5c2168131029105a60b088b512fe22ec006896502d2272c0e941f988ae04bc56241d391761d0c3da84a08303208c40a8180839b22ec3a1889302c200344b287bd0fce1f945bc416191761d0c443888312ca22f40b08893039a22d4338859308ea1f5c27989af0caa135a0e6c39906320ecc2ca8a6682c322ec3a1813702c203dc52086d304dd058645d8137116a17440e6888d16a200f40b38b1311761d0c09b8ad9099222f41778b3503f22d741cc81c7001a222461e8c9f0f6a1b4c2a8812f158a266c1e8848f03a60bb403a82fd0406058459382b5035a1bb450141d3807a2d440b38b1315b2132459a81f916ba22d462e800d111230f464f8887185210ec22c84651566084c1118b2703a618a431181310921084e6148ad9158a266c47b8b1309922cd40fc8b5d17da317443187c70876))) (q (ReplayFast.packedGroup 6 0xd04614864b19262a9422c848506ea282402b8ab2805f22ec004802d116e0ec4012815100a2102c02d8c91117a00f40b3802502962c9c0a88831107e00b45898b5115b21324230877f0a9a2cd45ae8917116a17440048c5d11762fbc45b800d193e2224205802f116e0ec409d821d061a098c4558033020e257404b8c170852062c03f8b02805f29540438b8317461ccc0178019003a25dc57288cf006d00be2e8803d02ce2c4c0a58b270e6600b45f78ba3073a324400488b7084222ec446883116a23174010800d111230f464f888700ce0bb41af8aa300e6041c60a8a09117a1a9425482c7101e2ef453f84d3119e21541a38ab3005d01ce5f788b7174619dc1ce8c91117a0ec410e8c030e72110c0398151133e29b2039cbd90f6a1a9450484a9090a05dc29a8537096a1e8439882fe80cf19dc1ce8c91117a22ec4468831107e108401688b7076200f40b381c700123174444821d17de003461e8c9f110e30a426584591546019c22c8c91117a2c4c0838c1503d632b4502880f150a29fc0a040679806099c39c84430b420c2c5858ab309ba32b40bb85ab06f214dc51a806f0f4213d426f820d14b60b2a02dc3890635015e5448a4f0445014621083910652231a01bcb6d06c602ba017c2e900e50096004802d084200f45a881c7005e0094053841701a606fa012c8b51112327c006802d18ba002401e8167038e108445b840b06520c6c1d88a67010622f44bf8131176624145c9800111762234418883f16262b6426484610efe153459a8b5d122e008410e8bef110e259452a86771396021c01b88ff133e015c3af89a3097629040128c1516061a9439c85390d1500de0168bef007a059c5898ad9099211843bf8b3516ba29540438ba3116a22f44bf88bb139619dc6488831107e153448b81c718ba00840068c9f111225942058bd9151611bc5048037084a1e6c25d84d10a721d6417f8a5309521b84242402f801200b445b83b1007a059c0e3840b14da01a401783190636016c533402f805a29b42188131116a04bc418883f1176008444488bd12fe015c45a88bd12fe00f40b38009005a22dc1d8813b14da01a4218813d038e0cd4013812f117622344188b1316a22b6426484610efe153459a8b5d122e31740108889043a2fbc0068c9f110e220c205818b104a01ac03089dd14aa2c9c04380d71746019c5ec846f00a210943358b6d115200bc14588cf070629042938a0e80cf00b45f78ba3117a25fc45d8a090fba324445e8831107e00f40b381c718ba22ec444802d116e08740068c9f081608b43da80ff02da019c15c84df141a280c5f98ae511fe1212041cb1315b21324230877f0a9a2cd45ae8917116e0ec410e8bef0d8a199c1a0895317b2324c2fa8033162e12141868a0914aa021a02dc33b067e05b202bc03d02ce22d445e803d08de26a458184250cd60a741de88a906a6131c28583b90d6d014664881c7116e23fc17e848515ca00cc5018271059a110c172400991760084444802d116e00f4205823b00ae20fc4188893001208bc11c823712de071c1c78b930636022401688b71176015c20588890842224c01e8009071e0c6c5c98051045e2f641d88b51106220fc62e821d001a327c362812f007218441b88ac5164e118402d852501061b140e388b7047208dc4b7822f17b22c4c5a88bef00ea2b9c5988911069224c419a854503160b8464982590f76295419c885b00f6035c58b87c703fd020e09d88b7045e2f645a88ac508c22c9c02d85250012071c11c823712de2c4c11d88bb187a24c419a80690f7606fc4888ad9021e03340d08111022a2d740d981e3122e022c186808300460b7421481b10d3e000c2b4408b964e2c4c4598ac508c21dfc4e68ad9185222ec3da8bd918ba29540f080d7170604ac09687c7060a07ac5068bf31925022645e8a8b00b204bc45980379176060445e88b7043a1a243528aaf01fe12a40b682a906f6019c15c84f5006d021e0f788b515b217440b7406791761ed415482b3171d016640d8ab480af08ec02ac8bb0f4d01461c78a3a80932df4011c059172100862058889005a008445d803d02ce2c4c45b832d1726039c18d83b1108620f45f7800d00460c341858309180a171452a8c5d09e213b426f8b511872251452080a9117a019c1b68b350a9a2d7448b805714ce08ec3d340238816222401e802d107a008445b832d17260c6c45d8167038e0ec410e87a7047600cc533842900de0124011833f02d6016459582dc8047012401e81671626008401688b70762222410e840b117620f4006832d108620cc51d8b93063601443d3823b006606b41338a67182e10a4011805502962c9c46a8c2900de30541ce86d9062a31740e380e717de30f464f8965117a32443f388e316061a940dd89cb0e8a01fc17b8b51125a290452a8b370a4a1064033805901522cd44e6816b16ba2a243fd8917162e28242658811177a051202bc8bd05de2f6401e8167162630e405480e700ce2cd45ae8b1700722c9c3628c93193e0e5c1cd89e3158a050c2708a09119e0d8c057404988162224006802d065a20f44218833004222ec01e88b714762e4c18d8051076208743d3823b0066299c60b8429004604f4091812506760fdc45e83f91606012403f81370089015601e81670042102c01688b7065a2e4c214806f086a) (q (ReplayFast.packedGroup 6 0x22ec2798743046101de0e38069015602da039c0a515e9017e06c80db0cfd012645d874f1552286a001c003145100de50686f48053059c01e400b917a206c34440078016001c45d86d3116d005645a84750cee2f442df857d0db9002e003823b083a00a4003823b1176054c193841d001629c41ff8015041a051c218813d0276017c2c2885707ae0f74378811b01f20e94105820880532b7c4594015883a001c005823b1176051c36b86d9111e093c09e813b0f121092005c015000e0f840a9841d0bbe0a7c1f088bb028e0e641a68a6d064a002c0e38b88802b107445e83e102a604f409d81a2800f05cc03b8037007a071c45d8153064e18cc20e83ff02d627ec45e82db015a01cc00a812f11660ec41ff863302de0c9c2ee8b930de2043420e832707fe054c0b589fb117a1a9420e832707fe054c0b589fb117a206c03b822f043a00f40568073006e0b6c365818914e206bc0e388bb0c6612a43fb837b101a201c1bb856d0052224c4288841000e06fc21c87b1184627cc3b6862d150e0bdc5194029845e00f40e388bb0f4a2afc05987c1129601244e580d1027604f400080cd030600a42144015916e005423a826f00d2028c462847f098626d429a8097026a153c2aa813112fe052421686ab040905ce09b88b482df22ec44687b70f49001e09888931122232c3ed86c7000e03342a040ad806e0c9c1ff8153083a05ac4fd88bd05b61b2c0c4803d00ee06bc45d8633014e13d405680ab0f5602cc09a80150f6e1ec444883b1043a08bc24a813b032e2e0435382430952110c0b7832707fe054c20e816b13f622f401e80ab002a087403b822f076222ec27a8495027602b45c082430886029c223416f82de001c33780cd045605cc54386f082df202440386f082d70a7c1508a6c81fb269c07e4135825e22ca03bc037117618cc3da87ab09da04bc09d813d116622ec0a98327083a29c41ff858513f6083202cc16715da222a01bc03d02ce071c45d8633083a25543eb88b714e205ac3da88e513da20ec03b8237047200dc45e8059017501de1ff8a71076222ec0a98327027a04ec5d9858513f6060201bc3ff14e222ec0a98327083a0f844fd812f03460a844598433026a00dc45a807708de29cc537416b91761f4c18787d7116e08bc1d8821d07fe0c9c09e813b0b0a08420a2c18702760cd20a1c01d003222f40fd828e828314cc45a412d91f61572041ca09010503f645e87df0f8603f2095c8b70762194a094c017003a007c2274123838e0d3c1a881fb12de29dc20f412190aa07d208ec8b711ee2fb45ec8c3d162e114423582ed1341045e12482ac822b24f412b4111913e0be2083c153020e22fa087c137116a174409788b2820f0554004882081fb0e6433f40cf8012033a077c5ff00121ad2067c6bd0d6903361848c0c81230cd40c581828117206c2d240839626020a03fc7d3097900b63e98469098214fa00ac03d02a6107419383cf11761d1c03f80cd026e22d445b8015112600b44bf85ff10c21f945bc401582a6107400a8a6c80ff054c20e8a6d002a03340488137014e1074175867b116e04c45118a711176022c0a9841d0122029c536829f116e04dc066813105d619ec0c48a71144604f419981d703be04ec0d7858d032e232449e8963053e21b43198137116a22ec00086a701de01fc3dc804f0c9d01fe35381af083a065c0a98189145a04dc0e380a708fe0ffc233807f049a0bc402e85970a35022e369881b0f6a21e43ae808a819b04bc45940c784fe22ea048c137116a024445b88bb0cee2f4406384f1025e22cc536897f138d031e04888b7026e22d431980c712fe04bc45940c7916a19dc45d8bd10fae120204bc4f509e6297a048c41d02a60c9c09d813d0b0d022e31987c481132b6404388b50ba22d042318a090ab22fbc0a4891281072d04042822080ff2c1c1fa886d07a501ce33d867505d501be284850b0b61019e45e85730cb1017609881f280b70afc3c94057916e031c06c826080ab2e6c2654051819a048409488c8809313d42798186806722fc43685b70cb9009645f85ff00121d0c44988208047025404888ea80430254048816a801b059c01e4009804a06ec01088bb12ca0034012893f07ea1ef445e8743112600f40b381c70012222401688b7043a102c024831d0b8a0ec418d8033111601bc01181708093015c01e8167038e04f4006802512ca22ec01087bd117a24fc1fa840b005a002444988b700921d0c2e28051006e10c407e88b302da03fc0c787dd00a9015e09b88b480a322f401e88b7043a01bc034831f076212b2024c03d01320dcc07d806910320c7c02e403792de2a0c20f4025826e0092017c27504ee06a2012c02f004a04bc562402f825e22ca012cb510012317445d8021005a0034444840b004a00bc45e8972805f00f40b38b1315b21324230877f0a9a2cd45ae8917116e0ec40e3821d17de327c362803906320bbc5938b930636299c5ec89cd06e20cec1a0833f162e324c0178a09006e121404280c317062544024402f962622dc0438a8914aa06b41868032804b00b401e816716262d4456c84c908c21dfc2a68b3516ba245c45b83b10012317445d8889043a2fbc0068c3d193e221c441840b08422234012815102962c9c4e68051005e1b1433383190c2229b41cb81b917b20c6c4a3842b162e) (ReplayFast.packedGroup 6 0x8ec186812a81ef22d445d87b501ca002407b8a410cee074c0df84df04f614bc02d816a81d700f40e3807501d506be13c80e505160614067419f81ca002413c8033015a09d2037c5fd00dd056e07280090fde1fcc13a4159807a00d427e88e68243051c14b4113964e059c589810f08c2309c4e688bb004a2d445a78079162e17ec0f28bee81fb0c640ad40f9807a22ec0128b5102ce2c4c2cf8aff021e245c2ed80ef834a29040b040e5917602ca06dc03d119e056444c40b58ec61d6c13a409788ba0392046c12f116500a61428604804b00a445e8024808f04840ca81d8808b22f440d82790f6a0b1c03e81a90859010e45b83b1043a1ce2014c1c103a2025c18c8029073622dc1d88a66805300f401480b3026e22d40e888b30b2613cc18c819f04fe19c40e389b3008a010c01e8045026e22d4459859309e6074405980ef01f2036c1fa81bd04fe19540f081c70ce20c640128a23008e0b5407e40478f6a0d6c36981af0f5e1f543e6881707e602d42d286990afa07b2021c8b704620ec4177830d043a04ac10a841714ce010c1ce87b5144a011c39781bb12a61a1c08685410b521a342fe4047801210d40468244808b13cc0e881b3007a074405984f3116e08c409b819f0b8a04ac24583190762299c10e80ef07ea00a40e3813b037604f41308953008a1a1c0898046833f1ed427980b303a2128401c88b682170fb421340eb8096151201fc0990215006e01e819f003603ac01f83a710bd007e00f801b117a080414742b3807a10840e887ac809b013424d839506210ab62698380812f04d404b4049826a012445f4025826a0092077c13501dd002e09a800a854b04d422588be806704d401940cf826a033a004c135001101c609a8070816b04d405a4169826a05a445f4163826a058a0dbc135036d057e09a815e83df04d40f74139826a04e445f42a1826a214a0f5c13503d50a7e09a872a853b04d426e40af826a02ba14dc13509090a6609a857e83e304d40f84211826a0842106c135041a22fa0e4c13503910a5e09a8820839704d40e541e9826a07a20f2c13503c9078e09a81e2816304d4058404f826a013a0f0c13503c1074e09a81d2839b04d40e64293826a21b445f41c1826a07020dfc135037d06ce09a81b2852304d430388be836304d40d841af826a06ba145c13511c506b609a81ac835304d40d441a5826a06920d1c1350345068609a81a0851304d44b94193826a064a0c7c135031d062609a8188830704d40c14181826a06020b9c13502e50a1e09a8c0082df04d40b7416b826a05ac00488d0850704d443c88be828f04d40a3411b826a046a07cc13501f1036e09a80da81b304d406c40d1826a0342066c135019909fe09a8578816f04d405b40b3826a02ca056c135015909e609a8ab684ef04d446388be84eb04d442c40a5826a0292051c135014509c609a897b117d074609a83de82a704d435a402f916e00bc48789e2800f2acc2af8006826b04f420e832702a604ec09a407b848e098a003c929133a1bdc003405597de2c4c56c859f187a01ec06b8529122e074422c8a4f00a909a63bf8461025e2b12040c0811549099658b8b13091e0f44552831683cf23b439281e7000d085620a88b681072c4c4e685fb0105021658984d3010a0c4a006c00d16260852130c0fb10ea206212cc29704cd02e65938b130172096212fc2bb1851070e5ec88b3141206d45f788cf15e6070a043c0871165096652a88cf02b20a2a01dc319081200ea12bcb1307a2020a07ac0d501e9073e01a845f067907160e288b308020d4c0e78a5c849f30f45ad8222849b01e441a424989a60e020eccc3d10aa0762121c45913fa20d211ccab30cd2086e64988bd193e1b1410d4215958a22cc13c871b042908b60a581ff148e04a407f83e6844f00e445e40218042027c3434221825e22ca0f9cbed17b2047418b8aa303e5086e4cc821a83e726640f9421b8c8e001a10ac9cd0bf507ce339800680832d3c02083ac83df170c3ec81f2815702ac00988c080ef01dc4584007800e07bc23b405f80be00f2109c94b1161015e064805682c3144c0b0405980b200f2016c6770059048e0b3812282031b7408041ed89ee07b2108c8bb0f4e22fa06ec1c701b9012e0b3804a84170544548420984420ea2101c799007907fe0b38aec824f059c58980a90992049c56c41f9966a1534590405980b203a20fac5731022086a043cac5010d001e00382d682cf059c01e40078dca001c2094097812e22fa077c0ef117d002e00588be819f033c45f4009801222fa05ac0b5117d0106003804082c7058c45f41f3856e22fa0f8c863117d07be00384868393072445f41cb839622fa0f4caa9117d07964cd88be83c7265c45f40b1816222fa027c04f117d078627388be83a71d7c45f41cd951622fa0e0c8ad117d06fe49188be836712c445f41b194e622fa0d7c72d117d06b644788be835321f445f41a58dda22fa0d1c97f117d068625f88be83272a0445f418f915222fa0c4c1e9117d060e54e88be830329bc45f417393ae22fa0b7c453117d05ae3e788be828f1af445f4135800e161a08dc7e5117d03e643288be81b721a445f40d9909622fa068c839117d033630088be816f180c45f40b38e8622fa056c7e7117d029644888be8147223445f403b87620874445803a812f)))) (q (q (ReplayFast.packedGroup 6 0xc42022c03d0606042a018c03d0062033405b86dd0f7204dc45a827901ca0a1c212812f0d3a1a5c00f813111661d944f9806e80631ee409b88b504f20394004829704ea04bc05280a3116604c454b819f093a007c43b83a10eca04140ad87eb08b500a61a381b6803f015c01e4003800604f409b8051003e017c37386e30dd21c5c03388bd04f222ec45a8029152e04ec0188287086218140274031807a03940048275008a055402b4029807a06b445d88bd039a03940e38031008a01b409d802880cf04bc459405f916e09cc117821480af267c035403181ca046c198401f803e1084072800300a21b8c37487a4803f04c409b88b50cee0144001822100ae017c37386e9026e22d409e80e50012288c00f85e102aa25bc114899f022e1daa00fc03d1176009405381c7030e077c0eb80030442015c18c839900a21ba409b80e50e3a1c7c38b8a23085a10d400f81fb133e06a41ab828f06de0db40188114803f00f421a88bb004a029c0e38187063204ec001839900a21b9c374813d01ca107c0358069035227cc00f83f51142019c17d824b16c5017e0288003116e09cc10a4057807a029c09d800300a21ba409b88b5027a03940e38233045e08fc120858d12de22dc03480270e3a1c5c0398a23085a007c03581a880a322ec012805700f602fc02f803d017e000c03d82211176015c36987b5004a029c0728167038e055406680b7030e0c6406086a5039a206c4f5828912222e8437f82cb0842115450680df0b1603240628197028e249c17e830300a2179c0c940c1807a01ec02b8003014e071c18c88bb004a007c2c581a501d611fa02fc1a50012039413a827907ea000c01e8399014e071c18c80eb00be11fa05fc00300ae01ec05f832d1176009406080eb034a015a075c03d0732029c0e3801f0b160944109835705f60c0c0ae8165030d030602b80bf034a00f400180a7038e11fc00f858a817f22ec3da80e5015a046c198407b9176015c3da80e5117a01ec056811b066101ee01e88bb117a073435280570da61ed400180a701ca071c09788b3103627ac37f847f141a162c17e80050089015e01e88bb017e01ec00188b7045e029c02b80c105de22f2060c03d019a02dc3ee81c7039a11fc4f5812f116502fe01e807b000622dc11788bb014e03940e38009017e000c17788b6817f22f413c81cd157a09d40a6805704a60954060407b807a000c45b88bb004a04f405381c7030e05544b7890b00f622f4177800280f722dc11780e5001209e413a814d0762086403d406796ce00f2024cc9f053d005e01e81c702ce0d341a5816c800700f445d802516a22f640b38b13026e2b642cf8525099222d43da8c5d027a029c07281c7021e2c9c00b842100ce2ee40978ac508c21dfc4e6828d16ba1764024896f14fa01ac01381311852000c45b8bef162e2a941218239043a0ec418882570e36290407a84df04761eac4388531187a28942884003807a04f4024896f002e108445d802500d630a40b3813b083e01a4105813700ce2ee45a88bd916262b642cf8525099204bc56284610efe0a345ae85d9164e273447b81f103ca044c3e38bd904ba30a412188bd0d8a0c6447b88bb0da6324c0128b510f6a31740b38b27193e08e40af81eb062206d461e88fd119e0b4c1d88a61000602fa024c03d117600945a88bd902ce2c4c09b8ad90b3e149426480a700ce22f45dc812f158a11843bf828d16ba176459389cd19261ed462e80e5038e0c8c024823b046e03c41c588b717da0d5c47b81f103ca2c5c3e38a090492021464f82390d8a0dc414d831102be162c56182e902b21ff45c68bb08093019c45e88bb004a2d445ec8167162604dc56c859f0a4a132400b8bb9025e2b14230877f051a2d742ec8b27139a324c210804903e21f1c12e80ca8093000445d802516a22f640b38b13026e2b642cf85250992019c45e8bb9027a04bc56284610efe0a345ae85d9164e273445a87b518ba043c45b8bef061a03ac58b8c29154a090c11c812b0622093c12b871b1482074c02440cb91ee0c8c45d802516a231745ec8c9f0d8a251c0af8a09036a2fb446783b10e9627e45ea85a480cf03dc09b88b50cee09e445d813b0f6a039400481a308de019c01e881b039a1a943da8025014e071c0aa80b7030e24cc3ee80cb0595019e13a819f023610c427682d1021a124c198803d01ca09e40048275065a206c35280a7038e22dc186821d076224c41338a670d0e0d0412c81cf0de6019c39740f7825e22ca00bc0e5002e06bc09f813304f5005e45e88bb004a2d445938167162604dc07b89cd002e2a245278bd915b2167c29284c9051a2d742ec813d023a22f445d802516a2059c589813715b2132407b828d16ba2c9c4e68bd9027a058c45b8bef01d62c5c6148aa4823b047445d88b50f6a05aa08ecc3d0446060c08e81b30485060e62e823882d722ec07287a5030607a4364401782d6280400b8bd9117600945a88167162604dc56c84c901ee0a345ae825d117a167c29285d9164e273445a87b518ba04f407281630f4a22dc5f786d701d630a41268aa50472093c0f483be82d72f6445d802516a2059c589813715b2132407b828d16ba097464988bd0b3e14942ec8c5d027a030c0b1816b116e2fbc1bf80eb1412327c0af41b381d630a20b5c8bb0f6a03940b187a5116e) (q (ReplayFast.packedGroup 6 0x7400c80e5021e00240aa8275026e2b642648b4916ba176402f88b717da23dc58b8c5d03c6309c4e68a891412134c02483f1117a3244572811b015a327c0f989cb15b501260018019003a003407283f50012055400f8bd9164e059c589897711aa00945a88525026e2b642648b4916ba176402f88b711ee2fb458b8c5d021e078c61389cd1512282426982ad0da62af421b8c290f6a23f41888ab30cd2012452c87fd119e1ccc0f881e5158e03b435386a51442100a02fc02516a2059c0018977164e2c4c00480e5001a0fd40aa8153026e2b642648b4916ba09d41968151029e007c5ec8931025e22cc56284610efe2734544825d00de06e4536803100f23174010800d00ba03941fa800904ea0cb4018800304322b3408f8125193e007c5ec8b2702ce2c4c4bb88d5004a2d442928153026e2b642648b4916ba176445a80a3014a007400c8381061a0ebc57282a115660c440238b411716192c25c856080bb2f3c64840319852097c153893680432c9c0b38b1311662b14230877f139a2a2450481b500422fba013c3110a1a0fec14e401f807a009400f88b7045e04f400180a7038e0ec4013818702a225bc195821904c609b40394027803e03540698a9e803f00341fa802516a2059c0018977003210dc0728b13164e327c09b812f027a2b644598ac5099211845a4877f16ba27342a68a890bb6009c01888cf0936017418c832b1922054400f8c2900da0e541218c5d154601c461e8597160501760128b51000625dc01888cf027a017400f899f12dd017601e8c2900ba32440018019004e00945a8816712ee2c9c589813715b213245a48b5d025e22cc56284610efe15344e68a890bb622d464f80a709360e54121806d18ba2a8c033807101be30f40e4805e806304dc45a812f1166009c0d18167162600245938a3d14822a5c0e9803102aa00ca036c02516a2059c0018977164e2c4c09b8ad909922d245ae812f11662b14230877f139a2a2400c801d004e2b942a685db0262327c383820f00da1c243da807c80db126c5f68b6d00d9017601e8027004a2d440b3800312ee2c9c5898137025e22cc56284610efe2734544813b026200340e383f106860e641778c2900f60e64006816707e204dc45a812f1166009c0d18003086e03945898b27147a29043dc8a9703a6234c21282870dba017434e8691026a0b9c45f407b919e0ea403d820f00ba0ed42c6815100d2244404a868680f700f40128b5102ce000c4bb8b27162604bc4598137158a11843bf89cd15122b642648b4916ba00341f88c2905de10ec188854d0bb6090c45a80270346242c0988c9f086e029c072882d18ba2acc334829f14ea310461e87d10272072423a867703de13044e582ab0e9a038426281b108ce00d40804027807a00945a88167000625dc5938b13026e2b642648b4916ba04bc4598ac508c21dfc2a689cd1512176c45a813d121604c464f800d07ea007400c80a701ca071c45e8c93051e050c1bf83f107d20fb41cc82ef0d4e25bc53e802703ae077c13e807b119e28f452087b911a61d9441385030c8901ee1778bed17462db4036cc5d02bd019e0128b5102ce000c4bb8b27162604dc56284610efe273454488b5003200745728c9f15460a840388ab3187a019c0e4888080cf0c4403983a880bf00f40e381cd08fd00860f888ce801b000c02f800d027a0caa006c03d00da000c21b80e502ce071c004800d117a04dc45a807b00ce00f40b38003001a22f407281c7011600f459381671626000c4bb88d5004a003445e813715b213245a48b5116ba14a445a8019003a2b946488c9f00da017c09d812f158a11843bf89cd1512176c046842f152e107c520899f18ba28f461488cf09360e5412182a115660c441d483b1039a0082046c00d117a324464f808d070e00f4001800d117a0734010408d804a2d440b3800312ee2c9c589813715b213245a48b5d11aa14a40978ac508c21dfc4e68a890bb6017c09d858d116a068c00c801d15ca01b4037805d17da29b45d18001133e31742128c29072a090c55182a100e22acc61e8311034222041d4408b820e073404c407b8f6a1a9436981cd0132055408380a5014601ec0458c0b1282067c20884b313a501ee09788b280cf04bc459400d807a000c07d810306e604ec45a800d00ce0e641ae813d0245019e01e827900da000c21b80e502ce071c00487b50da6073404c81ab02aa274c13a8bb9023602b40458c0b0b79003659381671626000c4bb88d515b213245a4802516a22d74294837301f601b400e8019086e03940048c9300ce226c046849706aa0d646148bd90d4e0e7436f87b511ee17643498191148220b40068a3d038609344678b41009a143410d812d174a1ff46208bc1096e30f2036c03d0006017c00e8019014e22dc1d8821d00da000c02f807b027a0caa03dc03d116e0ec40e6802080db22f444d80fb13de0bbc1b9813b063222cc049836912620d541ac861100da1ed4202821507261a9c1ce8397142e28b414081190de600d422f8466804300f40e381670041017e01e8167038e054402f4073807a08bc10e83b11726299c43a83fd080a228c06e809d01261a1a037c3b104ee0ca4533406d807a069c06e4067807a059c00181c700ea027c07d809902a20c640fe8a6c80bf01a404c405784f21a945d3405191fa) (ReplayFast.packedGroup 6 0x22f40aa81c701ca03445258911043e2b6407c812f158a035c5c188cf010a0e0445e88bb004a2d4462e800314aa059c0878b2704720c641d88311008e21d417a887114822a3200fc8b711ee1cf464f84d30d8a02ba00ec01d000e22ec3da8003116a19dc00484750fae1b4c0d2812f02620a8c5208149003e279c01b8c28803b22dc5f7801d000e324c45e8bd915b22c9c0b38b130006295405089cd117600945a88c3901520a345ae80f9116a19dc62e8b17193e1b1418c812f158a021c5c18a09010a0e04057823902de0c440868083147630a416c8751007a071c03a804b066a2094536401d800e2f6456c8b2702ce2c4c0018a550142273445d802516a230e4054828d16ba03e462e810f029e054400e803d000e324c45e88bb0f6a000c45a8bd915b22c9c0b38b1314aa02844e6802516a230e4054828d16ba03e433b8c5d021e002402887510059014645b8bed0fae1b4c0d28b171482327c362847511ee0584504829b054605cc01b89e6803b30a400e824300a224c4016812f158a035c0438b8300aa22ec0128b5102ce2c4c0018a55187202a4050828d16ba2f6412e8007192622f4010842115b22c9c4e680f9019501565f78257062208e2028c03d15b22c9c0b38b130006295405089cd117600945a88c3901520a345ae80f9003a090c0038c5d021e22dc0d28a4104720584028403791761b4c0728003018e1ed433b8009032a11742f080970df6147c34c80b500b60812016c15114d9001e01e88bb0f6a008405180a50842000c45a846f17b22b6459381671626295405089cd004a2d4461c80a9051a2d7407c867718ba03940048279034600dc12e8007028e272c212833104ea10c425d81d305a2268c45b8bef193e0cb41618a41021a163c1d88a09043a0ab4269836500aa053c498812f14ce02e41a0802c80ab00f40728003116a068c45d87b5000e0cc445b846f028e09e40048275065a10941d8802516a2059c5898a55187202a4050828d16ba2f6401b825d17de282433b84bb0586272c4d1858f09a62b6459389cd01f20ab40e98a41193e10c40e68021014602942108c5d14da08dc0978a670172005c016c34719220bd45518311036e2acc15081e702ee294c016887a800f00f445a81a31176059c0e6881b04f21ed4237867701ca071c00481850dae046c466818f033e1bf40aa834500ae22ec01080a3031e206c36b86fd068a029423e8003116a11bc0c2819f119a290408d8001004a2d440b38b1314aa30e405480a1051a2d745ec803704ba1a9413c8ad9164e273407c867718ba01242ea832f0e52233c0da80850702327c00388bb004a2d445ec800314aa059c589810f164e0154282400785ea0c44003803d1176063c40d86d70dfa0d1400185d50f6a1cc441680a3014a11f40aa88cd1482059c0e68bd9004a2d4462e8a5501ca2c4c0e3810f164e29d443d8139088222dc5f7812f00be2b1415c86b901322ef202bc0bb0302015c0d48911095615ec32684af026218bc20781490982131a02ac12f1589012601e8075038e00242b982c71002012c16284c3027a29b40c580aa806f00f445a81a31036008400188bb08de2c9c0b38b1314aa02844e6867715b200945a880e5021e2a240b08a41119a117c3df84df028e109425d84db0a2a140c50786cd0f360e1200ec03d17b222ec0128b5102ce2c4c0018a55187202a4050828d16ba2c9c4e68ad9021e007407780788043039401080cd016e09ea010c12f000622d445d80e500120a5c45e86c5193e324c0a98bd915b22c9c0b38b1314aa02844e6802516a230e4054828d16ba03e462e8ac5010e2e0c12e802100c6058c0b58bef14120214057402195b2000c52a8ac517060394004829717b222ec0128b5102ce2c4c61c80a901420a345ae8b27139a3174087801f148206940e588b717de01541328238803f00f45ec800314aa059c58988bb004a2d440438c39015202841468b5d00f2097459380d7158a2b644e680f918ba02e400f81b506220e0411c401f807a000c52a8167021e2c9c0b080db08c500765f788b702ce2c4c0018a55187202a459389cd051a0202006c0b916d9000e45d8c5d007a007c5ec8b2702ce2c4c001897711aa00945a88525014e01240938b4916ba17640e3818703ba077c0eb800d003a006401b80670da62fbc58b812f004201ac01e8167000625dc0128b51003e2f6405381c70092061c0ee80e5001a0fd403386d90dae051c0978021164e049c5a48b5d0da62fbc58b80cf116e08ec01b87b51626235429285d9003a006421b8ae50352067c2c78431193e01bc02e815e80d722f4649837f07d20fb413e8c9f02bd019e00f80370f6a000c21b80e5025e22cc033881b00ad019e01e80a7038e01240978025030e077401b801f17b22c9c0b38b13000625dc46a8b510a4a049c5a48b5d0bb2043c56c8ac508c2309c4e68a8904ba00840ef81d7001a007400c88bd19260dfc1f483ed04fa327c0af405f807a28345f94037807a000c00c801d001a059c1f888bd15ca0fac01280a7038e01240c381d703be0fbc13e8c9100ea007c5ec8b27162625dc46a8b510a4a049c5a48b5d0bb2077409d812f027a22cc0108c9f103609a44e68a8904ba0104035818b04be2a643da82b90d4a08ec01b4049964e059c589800312ee23540128b51003e2f64292800d07ea))) (q (q (ReplayFast.packedGroup 6 0x24c40798c5d04de23f40748a41193e0dcc1b881b701ce1d5a00cc03d0466006409d8334803300f40018025038e001c210814b046605140ed81d504e208ec0b3826f00120e640228137116a11d43eb8a6d071a01a4488847f00320674071801a805b00f4001802f007a000c003802d071a00940a58167071e08ec00481c700ea24440cc87d704e203cc3da80b1118601642a88a03030e076c088402f80c229b2016c003007a0024030894714d9008e001803d00c21d4453640098da60022010c003026e10241958a3913e20ed40294009800600f400382b3026e22d433b8bd1117a04bc45981a3001204c423a87d704e209e401084f1139600cc14380010d2e187c536814100c22c2a010c003007a22f413c80070566071c09b812f116604c445a867717a2068c00484750fae029413889930776189c3108491028200cc52686a308e6019410385511496023a00fc9cb000229b2003c007042100760018287044d006601e80030296071c0b381ff1222222c18c817902f6055c1b3401782f20d8200ac03d0006059c0a581c70336008c475809b06d5003614a81f71531001e05986d3000d002e00180190075001e0018007117a00e445b40078db21b5c0048120800b073401e80030296071c0b38337002e299a001c1371176000c45a8677001622dc5e8801f117a0034278800502aa067a002c00d116a22ec09788b3003e22f40d1801509ea272c5fd803d001622dc09880031176007409788b3029229540b38b13004a2d4404388b50cee2f443eb847517da2b6459380a1139a30e4054828d16ba03e462e80e5005a00f40b38069001622dc09880031176001c09788b3029222d433b8bd10fae11d407281c705fa09ac41284f109be130c23f8a030a6a2a6c002803f07e2008445e402d985209bc2658243148202e45b6804d047209e458587b508de0a9403e8287052210b2006c03d003e324445e801500162fb445d802516a2059c589800314aa30e405480a1051a2d7400e88b7026204bc0438ba31166052464f87d7116a11d405180a515b22c9c4e680f90cee3174072822b0a7627143d5858f0a0e05dc520800d0535007e00a800b116e04c400188b508ea19dc45d801d000e108400f812f116626bc3eb80a3014a03940048399104e1d542c482c112361c343cb89cb0f0a0a8c12d82cf01a21dba00ac8bb003a001c210800b116e000c00f812f116622d433b8bd10dba00540d18a151179007e09788b3007a001c45d813b0b1a01a41198335046a25bc492823b001622dc0018131116a19dc5e887d708ea03940e38149003e13c426f847f005a0bf404888250b02280c261823d0a6a100c0108a9a805b00f40058bed117600945a881671626000c52a8c39015202841468b5d003a001c119813b025e021c5d18ad9164e273407c801f09be290405c853d16da0e0419a858d00d2071c23f84f1116e04c40a4823b116a19dc5e887d708ea31740728c29009a08e40d1828704f2067c21286971616050454d861d0a6900860d18287176d007e01e800b116e000c45d80070276163411d87d7116a11d4072853b149a1eac283824100ed002e00e8421000e002c33388bc801722ec45a801f0002002c0a3812f08de22ca005c03d003e2b640018a55025e2b140b38b13117600945a880871166002c13c8c29003a001c11788ff08422c9c05089cd187202a41468b5d01f222d433b8c5d01ca043c0048275193e0cb40a682ef076208640cb839f192200840e98bd105a229045f7810d01722e8c2658b6d041228e4121815f036e1014101802f05c5008600488b5034622ec2378032803f00f445d813b066a04bc45a88b3034600245368431004200f400e81c7025e22cc45d88b50262002c13c800701ca0364177801f0d4612a41de83830f2a1d9c34a8035145e051a010c46f0065007e45d801d000e0bbc6488c9f01b222d409788b30346000c52a8167162600945a88087164e035c005827911fe028c0528ad90142273461c80a9051a2d7407c867718ba039400f84690b9a0abc2e386150c3a2cf458488cf0592126c34e84a90d220f1c38586ef17de20ac5b686bb02be131c0bb87d30a69007e13c801d000622d433b88bb004a2d440728a0f119e007c23a87d702922f6a00fcad9164e059c589800314aa02844e688bb004a2d4461c80a9051a2d7407c849b18ba03945f78b6d02be294c3da81a8801722ec00388b5025e22cc237801f007a22ec3da812f1166000c45a846f0762206c0d186a504f2001c17e816700ea00741178677038e055405b80d9028e1f74000818f0092087c177813b001612a419a80ff0706283409e8a6d02da0aa437f80ab04e61c14261873908861b0429a8a9b0579007e0cf8431133e29b200ec01d117a001c0b182ef116d001e003812f1165007645d82110db206ba003c8b5117611bc01087b5003a033405b814701b21f7434c87531282001c5f7870517d9001e45d802516a2059c589800314aa30e405480a1051a2d745ec8b27139a008405187b5003a033405b87dd116a11bc0a38699128203643a98345014a11f4544825d000e324c45e8ad901f23174504801f007a22ec0128b51164e059c589800314aa02844e6802101461ed400e80cd016e1f7445a846f028e1a644a080d90ea60d14052847d15122f645048c3901520a345ae825d000e) (ReplayFast.packedGroup 5 0x267c53640058006002c0088009116e0424002400b807a000c00488b7000a002c0308930801700f40018009116e001411b813b066a04bc01c800a800b04ec01e8003004a001c00488b7003231740308167000a22f40e68b511626071c09b8ad909920acc52a8501166a2d745f78bd9162e07e40a5812f14da22cc043800f042e0a545048c9f07621024194893701d227c400a86a700420ab40138003007a001409788b30032001c0308a6d001a002445b821706520ec40748409002a0a5449b86a70042039c0988c9f117a206c0b381c7026e22d4237800118ba0bb40e68bd9014602940a58023006209e40d6812902da272c212891d00362034403854b150d008e001800917de00940b380070566295409b8b1316a2021c5048ad9158a324445e84c90a022cd45ae8b1703f222dc45a8421021e09341ed8aa300822d046568311101e2acc14f83c100460d1a013c29900620ac40b8817f05bd008e2ac85491481008645e8009116e2ef414981f48037000c00382b3026e01fc45a4019800600140128b5102ce2c4c003813715b213241598a550a022cd45ae800917de2f6458b81f9116e30a409788b3158a021c50483db07023174001803d001222dc45e8007004a08342188a6d042e09e43da86a5009e29046148bd917de059c1598a55026e2b642108b13021e2d4464f83b108120ca40748131159607d45de891301121564014400b807a000c00488b7117a001c01288b3041a10c45368217103609c43da81a90d4a09e40b381cd038e04dc45a814b030e04c41d88409065203a44f8817902ea07145694005800a002407e88b6800b002445b80230006002445b80070762001464986c517b22fbc01281670566295409b8b1316a20e6c0438a0915b213242808b3516ba2c5c0fc8c2907b6090c0058b41193e009a005c03d0006002445b81ff0016030a002c0050079002601e8003004a059c0e3814b001200640a28a6d00d205f4488401982d2000c0048039007a000c62e802d004a2d440b38b13038e001c09b8ad909920acc52a8501166a2d742a684210032002409780870bb630a421d824317da327c0a581870cf622d409884750fae09c436987b50162290400d803d0006001c012814b038e061c33d8137025e04c40b382b314aa2b64562800f00262c4c0878b510ab226ac0c6802080372db41d4804d036e08e43fe81a90732209c1604019800600f40168c29001200940b3800705662d44589813715b2132452a8501166a2d742a682710842043c11d801917b2176409d812f071e0e3456280870056090c00d803d000600940b381c702d200240a5818700d205f4488401b94da)) (q (ReplayFast.packedGroup 2 0x9e41418025025e22cc40d8167038e04dc45a846f039a001400488b702960bbc1d88409043a06b4006803d001222dc10e800707621ed4002822f026e22d4009800100de007c212825304aa091c0278225017a010c221867701c100360a28a6d086200743358189045a2a1c00b8a5c801700f40018061000a) (ReplayFast.packedGroup 0 0x22ec0028009116e000417788bc800300f4001800704e2002c3da81a90d4a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000202000008000008000000000000880048000000820080000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000202000008000008000000000000880048000000820080000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000202000008000008000000000000880048000000820080000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [43, 53, 59, 87, 90, 103, 107, 159, 183, 205, 213, 230, 234] 0x44000202000008000008000000000000880048000000820080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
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
