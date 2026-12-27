import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c66891)) (.fork (leaf 0x1c61ac33863) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xee19c1b827)) (.fork (leaf 0x1b627c4d88b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21d432855) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xcdd94242)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23646a899)) (.fork (leaf 0xda1ac3282d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ba36c6a8d3)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023e4748d9)) (.fork (leaf 0x19a2b44688b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xe65c5388)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xd219c32849) (leaf 0x10de14266))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x2023f44087d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1e638c69873)) (.fork (leaf 0x102a03) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xea15429815) (leaf 0xdc5b124a)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61d439853) (leaf 0x128649276))) (.fork (.fork (leaf 0xba13425845) (leaf 0x11d88a)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11620c05803)) (.fork (leaf 0x16e2644b893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xf45e1258)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b635469893)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xee19c2b847)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1de33c5786f)) (.fork (leaf 0xee1cc33837) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd55a3246)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1de1bc35867) (leaf 0x1398c2))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb5d64234)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x7)) (.fork (leaf 0x340580a012223846010) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xecdd2254)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf61bc3584b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x17e2dc578a7)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x18628c41803) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe0dba372)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13065927a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xc658523e)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xba1540e815)) (.fork (leaf 0x1b22844c889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xfbdf03de)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e234467851)) (.fork (leaf 0x1ca1b432825) (leaf 0x131832))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2744d81d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ea1d432835) (leaf 0x140850))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd1d9c244)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f63746d8cb)) (.fork (leaf 0xda1942682d) (leaf 0x138840))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb1d5c2b6)) (leaf 0x17a2c4568a5))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x10ea1b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1298a2)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be3646b897)) (.fork (leaf 0x1d21e434867) (leaf 0x110619430))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee35c5b897)) (leaf 0x3403805089e13826048020))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021fc3d83f) (leaf 0x146685286))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xdedb624c)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61ec39853) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xc2d7e23c)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e27c4b817) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xf85e925a)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 9 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 80 [79, 78, 76, 72, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1b235c2c857)) (.fork (leaf 0x14227c4d897) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1021e434859) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd8daa248)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021c437831) (leaf 0x124e42274))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb9d6c236)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7506a)) (.fork (leaf 0x1aa25449815) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf05d9256)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1b235c6a859)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x115623444))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f63cc5d8b3)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13623445883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe3dc024e)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ca38c62865)) (.fork (leaf 0xfa1d439865) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc9d8c240)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762744d88b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xff5f725e)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c64851)) (.fork (leaf 0xe61ac31823) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1622b41882d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23a472869)) (.fork (leaf 0xfa1d432835) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x122814)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x10e1d9)) (.fork (leaf 0xda1ac2682d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1f63cc6d8d3)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e27c4888f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe75c738c)) (leaf 0x2023045f8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21a433829) (leaf 0x134838))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ba3544e895)) (.fork (leaf 0x14227c4c821) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1021f43d83d) (leaf 0x145683286))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xdd5b324a)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61dc39833) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0xc0d7a2f2)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x12222408809)) (.fork (leaf 0x16e27c4b893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12d82a)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b635c698c3)) (.fork (leaf 0xd219c23827) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1a233c2884f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee3d479873)) (.fork (leaf 0xee19c2b837) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x124818)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xde19c2782f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb7d68236)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x6704e)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xee5d53a8)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x114621440))) (.fork (.fork (leaf 0xca12422843) (leaf 0x17a2ec5a8b3)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15226444809) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe2dbe24e)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x2023846c8d1)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc7d8830e)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xbe15c0f817)) (.fork (leaf 0x17627c4e89b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12f82e)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x105e04406))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xda19426845)) (.fork (leaf 0x17a2844e81d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da3945686d)) (.fork (leaf 0xf21dc33857) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe214426849) (leaf 0x123816)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xe21bc3384f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11a804)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14224447889) (leaf 0x149862))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xeadce252)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c4b857)) (.fork (leaf 0xf61bc3686b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1be36c4f89b)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14622c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xdfdb836e)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be36c6785f)) (.fork (leaf 0x1e61cc31833) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xc4581300)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722644b889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xfadee25c)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b235462895)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xee1cc33863)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3cc69873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x101153) (leaf 0x12589a)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61dc3a873) (leaf 0x126645274))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbcd722e2)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2744a815) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf25dd256)) (leaf 0x19e31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1c23646a899)) (.fork (leaf 0xe21b43584d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1be35c678c7)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1962ac45883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x128820)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xea1cc32835) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xcbd9031e)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xda19416825)) (.fork (leaf 0x1b62744d81b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1005f93f0)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c2344678c9)) (.fork (leaf 0xe619c31823) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xda1ac1682b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23a472869)) (.fork (leaf 0xf21d42a835) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xced96242)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1b43584d) (leaf 0x1378be))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1be36c6b8d3)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x19a2744680d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xe6dc638a)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21a433865) (leaf 0x10e615266))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14227c4e891) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e634c59873)) (.fork (leaf 0x1021f43d875) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xdcdb224a)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xbfd782ee)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x14620c11803)) (.fork (leaf 0x16e27c4c897) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xf55e3258)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1a433847) (leaf 0x10960b264))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023c4688b1)) (.fork (leaf 0xfe1dc33857) (leaf 0x141852))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd5da4346)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xde1ac2782f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb6d66234)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x4e01c)) (.fork (leaf 0x1a625c49883) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xeddd4254)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee35c63857)) (.fork (leaf 0xde1ac2582b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x17a2ec568ab)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15224444809) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12789e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x2023846f8d9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc758723e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xea1541a815)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x10218428821) (leaf 0xfcdf225c)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ca19422825) (leaf 0x105603262))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x20230440841)) (.fork (leaf 0x1ba2844e895) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da394668ad)) (.fork (leaf 0xf21dc39857) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe214427811) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xe21bc35867) (leaf 0x11de34270))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb2d5e2ba)) (leaf 0x17a2b44682d))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15e27c4780f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe9dcc252)) (leaf 0x1a631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c63857)) (.fork (leaf 0x1d21a433829) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ba36c4e89b)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23d4798d5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xdf5b736c)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe618c29833) (leaf 0x12d653278))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc357f2fc)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x13a2340e80d)) (.fork (leaf 0x110197) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xf95eb25a)) (leaf 0x1b633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e636c698c3)) (.fork (leaf 0x398370680ce18823026) (leaf 0x133836))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xd219c32863)) (.fork (leaf 0x1be27c4b81f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1021e42c839) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd9dac248)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x125643484))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbbd702de)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2d44c895) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf15db256)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1368bc))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da394668c5)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x19623c45883) (leaf 0x14685c))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe45c124e)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1d439835) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xcad8e240)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xffdf825e)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c234467851)) (.fork (leaf 0x1ca1d434865) (leaf 0x103e00260))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x720dc1a833)) (.fork (leaf 0x1422744d895) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d239454869)) (.fork (leaf 0xea1942a835) (leaf 0x13866927e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd0d9a244)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1be3746d89b)) (.fork (leaf 0xe21b42682d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb0d5a2b2)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x15e27c4788b) (leaf 0x148860))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe7dc838e)) (leaf 0x2023045e8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21a433849) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1422744c821) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021fc3d86f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12681c)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xda14426845) (leaf 0x11e80c)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x15222414809)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xf75e725a)) (leaf 0x1b6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 15 7 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1b635c69893)) (.fork (leaf 0xee1bc33827) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xea1cc2a853)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd7da8248)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c437869) (leaf 0x13a844))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb8d6a236)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x72064)) (.fork (leaf 0x1aa2744a893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12b826)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x114e22442))) (.fork (.fork (leaf 0xca13422843) (leaf 0x17e2ec5b8b3)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1922a444809) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xe35bf24e)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d439855) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x120810)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762744d893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfedf625e)) (leaf 0x1be33c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 22 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b6354698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xbe15c27847)) (.fork (leaf 0x1ba2f44e895) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23bc678af)) (.fork (leaf 0xfe1dc39837) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd45a1246)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f636c698cb)) (.fork (leaf 0xde1ac3384f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb4d62234)) (leaf 0x1de2bc558a7))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x5)) (.fork (leaf 0x16228448889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12a824)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ae34c63897)) (.fork (leaf 0xf61bc35863) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1da394568a5)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3cc72875)) (.fork (leaf 0x14624c41803) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xe05b9370)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x11f80e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0xde13c1780f)) (.fork (leaf 0x1722644a889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xfb5ef3dc)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [85, 83, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b23544a855)) (.fork (leaf 0xe21a433865) (leaf 0x10d613266))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x2023c440871)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f63cc71873)) (.fork (leaf 0x1f61ec3986b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xdbdb024a)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x13b846))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xbdd742e6)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12c8a8)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1b435865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ba36c668cb)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19a2444688b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe5dc4250)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xea1cc2a835) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x121892)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xea1941a825)) (.fork (leaf 0x1b627c4d893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1308b0)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233c66851)) (.fork (leaf 0xe619c31843) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x620bc1682b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf21d432835) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xce595242)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23646a859)) (.fork (leaf 0x1da1b435865) (leaf 0x13783e))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x19a2b44888d) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe6dc6250)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xd219c32829) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227c4e899) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1e638c59873)) (.fork (leaf 0x10a17b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xdc5b1360)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61dc39833) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xbf57723a)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12620c09803)) (.fork (leaf 0x1ae2644b893) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf4de2258)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b635469853)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xa213c2684b)) (.fork (leaf 0x17a2744681d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023c4768e9)) (.fork (leaf 0xee1cc2b837) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd5da4246)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb6565234)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x87)) (.fork (leaf 0x12e25449883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xed5d3254)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be35c4b857)) (.fork (leaf 0xf61bc3582b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1622bc568ab)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13224444809) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12781e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x10d1df)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xc6d8623e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x13a2540e815)) (.fork (leaf 0x1b22e44c889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xfc5f13e0)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 21 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca1d432845) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2844e895) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xf21dc39867) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc214427811) (leaf 0xd1d9c336)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1da1b42682d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb255d2b8)) (leaf 0x17a2c45682d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x110a1f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe95cb252)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1be3646b857)) (.fork (leaf 0x1d21a433849) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x17a2ec4e89b)) (leaf 0x1101a1))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021fc3b86f) (leaf 0x146685508))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xdf5b724c)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61ec39833) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xc357f23c)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xba1340e80d)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xf8dea25a)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(bitC h 15 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e635c69893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x20238440861)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1f63dc79873)) (.fork (leaf 0x1021e434839) (leaf 0x142854))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd95ab248)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021c428831) (leaf 0x125643274))) (.fork (.fork (leaf 0xd613425843) (leaf 0xba56d236)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x79072)) (.fork (leaf 0x1aa2744c895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xf0dda256)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b235c64859)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13683c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ba354668c5)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15623445883) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe3dc037e)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ea3a472865)) (.fork (leaf 0xfa1d439855) (leaf 0x13466127c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xca58d240)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1422741081d)) (.fork (leaf 0x1b62744d88b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xff5f73ec)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c234467891)) (.fork (leaf 0xea1a432845) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1d239464869)) (.fork (leaf 0xfa1d42a835) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x122894)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1101d9)) (.fork (leaf 0x1da1b43584d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ea3cc728e3)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe7dc8250)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21c434867) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ea3545a895)) (.fork (leaf 0x14227c48821) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x145683504))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdd5b3364)) (leaf 0x1f62f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61cc31853) (leaf 0x13c848))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc157b2f4)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1322240c809)) (.fork (leaf 0x1ae27c4b893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x12d8aa)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 15 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee1bc33847) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb215c2a853)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13e675282))) (.fork (.fork (leaf 0xae15429813) (leaf 0x124898)) (leaf 0x1f22e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1de1bc3384f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb8569236)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x6a054)) (.fork (leaf 0x16a2644a893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xeedd63aa)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc5a8b3)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19226444809) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe2dbe37a)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023846c8a1)) (.fork (leaf 0xf21d439865) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc8589310)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b627c4e89b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfe5f525e)) (leaf 0x1de37c6784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 22 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ae35469893)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x106605262))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xea1942a845)) (.fork (leaf 0x1ba2844e81d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xfe1dc39867) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x123896)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be36c6589b)) (.fork (leaf 0xfe1bc35867) (leaf 0x11f637270))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb4561234)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc60881)) (.fork (leaf 0x14224446889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xeb5cf252)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee35c698c7)) (.fork (leaf 0xf61b43584b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f636c5d89b)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x18622c41803) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xe05b924c)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61cc29833) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xc4d82302)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b22644b889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xfb5ef25c)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 13 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xf61cc35863)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3cc59873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xdb5af24a)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf61d439853) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbd5732e4)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x640a813024043084)) (.fork (leaf 0x1aa2d44a815) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12c828)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1c23646a859)) (.fork (leaf 0xe21b43582d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1a233c668cb)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1288a0)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ea1d439865) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x121812)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x15a29416825)) (.fork (leaf 0x17627c4d893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x130830)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e2344678c9)) (.fork (leaf 0xe61ac31843) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xde1ac1782b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23a4728a9)) (.fork (leaf 0xfa1d432855) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcf597242)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0xfa1b43582d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x15e2444788b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xe75c7250)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21a433849) (leaf 0x10e615428))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de33c5788f)) (.fork (leaf 0x14227c4e821) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1021f43d85d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xdcdb2362)) (leaf 0x1f62f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e61dc39853) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xc05792f0)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14c868))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xf5de4258)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e635469893)) (.fork (leaf 0xde1a433827) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xde1ac2784b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1418d2))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd65a5348)) (leaf 0x1822e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1bc3382f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11b806)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x4f01e)) (.fork (leaf 0x1a626c49883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xee5d5254)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61ac2582b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x17e2ec578ab)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x19224444809) (leaf 0x14585a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe25bd24e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x2023846f8a1)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc758730c)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13e2744d893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfcdf23e2)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x105e04262))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xba15426845)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3946686d)) (.fork (leaf 0xf21dc39837) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be36c6989b)) (.fork (leaf 0xe21bc3584f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb355f2bc)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023fc7b8df)) (.fork (leaf 0x19e2bc4780f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xea5cd252)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ee3646b857)) (.fork (leaf 0x1d21a432849) (leaf 0x11161b268))) (.fork (.fork (leaf 0x10210418821) (leaf 0x17e2ec4f89b)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x12622c41803) (leaf 0x1448d8))) (.fork (.fork (leaf 0xea15422815) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61cc31853) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xc3d802fe)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xda1341680d)) (.fork (leaf 0x1422644b889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12e8ac)) (leaf 0x1da3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10c611266))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xde1ac33863)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14167b284))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0x12581a)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61dc3a873) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xbc5712e0)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x610a212422843084)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14b866))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf1ddc256)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c23646a8c9)) (.fork (leaf 0xe21b435865) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3946a8c5)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x19626c45883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe45c1380)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xea1cc32855) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xcb58f240)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x7a0d416825)) (.fork (leaf 0x1762744d81b) (leaf 0x150870))) (.fork (.fork (leaf 0xe619431843) (leaf 0xffdf83ee)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e234467891)) (.fork (leaf 0x1ca1a432845) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ba2744d895) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ea1d432855) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd159b244)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfa1b43282d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb155b2b4)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x129822)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21a433829) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1be35c4f897)) (.fork (leaf 0x14227448821) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021fc3d85f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x12689c)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xf61cc29833) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x11e88c)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x19222424809)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xf7de825a)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 9 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b635c69853)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1021e43a859) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd85a9248)) (leaf 0x1f22e45b899)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021c437851) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb956b236)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x73066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12b8a6)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b235c6a899)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11562326a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ee3cc5b8b3)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x11e23445883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe35bf37c)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d439835) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x120890)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b62744d893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfedf63ea)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x107607262))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xde19c27847)) (.fork (leaf 0x17a2744a81d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe3bc678af)) (.fork (leaf 0xee1cc33857) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd4da2246)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xde1ac3382f) (leaf 0x139842))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb5563234)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x85)) (.fork (leaf 0x1a22c448889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12a8a4)) (leaf 0x19a324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee35c69857)) (.fork (leaf 0xde1ac3184b) (leaf 0x13583a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ea3945a8a5)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x18624c41803) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe0dba24c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be33c4f85f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11f88e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b22644a889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xfbdf025c)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ea3746a855)) (.fork (leaf 0xf21a433865) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2023e440879)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f63cc69873)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xdbdb035e)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba36c4e85d)) (.fork (leaf 0xea1cc31853) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x11d80a)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x10f195) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf3de0258)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1b235464859)) (.fork (leaf 0xda1ac3284d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x102145) (leaf 0x1be36c678cb)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023e47a8d9)) (.fork (leaf 0x19a2744688b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xe65c5250)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ea1d439835) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xcd593242)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xde19c17827)) (.fork (leaf 0x17627c4d88b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x101dfc260)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cca808cfd51661403e7ea8b2ea01b3f54596500b9fc22c427edcfdb160140267ed8afe9fbb3f745794fd19fba2bc27f2cae31fca3f4456a50079fca2b42802c99f0b79400e4ce827ca00309ec3d789ac9fff228453f88a49ffb22fc46c88a49ff70abc2394ff990563fde467889e9feb1ac452386ae9fe726a424e829305f13fc67d685af104216a27f7c0fb134d3fb664f8fb119413cce4d380f71ce203f27e6c08300f53f1e1738e7b05dd3f265848b0b1faf16e404989aa9fa72e3c7d78b909f9f2eb43378bae9f972e744fd8b9e9fb32eec7db8bbc9fd32dec5bc8b4d13e62d3a798cb6301be2d927f5cfeb16ea2d8c5b28fdf1fd63f8c7ea8b751e622c8c5998b451fd63f547f08b751e622ddc5ad8b5d169a2d3c5a08b311fd22c827efcb3713e22ce2798cb6516c62c644f58b1a9fd73fac7988fd5166a3f8c5938fdf162e3f6c5838fd91f963f3c7e98fd71f923f1c7268e4b152d3f1e7e38aa49f933f245594fd79fae2af27e9cfd315953f3e7e78ada9f973f2c5754fd99fb22be2798cfd51fc63f847ed8fdd16922d2c59b8b3916662c8c5928b1916362c4c5808af31e623f447e68ad315aa2b3c5618f3315813cc65718add15be03ac7984feb9faa3f8c7f08b5f16c22d345a78fe7168a2ccc5928fe996222c244f18b0a9fcf2d3c5a68b3713de2ce27f2cfe5157e3eac5604fe59f9a2b0a798c633134d3f565948fb516553f8e7f08fdf16293f867f08fe31faa3f447e68ae515ce2b7c5698ad5159e2b0c7988ac09fc73f7457a4fe19fb62c0a7efcfdf1fba3f6457b4fdf9fb62c127eecaed1f662bba7edcafb1f5a2bf27eccfcb1faa2ba27e5cfcf1f962b627e7cfd31f9e2b227e9cfd71fa62aea7ebcfd71fb2392c7248a949fb33f1c5514fd79f922ac27eacfcb1fa22b5a7e5cfcf1f962b1a7e7cfd31f9e2ae27e9cfd31faa39247238a929fab3f1c5504fd39f922aba7e8cfcb1f9a2b127e5cfcf1f962ada7e7cfcf1fa2391c7228a909fa33f1c54f4fcf9f922ab27e6cfcb156a3f347e78e431c822a327e7cfc715353f367e48aa89f973f2c7e68e451c862a3a7e6cfc715393f2e5558fc993422a9a7e3c99d15313f160048a4300153f0e0048a4100153f060048a3f00153efe0048a3d00153ef60048a3300153eee0048a1500153ee600289cf000d3ede00289cd000d3ed600289cb000d3ece00289c9000d3ec600089c700053ebe00089c500053eb600089c300053eae00089c100053ea64d1899f13753e9e4d0899d13713e964cf89a3136d3e8e4ce89a113693e86005899b00113e7e4cb800a9f3b26040054f9b92fe002a7ccc97d00153e5e4bd800a9f2b24940054f939246002a7c8c8eb00153e3e474800a9f1b239c0054f8b91ca002a7c4c7c7000d3e1e3e280069f0b1f0c0034f838f82001a7c0c7bf000d3dfe3de80069efb1e6c0014f7b8f32000a7bcc79700053dde3ca80029eeb1e4c0014f738f22000a7b8c78d00153dbe3c5800a9edb1e240054f6b8cf2001a7b4c677000d3d9e33a80069ecb19cc0034f638ce2001a7b0c65d00053d7e32d80029ebb19640014f5b8cae000a7acc65500053d5e2f180069eab17840034f538bbe001a7a8c5dd000d3d3e2ed80069e9b17640034f4b8bae001a7a4c5a700053d1e2d280029e8b168c0014f438b3e001a7a0c59d000d3cfe2cd80069e7b16640034f3b8af2000a79cc57700053cde2ba80029e6b15cc0014f338ae2000a798c56f00053cbe003856d00093cb6003856b00093cae003856900093ca6003856700093c9e003856500093c96003856300093c8e001856100013c86001855f00013c7e001855d00013c76001855b00013c6e001855900013c66001855700013c5e2a980089e2b15440044f138a9e0022788c54d00113c3e2a480089e1b151c0044f0b8a8a0022784c53500113c1e29980089e0b14c40044f038a5e0022780c4b300113bfe25880089dfb12bc0044efb895a002277cc3e500113bde1f180089deb0f840044ef387be0022778c3dd00113bbe1ed80089ddb0f640044eeb85520012774c2a700093b9e15280049dcb0a8c0024ee385420012770c29f00093b7e14e80049dbb0a6c0024edb8532001276cc29700093b5e13180009dab09840004ed384be0002768c25d00013b3e12d80009d9b095c0044ecb84aa0022764c25300113b1e12880089d8b05d40024ec382e60012760c17100093afe0b780049d7b05b40024ebb82d6001275cc16900093ade0b380049d6b05940024eb382c60012758c13500013abe09980009d5b04c40004eab825e0002754c12d00013a9e09580009d4b02e40024ea3816e0012750c0b500093a7e05980049d3b02c40024e9b815e001274cc0ad00093a5e05580049d2b02a40024e93814e0012748c07900013a3e03b80009d1b01d40004e8b80e60002744c07100013a1e03780009d0b01b40004e8380d60002740c067000939fe03280049cfb018c0024e7b80c2001273cc05f000939de02e80049ceb016c0024e7380b20012738c057000939be02a80049cdb00a40004e6b804e0002734c0250001399e0028023000d39960028021000d398e002801f000d3986002801d000d397e002801b000d39760028019000d396e00080170005396600080150005395e00080130005395600080110005394e000800f00053946000800d0005) (ReplayFast.packedGroup 6 0x360486d8d82a333378c2498de4a183430470791891c1943064d690c11c1e466470650c1a18226ca805ce2f1f8638c28ecce371f8a38e2809d011168e404c8e68fe31645404680891d91f92402a8ecd1cd16413f265848fc9134a023c58551d797922f2c0c189b0a3ab32fc4d782951979474e0458087135622dc4d251d1a1163e943e8889ea39f31241188c4aa39b2c648788b1aa3972de45bd864f0c9a3ea28e4cd0b1a3a347c6888d131a0a28a467d51c793560c9c1358368a15f26cc4a78951106a42ba8e2cfa91f6a3e9a8e1c3f304de108a8e0c28d057209928dfc7d3214d46f63d5884aa377466449484e6a3731c7c38e9066a36f202c7d451b5904e16b42d451b3935e0fac2228432a363371c2258dc89e871aac7b28f431f5146be4d591ab150621228d6d1a70e6e42828d5c841135546a60e589bc9ecb1a9c7b286aaa34f1cec39f9066a34b0c9418d8fa6a3471e1433686a6a34335546ab90fd110626aa8cfc9b304da09ac4d689ab12b2209c4a4519d8392065a8cdc9b3128e2a0c4a74ffb936212747fd519989f6465e8c489aca32b138c4d951938efe18da8c8c9a920723e9c0239088a31f0e2476e838ea31b0a4c217518b93520f2c7b3c04d05f13d8e7b18f670d5146264ae84ff1365461e4d386391e9646163228fa8a2e3085410b821b1f4e0c5c8b889bca30707340e78fa2a3031d9c3b589a50076034a8bfc9b1091205fc235517d8c5a26928bdc9e5040d45e60be9177828a06cc0cf5175842e05141045173a09a3e9c01b80daa2e311e418c82eea2df26b424083f3083145b622084431f4d45ae20484071f4545a623d84871379459e4d482ff0606276c86d89a6a2cb26ac3d688b3103e25648ad516393621f5415e89a8a2c326ac4238a7710913d2e4d386391e9618da8afc9af1d6e3b1421a515da0720ba28adc8431355456627b83f109d1455e47b89aca2ab08647d35153811a03428a8c87f110a3ea28a7d039210d45364538a5b1151452e10189df040d452624189b0a137051c84d5147857a11ba8a2c9ad0886051c20e5143936211c4513846aa28326b42218147083d44fe4d7828b088244f621c89ff0865433e19490cea277232c46a89bea273014c2cb89a8a26f0a2c1d4838aa17b148c85e5135931620dc303889ea11720dc84551338d061bbc3a950df8eda437a898c6e50dc644be3e68fa4a25b20d43e688a0a2471db489150c19c1a383c86089611355445624e9114a2571df43738756a25326bc24e846ea24f1db43a9512590ea21cc7d451238cfe17a43bf90b2a2431cbc4df511f8c26190288ec2fd1351446e6008c16a233312410e8c4aa22f235c455511585260c12889c0ff134d444633f875aa21f26c41fd910d893a4412885c84b1355435e1f590d6a21319b438750b192da42c2870c8bd21c1441e331865ea20b11a44d851039bee3efc6fc50e7917a439a880c3f109cd43fe3e488a6a1fb35541cf8d56a1f704044d350f98652138287bc96d12e6428287ac9a713ce03ea879c94b14e22542878c0a50ba2269a877cd2f1a8143b66c68fbd1b1d437670c90dca1d70fec26e50e9945a1392873c5eb0f92229c872ca89214d438e2fa898b0ead43862fa898b0f92228a86fc53d0bd219fc84650bba176388a86ed0bb1c41431e86389aaa1b7237c1e689a8a1b30fac86550d789ee139a86ac4e7141e1372869c60f0c2a18ea868c5e70b51433e27b84e0a19b13f40e884e2a19726cc2909092a19317d44c588a4a18f0d9450d8366a18b1ad435c89bea187371c2228dc8a18338342878e0ea17f1fe452387f6a17b074427450bb9c3a3f0470f50b98f9a20d43cf879ca16f12744d750b58de21bbc7d250b38eaa29c43ad50b192e626fa857c6ed0dd63e92856c7c9211d42ae3368fa4a1531c645378710a14f17ac852c8d71145428e3538a630d5142863fe87ff137d3d567aa8fa8a13f25ac4b889bea13b1edc3f7509b883a286c20f509393660744849509993521fc453d87eea12f423c4d950958f5a256447b5059a0b226aa849c4f909c9424621a8a21086d423e41588cf115142363bf8754a11720d47d250899352421c50f82fca10f0c044d450858dce26ca841cfc10a6d42063739072a0ff13844d9507d85620ab47d1507b93523ea483387b50fed41e604885bb135541de4d6841908423afc2208fa6a0a30ad48285075893e1284353507392ea1c3a838c161085d41be4d986e120db257c4a4506b873a0e647d350698e6a419e40087fb1f5141961f584e8a0c718ac4d2506187f6417e29084dca0bb232446889bea0af21ac82b505b916a22b44df50599f0a211c82bc86f1f51415631789a4a0a74104821905185663e8a827c5bb0b6e269406c904d820604147d3504b902e206c7d2504989ba411e19a83331f4541163fa89a89f0b26ac4218f85108d410e4d29041076e3e8c13582e6a08326941db808301a140fe198832f1f453fde40a8ff6a07b0f5481dc815114940e6183830d1f4d40de71f8e4e9fdb3fb465550359fda32a2819cfed194d40c67f68ca4a05f3fb46514fd99fb22f1a816cfd9178940ae7ec8bc2a0533f645e050279fb22efa7e7cfcf177140967e78bb6a0473f3c5da50219f9e2eca80fcfcf17613f4e7e98b9aa03b3f4c5cc501b9fa62e5a80ccfd31729405e7e98b92a02b3fac5c550139faa)) (q (ReplayFast.packedGroup 6 0x40d48159211191940ae8f08c9aa06740cc8159211191540ae8f08c98a06340c48159211191140ae8f08c96a05340a4815901b174a408a814d1d717a147368e69029204240645d151cda3ae2f3a806d00d239a3f248048fd1200e478a98bc401135d4c566f691ff1bdd4c4e47786650dc249ca988cd771aea4c446ba83b91aed4c4645c89aaa1b7436c1e889a6a02b13e4288850d2029453e8b187d1229e26a2824c9b30a3e4122987c9b30a464122986cfaf030a056c09b520b9aaa355c8d0920aa6170edc4d583c1102a211a984cfad0b6216a2983cfad010201ea982c77f24054c0e4d7851f23f947067d891c0a6033ebc1f7813f026d4bfe7d680bd013e01ea97ec98b240546d67d691b4a2f7085c0a2917b22e944064d984f72201433e86789b2a5f700e48ce51079f5e441a84dc9ad0886426a97ccfb104da0fb413250b99f6242e2868cfad21a1434e86989a6a5ef0abc15b8ff913514bd64d9895b11da2522830d06113654bce36081c116f62de43248647242a047c4d251f1a3e226c2978c4991f7e111c18884b4a5df0e3c5108390a5db181c36e8ff0a5d73a7c749838ca5d33a54751838ca5cf0e4c4f4838ca0ab26943148a4920a94b964508a5911514b8e0cd89f7033943d687a9112a17f42fc4d452e19f6a02ea96fc4e513654b7626e89b2a5b7139c4d952d9885e26ba7ddcfbb0f1d4b5e1b089aaa5ab3ec43ce52d39f7e249a968c8f913594b3e3f789a89f873f0c2a552cd81aa2692965c62713494b267da85e4a58f21244d552c5908a26aa961cfb104c94b0687889a30ba54afe42389aaa57b3ecc2d052bb8ff226a295cc7f713514ade3f889a8a56b1fcc4d452b3883226b2958cfaf026d4abe1af89aaa55b0d8c4d552ab86ca26aa954c36913553ef67de83e6a54f0d9c4d552a59f6e19ea951cfad00f54a8606789a4a53f03644d2529d81a2269294dc0d313494a6606b89a4a52f3eac01552959f720aaa949c42113594a4620b89aca51f10744d6528d883626b2945c41f13594a2621889aea50f10e44d75285886e26ba941c435135d4a067db8176a4ff3efc25a527d9f6601a293dc471136149e623589b0a4ef11bc4d8527588da26c2939cfaf0cbd49c67dd8258a4df0bec4d4526d88e626c2935c8fb135949a647e89aca4cf23fc4d652659f862652931c3031351498617c89a8a4bf253c4d94fc59f8a266292ec9471365496e47a89aca4b325444d95257929a26ca92ac9491365494e07c89a6a4a303dc4d3524f89be26ca926c63b134d492e7d685a8a48f18fc4d352498c6e269a7efc63d134d479e31c89a69fb73f142aa522f888e11344de501ba03648bc5c18b8516f62de47f48fdb245e2e0c7f48b7916f62e143238b6516d22d4c8f38b370bee2ce27edc9a50216269c5b18b6916a6479c59b8605167148be9178fdb16ca2d8c7ef8fdb16c64924917924723ce2d5459d900d239a3f248048fd123c6401c56689d5159d49267ed8b63245e26945a78b53248e479a7efcb4d16a63f7c8f35247966e030459c51259aaa44946ab52458ea6299c3ab51338eda44ca921c8b70bea3ffa920c2b905763e8a91fc89f14fa2292900c9b108e211bc4c79200a47b2fec35d8bfca12b42544d6523b87ea3e8a91cc0fd134d48de7d587cb0b2215ea91ac879110226fa919ce7f1f4d478e8f18ae09fb73f6c5b650c1a182384a918d0c11c2148be7ed8b6e9f933f2458651cda39a2c72916c0391d020ba28b8c219042e3e9c139917105dd48ae4d587ad118a210a914c20513fa0822913c1491d8a081a912cd11061e344a911cc490e46312a910cd5510e2355a90fcc490e52312a90ec8bd225a22843e78fa49ee722847b9915aa4370b9c77082e8a433458c45052178efe162435852158d9207247d492139f723e9a908cc850f06320a907cc571892284c625520d9a22200c689520b90f626fa904c9a501a227b406752078efe1d42902cfb1064e4702901c6030ea148068b1889ea3ff12844d751fd852610e28fdc161086d47e617789d305d547de4d883ff23eb127c8f851f3877a422c7ff51f188e2289423451ef935a09dc2868418a3db21b443489bea0bf417c4d951eb935a09cc220841ca3d316dc2dd8fe5934a03644e980d4a02b253440c89aa9e63173c31b50d5a1aa26ca7f3c14d047206627eac3b110e226aa7f1c5930b2a3f8617f89a89fd726b41f8847f0831404621989aea02712a48c64fd39f5615ea7e7c821103a3e927f7c9a71fde27a40804fd987360e5c4de4fcb91462a0444f51e5a3ca3f2c7ec8fcf203a2eac7e9901320223fac7f08fe31faa2e2c5bc8b8d166e3f9c7988b39166e2dec5bc8b091616031c30689a49e632c445928f3116722cdc5bd8b7916322c6c06e8631134d3cc65998b2116622d1c5ad8f3116e140468088b41202a3fa45ab5013a02a3fa48098b5b16e63fac5c64fcba3ae2f528f2cbe717ca47947e58bd6a3cb40745d39025205a3f768eb8bd2a03b40747ee8fdb16e647948098b5c9fbb2e247ed8b6d16c62d945c38b7b13ea2de27edd1e516b22d5c7f391e7a01e2cf28f2d00f20222d0a807d00f23ca479c7ed8fdd23c63f928f3cfc9161d47968e68b1ea3c7478c4d38adf0b2a2b728f1cadd22722b7a8f0cc911f76324a8efcccb1f7233328eeccd922c6336a8edd1db134e360c1e88d80a3b7) (q (ReplayFast.packedGroup 6 0x51066148c3ca79b4f344d8543f8e3e1c52a1dc9a711b650eaa1ecfb11f4950ee4d385cf0b264922a1cc57d1fa550de335871d0e2d50d64d88481228550ce27e924ea86326ac3d6896922b550be2e5924aa8371db4a0d51978a22465aa16c9ab0b6a4f8aa15c811101a26fa915c9ab12d248aaa14c7652221509e8008279135546de8db873d0e82509a8dbc7390e821d0c39e91b7137d509e4078fa8a84b122401d82e6a8473e949fe8fd2a843147c295925ca83f0a544328388a83b1d94a0dc67f0eb950667cb89bea82f066c4fc81a0a82b26ac13a83992551504e90d93ab0335504698b93faa81f26cc29190d4a72f419c3959396a81b04a409389bca8171a343a854099366148c86654078ea229943ab54058b8a190c32054038912052ca0181810331500e244814b04da4fe40cc54018afe3f4a9ffc23d0ead4ff634586891f494fee3469278a7f305fc7d153f78f461ec496a53f5923a1ae43554f43a59e4ad47c08f42a7e71a143418fa4a7e316047e953ef827a057495853ed827a4fae0bc92b0a7d30ba450c82eca7cf26ac2d7896927c54f964d689690f5a4b429f1c9ab0f5a4e2a9f0c7a725a946268c484f724ad4f7e291852d24b94f7698b83e907f626b49edc95b24a94f667eb89a4a7af1e0c3ab53d5836e4f4e01c92e2a7a3279495353cf89fa462492a53cda4f2281c936523b87e648ea8a9c9a50472454a9e5c9ad0296124413b91ef146a4a429e4c26b25854f1e14892c2a1af435c4d953c59d5a3aac96e53c3936613f40ea9194a19b43344d953c19366148c96e93bf83b2075c7d153bd934a08e4040929ca77700cc9d353b984de4b0a9dbc7790ebe1d5a9dac2450ead4ece20284031f454ec6248814b275f065c5018198a75b06849d5c1b3036e3e9a9d4c08d25ad4e9e13b849105cd44f689e89aea313462428789aca74b08f489553a384724e8609e8198a73f00c40c39296a73b17ec925539b811a26aa9ccc8ed11de3e929cbd0a10e4a419a9cac8ed27271edc96a539191720ee44d5538f917222cc45b89a5091200ec174538d9abe358487e8d491a6634e29c5c9ab1166456a9c4c67f0eca1d629c3c68b0c121d429c2c22f03fd4e0e4d7843f0a324a1a9c0c9a5253e278494d537f88fe0abc93b537d935e14a40af92d8a6f7022496653799b5236ea7e4cd9d1af23f229bbcd591ad14dd669b8d4aa6e734dc6a353719a2a34a28eed1dd1a014dbe6758d00a3bf33ac68351e1a3c2477a9b6cc4f18c54dae6278c68a6374c6461c5323984a30e2818cc25187d405e80b8c16a3af475c5f9502f97b62fca815d1d717d94c865ed8beca42347549088d16a3ab47748ea8d02a3bb4774990902b205e32d28eed1dd19d94c869909031264631ea990d31f2642319298fd31d263e314298ed319263a30ea98cd3192636309a98cd0172632306280bd01f202e300a9b4ce5f1cc23ecc4d3904d008e444c1798068a03f475c80f8bee9f9b3eb472b903f1f99475e81391d717b94d9e7298e511f56013483e802aa6cb436c47051c5864a2024409831b2389485636081c124294d8e345877f0bfe1d429b0c99311154d7e4c98652a183264c2ea500b932222228ccc3d70189403e2a0827ea03b407480751cda03a2da48e691991701409e80e902720162daa881d10321814c9699290c0a653440c994535da64a4ca29adcdc51ba94d666e18dd4a6af37146e953559b86374a9a9cda31b694d466d18db2a69f35c47e8534d9aa635929a5cd511ac94d266a98d62a68f35446b153459a5e350a9a1cd311a814d066868d20a67f343c690533d9a1e348a99dd01919ed3fb66378feca67331c47f65337988e316a99acc4518b54cce6238c5ca663307c61851e5a3ca303a997d1e51819403e5b49026a03b40748078b3ea03b2cec5aa50379c4e40da80dce25206d40967138e2aa05b3894715532da65a2fda7eed32d17e9479699691e517f140a68148bdea65b4cb47ee902d204a406c80e8ba8a65b40a45f1532ba0522f8281bce29206d42ee70d90baa183382c86053299c124302918ce0724614c9e7029230a207378488153259bbe440a8f1cddd23c5476e6ed91e2a00f37648034fd19afe3f42804cd7d201143b66bd90ed23b6361a876d0ed1b25484667f91d5a3ba33a280cccbb2031408665c9020a04732dc81151df996640aa8eed02f23ba477c65891d51981477e8ef8ccea3bb477466e4fed99023fb281acc7f206940ce63e9032a3c331e4818502fa64640bc8f08c772422321a8f0d1e119294c8e6309321989a4c7e61b931d98464c6e60a931997fe405e5f5901fa3ae2f62813cb7f2399475e8cc91d7204e407c5d08b7d202d475e8eb8bcca3332d9c805cb3b16a14036567900ca3b32b348065037a06e47648058e34a3b3476471e5037a06e46648058e32a333476471d5103a20637d48cc8deaa207440c6ff51e3a3c637cc8cc8de8a3c7440c6fe5007a00e37c48cc8de6a00f440c6fd4fd19fa2476c6c54fd1a1da365a804d00923b63622804d0ed1b293f267e491db1b093f268768d90a03340647e491d519913f268ef8cd6a03347746725021a04240648ea8cc6a033477c66a5021a3ba338a811d023204247546625021a3be334a811d1dd19c140ae815902323aa330a811d1df19a140ae8ee8cde9fdb3fb48159211191d40ae8f08c9ca06b) (ReplayFast.packedGroup 6 0x3adc92287670ee6081aac7c15302fe4ac2ac6c08b2555562e304908aab135604799918f1f4d561e0608605134d561667d89a91a32346c9068ce726dd560e2fe942eab03269c081809b247155fe94e8e9b253555f65fd8bfd038207247d3557b8796471e0518388a7a30c9c13593d1238d461632191849fbf09dc4d64ebb83323aec0cd51e7934e479c5268fdeaaf31f2445e88a2aaef080475e8204aaeb09c417755738cde4042ab8c59323cd55be0838109137955b609d815325614f261938291279155ae7758fa6a83b1dfca0e53c3935a11fc8f75569936655a420493c322d555a64d984fd25be4b6c0e9903ea78740fc9e15567a03a409ca738b62a96313e4a58556585ca289417655639356558c957553393560234a99850d2ac728ac96b556189fa4b5aaafc8d70c06227aa27d39121b622a2846c603211954167db8fa8a02f1d6452d875aa0574e649f054d19356534496254498bea262c9225315a62a37049ad9529289152862f4875aa01b40345f489a529422d3c815911b29fa405a988d3152622541468f8d2d1a32513aa36d31528d94c7e98a9448a64b4c54992534fa6224d3a7e4d50526223f22803d315200d43b698890eca657403499551e1a8b24782811d4592045476680691d9263e31a2810d45920414ceea2c933a9fbb40347ee5029a01a40a28ebd1d9201a475a996d00d26594756806945923b247528eed1d9201a51648ee531ba01a476498d531da01a476498e5211a3b24034a2c92111a5155768ec900d2055556e8ec900d263e318aaacd00d23b2405a80fd00d23b2407a813d00d23b2409a80ed00d23b2407298cd00d23b24c6461f5331a65e4cc29aed31526b9440e98a9102a6534c5499451e3a62a478a8edd31523b54d4ea829352a6a354149a85009a62240227e8d3111ae63f42aabd5051b3d5556a828da0aaa726940828035253d55460af92b0aa9f17f441b889eaa9b0a441c4554b833239e40cf5549935a3e9c8b682732519551e1f489aeaa7b26ac7d2953d0f4a456a8c3c9a71e5216248c35545a1b6235c46989a905260e22aa1c295135d550694c89d1259954fe9628a73257d54f641288271f4954eea9a8ee31f4d4ec601d8239276154e668891c51a25534e45b94d2aa6f31241178c4aaa6b0e8c1d589bcaa6726ac046850d255d54c64d986e712ea4972a10c6e7284154be5bd864716f13fa64d58d3521fa3fa2a96c14d0cd20822a95c6e722561df45328750aa5337446dc8dbcaa4f371ca778dc8aa4b49e451b9274aa474e44453552184724a72a8fc309061626f27ebd00106b63f5c8ad551d811a023c8ad551b8f9e546645988a0aa2f269494d89df253154564d8848902fa49daa89c14b2a25454e4d2803b076e454aa53c50d294d544e01d8491034554464d492251a39543e9128d18aa1b42ec99390dd2a05542e22a89aeaa1312744d75507a1b6235c93051e58eda02344d2532fa01a4cbc8f2949717d147967ee91e4aa0b26c46cc93171b3540365ce814d173d4c5698a89b0a3b3476401f900caa0738b481b55018bfa172492554ff893a11d29f8c6010b1a4fc2a7ed23d17ad53ee4d7829329f3127496c54f7805e1204a7ac14b033153ce33586c10d5d53c64d585b5110a46aa7a4cf491e8e4922809d013135d435e4d9851f21ad53be486890b1f5150569c892e4a18f431ca0a8fa6a9db436c4698392a9d718042c68fd2a9d30a2c1cc92e6a9cf2dec0858b78a9cb012c02789a711ae26a2a71c7a722ad53864d394df8bfa18047d254dd809a5362a6dc97512f24b6aa6cc02f252d535e4ba852b072550fe2e2943ea9ab26ac80094d38b6e456aa68ca492215533e4d386430b8a4932a66c49f08e9532e2e490d0a993245c8a4d1491359531e13794c5851e4b0aa61c3b9118e26aaa60c033252d52fe8b69090a97b1acc33586b0a9774b64942828b29733b0c7d354b78d6619ac7fa544f9a5634fc6a6944ea96b19bc7fa54b3a3fe4ad2a58c52109d152be23b89bca95b1acc7d454ab9b9e37448618db71b7952a63d092d4a94f0234a4254a59b7a372aa51cc490e5a312a8e6c5071f853fa669c8d491ab5407680e8fe9239952868ec803d2019527e68c949d99de3412a4dcbfb0d9e2ff2a4ccdc7121a372273bd2cd1cee4a72863c9ab01120e74863549797f606ec5fe54959aaa0ebc6ab54179f4e4eac01a9416a92714a4149838914620e52a48c9af2022287c942548f9b5636f2a46c08722d9522e5fd86c917f952266108c28a90f0a4c28f8392a90b052c1005483a226463c8265481820a269aa3fcc490e62312a8a8cd5522a2355aa3ecf571ea24afaa3dc1211f4d51e60a5928a9ed319ac38c8f690d5151de8858f5322b551d614892d8a8e70264970547193524ad453c9044a8df2fec3608bfca8db26bc6dc90c326aa36fc6e79448a88f10fca23546ba09a4a6aa27d34d271a4d3c6b693512012513aa2fc71b28bd518ea3189aea8d3164c4d35079a0f216dc94e546796f62de408f81251f4d51969398fa4a8c70a4489e5461894e3f6aa2fc721137d51766a68d5ea8b701f49515459995a509c6575457893a49b2a2acefb1379514e4d490671f5251463da92baa89f4d546d09449289b36bca25cdbf1b9d3f567ea8fa6a8934d748ed90bb264e40b486e901aa88f10f44de54458e3e3ea2a21c66f25b1)))) (q (q (ReplayFast.packedGroup 6 0x25d41c7924521e208f498492ed04013c2601d848905d6067475a9038ab3726ac95489e12559563e7d795e92116263c86d923f113e22948b19391284a1334269958f131e3ebcaf4908b247e509c4529391113e458caf7959b2bba3c2423f82730de23e9c8e895e09e13263c7d795e9211657bc4a9898f1e11566e0bf803b0912486c7d3922d033a566c09f92d0ab1f26bc09d958eabc300dcaf055efa53212f426684d309a224bcaf795eb12be25644d68143229657b44c7877b280d57b60bf848104724ac4945954b1d6e57b2af7c4bd09a2133494c95eb12b226b40a18481256557b67728fa6abd726ac1db808d2555449e9f99126abd3263c37395a49de33c7478c8ef0abcf1df438755df8ef64e1aaf2d39111415776aee89acab4f028c1c75299a532569c4d5881f131e1334af2898f253256ccaef55e5934a490c45b921902fe26a4af2848924ed579624e89aeabc7011c87a55e1a2ba26a2aefc17f007612249d155d98ece16dc96553d9811e4f62777c4891ddd3bee0bf88b7134a00ec24493a29d8f53bc7d98fa6a2e34fa401b91709de31d949f987529d9322947ff9166a1531b7c4af89529e1324ec3bd9406abbb4b4452e9266ab2f3ecc1d48fa6ab671decad94eef807606628aec2af22b940068008feaa5334a64ad3898f0a7214ec25e84cd098a134c2688489135e18247d786071f4a180c4d385f5134a182c4d5881f1dde4e643d489592b2e054caee86df0f5226bc40f8ea71d5e054c3bd93891e123bac7d382392a9557767848eeb1f4e4134aee808f2ba13bbe4d78603134e17d44d2860b135a3bbc04790a90dbe3b247538eaf02a61dec9458eeb1e0a45b421e9389209a552caa082371de13b264d6813f02fe4ac2777c9ad135e180c4d385f5134a182c4d5881f02864a2c9598eeb1e0a45b421e90011dde110c8268eaf25b257744af914b1d923b1c8d74eef9e0a3bac3048faf0c0e3e9430189a70bea269430592b12aa219bc0a9877b08521b9c826927722c63ecc4d289ab103e57744af892b1252452c77792d4ab2f26ac3d4881f25b253ecacb4f09a50e4c0cacbd5431352574e3e892d49de33bc44de50a9935a26bc4d389a502864a2c1008eeb1e0a45b4221843d046a41344de8ef1006e545a7b4c15d25b13b2643883a506ee0dbc4de8ec92b113bbe387871721e23d3439682271f5226f43d98eef071157764d2915b1d8f4e44adcc0372a2d4a662fa89a52b4e263c29c853b097a133426284d309a2118c23084592532023cadc86091f5e181c7d286030bea269430589ab103e45949cc87a912b2575c8ad92c52722224c96a9543075a0e944d389a5135e568c24a8fa7209a26f401b929b05d23b1caee55b9935a26bc0a195daa5334a644d5881f0c123ebc3038fa50f9a22cc8a687a50c06269c8ff85f5134a182c4d7849f093a12544d4908f2b72436caa187e90f620e2487880a30dce1dec7b490a92b4626ac7538143202226b477594552ba63e9a854d2b10cde1aa4854870f1252574401d947d242a565aadcd2d51256442c1d683a52ade26f411b8fe4a53317d44d292992b7226ba94cc5f5134a575c30189a70c163e9c82680371fca4a6477893911e120eb477d8495135d3bee11a89bc9e1317d44d286091f5e181c7d289ab103e5154784895f2216509c9498f051df657644de55dd9cea3fbaaedd2b1084e4a2aae9c8851f663ea2ad1c9af02a64ac4ad6cebf202156e672f81532b724ac2784c2351e1151564d587a912b2442a784c9ad0286080c9458f0928a9575e7718ee723f156e609c803b1f4e3b8c77382eaab4f133426995a72b72118caeb95d52b5a568aaebd5b908c6133426995d72b721224ad38463131e14e429d84bd09a6574c23185390a76576c4c7867f0eda1b9c3a955db807256ec97155d3934a00dcae955a3ab464ac2aecc603134e17d44d2860b046a554aaebd06b2b5a04e49584ff99ff2233cad4c7d323a1574eadd95d10dbe566492255b98912569c4c785390a7612f426684d32b72119cae955d58bea182ca4095c2ab8b23b4ae255d3aba6575436f876728915756aea95bb0dbe56a430594812b855756ad195ad2561574eae8813d134a080411e86e72891574609e95cf84720802ae6c5f52b9722f445055c9876e5092ae3c143256557163e693e0ab87269401b83b7253157063dd92d8ab7f1a1c93b55bd8dbe1d9492255bb8386071c7ec55a98ef61d5c3b395a92b3156e60bf9276ab6f090410055b58f0656ce3739406ab63251484586850ea556be3dd9286a9c726b47d2939929c556b68358153135d56ae2fa860b29024a7aad4c0351349569e24495a6ab3f1d9c30594812b3d48764d48fe124c6459c4ed923f2b2b180c4d355a7931e12f426684d32b4e263caca921d23ca05fcace521d9f5e487404694491349569e04689a52b2641aaad2c77b270d568e09c906aab3b08f4ace54818bea180ca4089a4a1731ec485c55a18ef64e22acfc9a50ed600d494d559d827a552a90ec6f1128a02344d285f5243956564c784bd099a134caca959d08ce0d141a5898f097a1334269959f00720b9474095a10ee647940cd55a18dce5122acfd59320d5567604689a4ab3705340ce55998eca1dac0cd55979d4e1dec9c4819cab2b0d141a582ef1f8e3b9c7d39593011a2692ac9c5f50dce56460bf81392562) (q (ReplayFast.packedGroup 6 0x4d6c9ae90bb2a064374993952923b5595eb228fff11665902b2ac96524c9594e11e96518eaa29b43a9564f9a220c8c689564d8f524b52b24cd13063e34427e4cd111452344a9bbd3771f91592e33f877b0eb158ee25d84cf2c76592c74e820104725922b25d14b2c9317d44d2564590465912b23cfcb2c8b0ca44d5563b899e12ec265898f2c76208cb20563bac76474c74e8207047a5912b1dc4cf0976132c4c78329040208e411e89a5135622dc92188a11352458c9228a6d2c761d52b1ec9b1091258f2b22d6431ffe26a445091632c75590e3aa8a6d0ea5590619489aaac7f5734897c7cf225d58ee4d884892c7658f63469276ac7712744d756399366493c51792deac6f26a446b8593256951464d488cf28a158d63ba87630ead58ce4d388d7249158c60d089d7033d58be3a88a530eb158b6085864d134958ae38a8a610e255506aa089a4ac530ca44d588232485589e7738fa6ac4b080474e8206aa2330d49118c3d18a5559e4d28b4f2acd5136aaa944ca3934724a8855cb8bf2572ab11c035036e068ab10c8a914aa227aa69c95f29a5587ea6989aaa8e74134a395155842e4552b0ec9a5007608e4950561b89fa13a276fd2d91dbe4a12b0cc829105a3e92b0bc82d0b9a492a90fcc491896487c39989beac2b0cbc13582ad2989584e01882e6ac23262c7d290b50c0e1d42b07c107021248bc82656098c065822a57c47d295d483e62c920f186a30f2b06c9a9055e3fcab05c3290a464562b04c82b11a648fa88ec9a91fc2287488e53b9851a0c9c9dc5519903e5462b03c3fd278d5816a51947f1f51580e22889bca46f1a0491b5601903e57fe45b88a0abfb04f40d155fb84824232ad4d5a9113d57e61758a1705d157de1d69082abeb11fc8ae517188fe45c2af9ce7b1cfe4a82af8c1c3038e26f2840c0a125454a6605e80bf1f4557be26684bd2bde4a6484055ed876a26f2840c9ad08fe42040a189aca1034a2c22289aea53304f494c5001a4364002765ce811f4d40069168fa6ab5f4e4445255eb9abe373c6b68dbf2012576eaaa8daea533134425e92992bb657ac7d7898f098a56bcac586030c12181c80089a727323e94af486e71d9556beaed86e7131e491411e95b10ef6501a765c9a912a626bc4ba8f0785264b9aae0c0a31e1156ce3b2876b2b6305fc777558f8ed224449325309a1e23c229cdc8b32736568aac9c08d22c954261388fa6abd72564af555dbabde4a644c784bd099a131426984d10dce576a7feca17255556762d98fa8abb7576c4d681432bb626940bf959d134a17d4922559da56226b43b387730eda081c75b84812516567422b8fa6abb726942fa95db1f5e3ff4a849391116e4aa44d595932612563aa84c9a50ef617d40bf8faf270e422c7ff950913514c263b693092b62254a7fec5f502fe24b47fe8959135617d49c892a92b2656ccac74ffd9ffe54244d455df935e127c96c4f3b935e127c942554988a626baaedc13d2bb557be94c898f097a133426284d309a257bcaa4813d2bb726944a18937128224ac7d795db135a17d47f5942704ee26aca6988b71fae22848ad82011ef616b411e8fa51e761d4aaedc5f502fe4ac47d788ed135e576cad995df02a61dec86d8fa521c6229430e88b71ffa563c4d555918c12181c7d255db9f5e4ac4aa8866f2bbe1dec7d2870f21e217341c74ea9935609d4acd538b811a4f649c55251a4a227b492955a3a72222cc9554ef18c123bc2aa4c13d2a9257bc4a1898f2b4955260bf95ef1286263c25e84cd09a64ac4aa489430c0e568aaa4d399135e26b47f581532b4611fcaa485f50c16520475484632bb53aa601b92770582545aad1c77b2b661d5c11e8eeeabdf4a647d784bd098a1344af7958b0c06182430389a71f4a4004af489a92b46134426292991f5e57bcac58603134e182430384cd097a400475495ef0c123ebc3038fa509a2131426684bd25324004ac584d30bea269430189a72bd226a4ac895c125aa458c4d784d109a6133425e9299134e263c29c853b13521b9c4ba89532bd642a44ac914b135a09cc23f928b1d8a3c1c8b6843d207241348c88047006e49f41e38ecaab474b9c14989ae9d973b2c4de55c1ab821ecc3dd866f1d4e3abc4d795a312ea554424e877b2b5e42043738ee50b8e1c5c7d38fb31f521c74396914aab23134426284bd131e4a647d795ef2b16180c4d386090c0e3e9426690010bea2694acd8ea92b223fac4ac86e72bc325d44a95591abd226a49738293135d3aa67d78fa52bd226a47548ea72b824b548b19591093a26baac8c48924ed57068e890b72b814746aa192e6abd31f4496a87b70f724b9a800c6091f5e181c7d285f5134a509cacd87a9135a050c80055efabde57a494c898f097a133426891d12bde26947d795e92116263c25e84cd09a656cc373817f2b2254244d492432b1e26aa8e8c17f134a3ebc84591d12a1226a28e8cfff24864e449544ffda49643c42e6838f1e1226a49218ffd25514c2649d9244aa13542424482af24ed3c261c78a1d0719563e0bf848904e23e9cace9244abdf57bcac78f09284e4c22784cf09131e56ca984c13f02824b42784c17f04723bba77dc7d12abd563eac795ef2bd24a644c784bd099a131426984d1027a56ccacd8faf21163bec0bf88a11ffe4ac48b189a91e1244b485a8fa512a6) (ReplayFast.packedGroup 6 0x5dee3369312aef30cb441189aaaeef436ca76976b2c4d5dd63449304aee726c41fd9276a2631f3c89855e190565782bb8c9b107d25dbe2409276aedb058421d576b87263a641c4544d8a3e14ac92f50e791ae439a9a1ccef1a16472499e8d2d268634f49a38d4d2cfa357c9aa9699289a4c7a8e4cd0b239141b64d9881f20d95da64d9898b10564972bb3c5e90ece1d72bb2c1d5066a02849835763935a0524221928aaa0734e46a7934d2cfa4d549ae90bb2a06437499391db1b9e36fcaed96991abe4e34bb0d2211a89522662b920f24465222bafd49522a23ecc8b6575d93661b9c4c3897324ad5d6e2868200aa935524a858fa6a62f4c5c4d857598b1a5c32babc77b2cba3e943368718aeab2fec3688bfcaea7164c3bf8f64aea334444098d12ae9f4464629574d9b4a36aaba5c9b109124fea763d50b1d8d50eea1d8785134d5d2627a8fc2ae8f20ec41c9156ae8b22cc3e4914cae871b4c3bd95a114b650a2ba0c9b128ae2814887573f8d621abc89c91ff24c15cf63b0876f137d5cee9c888b328493fe64c58f1b1e3218247fc559dab3a26aab9cc6b50d724172b9bcfb91f5150764c586df28393b1eaa48ec6ae6b5994b395733810e036ab98c9af29f21274b97ceb9250d5cb64d68feb08fe5cae75f9292ae53172c924559dab3a4162b93c6e72dfd596e043965aadaf26ac43596d6a9f353e44d7570b9e363c7c33e86630cda5c2ab92c103010e4a82aefc9af02c2577ab04c98b2c115c8e46790feae43086c10a89bcab5b26bc0ac95acae3f1decb8ec23d0eb15c6e4d4926313b63f82b8cc75f0eee1d62a52cdab29495c5e4d484a900a24982b8ac9a5020659caaf6c3bf2bd95c4e4d996d924b94cb663a823d18e54d4e9a9932d2e222fc2996d32d18115c465fd8bfd14162fa2b87cd271a4a0cb441189aaae1b17c4a00570ba7325192b84c9a9050e0e4c7739086ae0f19243258fa8ae0b07341ff9550ae07023411c82012e0328340ff56ff8ef61a343a856fd91664e44ad18ee325ad5bee14292c2adf311fc13682e6a0e326bc2909070adef1f3ca1c5433936640fca19545787f6515ab7ac18129b95bce4d283b7007648227e6d2991f9949a64d692d114ea49a2b78c5fb0bfe3e92b77c1b9036a26f2b76c5ad249559d67d391550116599eb3296672cea4b82809c9af202612a41498a3525115bae5eb902f180a301ca4b8be926415ba64d588b9257d57fe7e795feadcf1e947e792d4adcb05140e0819eadc717a43ae56e1aaae5b7e6ad8d5d244235149b951398b2a44e44d356dd807e3f4ab6dc08d04015b66196881f13555b5e3d594d0ad9b207cb6656d59056234c44f56d3989208ac62556d193564a9c4f292a8ad9f436cb0656cd92b25552999c9b309f258e299bd337266631246258c41142630d2b65c9ad12b6455a80cc8b3103e22aaa0ccf9f2831408e4c78754aaab26cc92a8a6f24b139e64d6928f033e066473c916ca69f4d3caaa4fd19fa255529a8cfd126a140ce81990229fbb3f746045353a65a302aaaad55526a55166aaa8db0a0434084a2c901919f15b268108cf4ad8f408467950099ade4022b62d0fd1356454436386c324155b0e2558921135152eea5d89aead2b3964b4a54739cca51ca815cf2120554ee69208fa324764ee2854c81f21515a9646196a4ad1f2064b4753a9935614349d454a18efe52829f8c68127e1461e7939186aa2708e4a8954dd817e5372aa3c9b11242551c936541f8a56507a9cac83127295b0636e85af27394fbe0bc93eea6ff4dfc4d8539f856a4e7a8fdc9af0a4247ea7e6ce511f99531615c94c4ad0b012cb425615880658529e4c2b307fa4f22ac1c82d2b055afe40491a510265412ae2c8352b8948de2c09236ac07371c6e491b12c055af61f9832704de4702a9fd53f13555aee36b85ab0b82492ab5cc6db0cc21a0c9395005a7b24012801d427200540be995902ead6f0c9c1ca56b5916e17ac452537ba6f62692b59c9a7013248e2b45c6d72d155ac64af9256ad5f25d492b56ad9dfa26f2b55c3fd07fe3e8ab54c6df24a95a9e4d9916b249d42a64c590a8ad4b16dc3d6896910995a8e0a581fead4317d4a0dc77b0dce506ab4fc3fb135d5a764d890512d3711fc93c54c587fa5312b4ccd6d20115a5e2c986a6ad2b4ecca6250d18b5a4342b49c04d22255a467a08f3d0d615a3e4af86d92bc15a361fb83f91f455a2e2d79616a07722dc81d5587ab0e17dc4d2563b934e48e44ec9112acfb4d3c9a8567bac8a132c4c7967b2cfa2284b1d89b11352458c0c0848924ee12744d75689852626bab1dd63b027a411ab43cce719dd5a1605f817b29b15a0e017929ead030e2c14989aeac935924b2789bcacff407caac911b292e2fa2b3ec4cf097658ec4fb96652722474cb0e88b7065226aab3dc4cf097658ec4fb96652c8a263c7ff939123a6587445b8329135559e645b88a4acef269c91c89db21f559d67498e97040959ce4d280871fc959c63e887d32cb943b66ad9557aaae35ac876566f8eaa29b43a9566d8eda5942b35d65d0ea159a64828dc8accf3a7c7528204accb3a6c7508204acc726948318a4522f952b635b94acacc3127c4d7565fa72222dc4d58277255d597637286e31f49596e7328e631cba4554a3956599cca398c5bd8b7928ce04444d2952f134d54a66d28dab1b82))) (q (ReplayFast.packedGroup 6 0x29a43aa589ba3ba48949b85211a42226b2c4cc517312f13bc96f5895a6de4dc27bfcf831efe442ac49d80f135962464d291f91fca3ba4826588fa4a2269ac46c1432561622e04d810f07464b82c44c7b1295150ae688942b1a25621e37592738cda49ca947d28f13596216bea97b8a3571eb48d556ed8dca5bb2c41c33b06aa613ac3fcbe930fd418e46b88a69e7f3cfc831549f99fa26a46739225293d5bb62e696ecb1030b54971587faaba5672c3ed0570b6645827e9c5911fa54e4e3d49392b0a716dcc29587bacfa4d52c3cd4951f4e61de6aa83a91aad61d60e98f40ab3b446ca7e97daaa1f33f44d48cf11a0a543aacbcd551aae5254acb9150a99716b4a65581b82a2606ab6bd6d72b3961ce3d4915ab0e31b043648fa8ae0b04f4b82586f847a1db4c24586d9892601c625586ba30a461c2c48a4f248d3d0609e92b09e7b3cf47a086aab0d33ed47d4580f8296603aa3ecf8528fa3ea2c33d1c505d561460169850b0cb47749b854a59ab65292b0fc7a92c3d618e4048fa8b0c3205446788a6acff1c7c38e945f100e3ea2b6ec5912db95ab682391c0a64f4c9c86e4ef385ce0bac77996aca8db22dc40a946cae9b128ca8f546d8bd6234c45356b5902a234cb5a53438f6e42fac07d19712b24acabf3c23d0ea56016c0297e6ae1f5c3cc079342aa07603ca815315b01e516498a946d2e995f6ec0297db2cfd54a6c079528a6235c3cc079310a01b5f6cc02900ca63f603c98f5371ae1e4dc28ecd7db300a47629a2d70f268943beb8790eea3af5f6c8eb51ddafb660148ee531bafb6601498d531dafb6601498e555dafb65572aadd7db300a556aaacd7db300a556280fd7db203d4076bed901ca237601488d5319b00a5f6c98c5331b00a4cc2997d805265e307c61950bbb01e42ea86ed80f21b9617eb878d2ab0bb601460e585bb00a306ac2cd70f1a59615e24e89a8afdb465c27c9254b0ab6154bf682eeb0ab230c2c292cab0a7230ca185069829613e421151ada35a41a4850585180824a5ac27c9b325b6284492757eda9865fb2a22c71d2889613609f92b0a423052c27c92b2ad67091c08696b2a3ab6014b8797db23aa4dc4c089210aa1b603c994950cb097446461a5849828a58c4c23cec1040d53beaa48fb529dd6116c078da526ea3584b4c95db2dc254a2c21c9b321aa074c8235841a84e47e2c1fcc5518424c8a7b7cf6f216160f67378304b07741ac4d5583992b202344d555df8a52577ac1bc22713794dae9b5932cb06b235cba25833807660bab54c9b312b65aa2c18d0db11a60e2ac17c13f305b12440cc575b82865d6ab89d25715165c4ac15c291071955c64d388d72ae160a67758ec51f4d609e7518e7f2c4d60962e497f6b027605cc0958239d820822c10cf4b2f01607e3d697ccb03b054cc0dc1392561606624882e4b02f26cc40f96b0b02b052cbad58139366207c8cd9257232e2a2c100814b1359604667d8fc919f9603e4d78e150a56385ac06cc43241d602e3c18756b01343c404d9246b00f08bc1158fa6b00b30443748c12b00726c424493cca51f4a4c4fe928ea453455491457a59ab65e92c00d1390b224472bffd215032d5ff601c830d2bf15fee01c915caff3576c6df57f78fa21f4c7d257f593660fc44d98523219d5fce0858650ac270edcb0957eb876e5faa9fcc18127f15fc645b884cafdf4dbc9b6d36d23c157d67d380372be952968f1955729495fb601f92caafd700dc1785377a6e64ddabf4d06b06520daabf3d7db2afa5964b3f57e589f2081abf1c9a501120edcaa057e187e213e4a3c5533876e54cabefd7db134e2d94a73901eafbb26a41e580512fb95f2e2fa97caafbb26a425282af24c14c360a1930caacf5f6c4d38b632a5e407a813d7db204e559abedcb372b0e2ce2ba7cc2b187a5d3abecc8b31f9e4b92bebd6c71a1151e64d6848128f14336291832909fa41fc51d90ccafab1b6c36e8fa4afa70fc499957d1a0720894a8f57cf935646ac54092c4a04f409c80e952f16c95f364d588b322155f2e3b68754a7e31f3c9f857c9891249d2be3c14d0296455abe2c113063a3ef2be1ce751cde0baaa99c9ab04ee54cab31c9ad04e647ac4fe9292a2fb45f48319663007e08f40cc57ab81365eaaa82c3a910fe5412be0c0351ce6065abdfc59128015ef64d281052ef9471e29491c6a80317cca00557b852614a4abd57bb873a026c97757b98ece4912bdbc6df24895ed668891a51a255ece9968c5318cd5ec668897afad7e344abd6d58727223ffabd5c3af25dd4af695e8fa8af530c9c7d157a786525e52bd2d5571b555e8e1c48a2b07155e867508fa6a4b3496492e579f934a545c94f93912a395e7675d956d00663e8abcdc0392b764b8abcccfe92aad5e5e3618fbaaf2b41aca74838f2f27026c7d354d3a9a626aabc8c13f256540ce96b8e9f25514c060af9300a65b4cb481951e1a65a478281ad32d20694ce699693389fdb4cb47f651d5a65a47528eed32d23b948469969210a52326b4286814b252228d4959546b934a3aeca35578f9356257c8ad525994d64962bc6c9ab1f4e41ac13892a6aa0b54147d3578b88fe26c2a59c49d29655e2614192c2af0f0edc4d55785871e0e3486d954325755e0e4d7829326063ae496c57819352235c7a14fc389e63f0abbfd04720fd5df64d280352701) (q (ReplayFast.packedGroup 6 0x357acc5cbfb038a2ff2aadcc21263a4db4c25955aa58f22ccbe68a4b258d662604c988e9e6f3cdcb2e5987848e66160de9270b3075c8418e98faafa35f44111951eaddb17b4b7658379892312c8e79836b30326b41f598b2a68b2f5c9b6955b28fe6426c848bfaa043371c7638dc8a57b052c27c96253249642e69c990a9f23047c95058c1a8b254a46df90c31b9e4d6cc6052a58cce4a927c7c8771f1e21e47c892bc9f9b395c72c8fccadcf1f3479196e6b1e33c64c78570b9e461bacb855339a67240827f6cfed20414cee99c933aa04b3fb499d50bba1764092816d0bb20596166c2c9344b2ff616469f585db0b234f27eecfdd30b94d4e9a9985ca06b31b481a585b980e616acbec52b135d5cfe7fa973eaeef234cbbb5969b2d226cabc2cf092f0964360e6990cb17762ec4d950f9a1f226cac56d8ad13554e4e40b9392b13362644d955dfabbe26bab89d7131365433686689b2af7f1f3cbdf57598d165d62a2bd45713615076301941cad9f235cb6756cdad9a26caa39ce6328e54f469e889aaa0573c7481558ed904263b29b3c0bf26cd614ec2989aaa8031f3ca00580bab0e602abf0d7e113595d9605e9764a12342444d758299d4a60a2ba7d74f307d65ee01a8105036e011493e5979b0ea3e8aaf1c9a7020a578acbbc1d501020802a1cc587287165d604092feb28b2dec5bc994528cd65ce11c9484b2e30204adb55e78b9e579acb7c4f9249d65b614092c2b2d708f43a952a3812a4a8a8f0c17b02f23e8aaadd55b23c1642e6af8d4932156156c2a89a4a65b022c97058c3acfa357cc61588185a66202c35c77b0da61d42c2ad85505d55aceb5989a6b1f763ec8aa4f29934e3ca4c3551d9a3b24cb2aecd5d9134965a627b903f309d59d68bd84fd2ce9659eab79380a90b13e4a425965a23640c2cb1c8b9076e4582cb0d7bd20d5657e0cf89d103395baeb75985ab0bf346cc2f595d8bd21df4c93595ba3021d62cacd04d2c75655e3bd962eb25f488c6294f039e163c0c4de4ef79dee64bac8fd91f0725609ec13904d05164b9acaac28b1f4d62e614998b8b2a7419cb1b59519d4a0e2aca7cb7b022a2de2c96d11b325a2ff2ca6c3cb2f5d652eca589acb1e33c7cc78594ba52627e49465949915a232c454594793520e24ac495431f6e419c82256c18b925b02c5fcb79022e62fa98fcd0b263d64b65eb992cb28b3ee4b835251a4a2269ac51d8a3134d648e0a39922a36f31248db8c4ab2872d344d28bd7134e2d8ca9797daa4a3028c1249250b28300cc175593f9d0e4a72901c77d240546b60da91acab0b51646df58059dd23e9ac8ccb4d17ae646488d8fb93009618e67389a919fa4894c4a57519a22344cba898629e7f3cfc9654fc9b0be3f24ac2593d9a0a6412c9dc9ad0296123c28492b2b27360fc88c8c52b26f134c25e8200b26b561c3a859339aaa355cc98c3a5325f0eb44de582d807660b2c96d11b2fb64bcc5fd592b83823e9a98acd5f1a725a646a48fd121da4c52c94cc6b20694f4ec7593d330f155266e395491b91649e36987670ead54161d79504b1df0e9cc77592587d645b483457e582965f92c91c1c1032d64863bd965d2c5d553628f8fa3208e5532c8fd76b2c4f3a04b13591d980a616ac8dd48b2c0964665a689a517ae446cbed946f239555d61839574b22f41f4b4a591589de13a2c89cda51a8a35349a6967d135a34e49c68d492d323694a8195db1b8e3724a4c952908aa565c8765911935a0fac90857af866a5ebac87c09b075e0e2ac86c13d2aa1642eb4c8d5b2bb6555ca9450f989fa43e2c84d21517f9641e2489068b1db16bcc765695a08e5a547d159059a32617ac81c0872071640645995911ffd63feaf282e6b1fb57cc7d358fb862e5c82c7cc1d303aa3e8ac7bce971d4a3c22c7ad0db229963ce45992e4b1e317bcaff58ef874226f2c76c6d72a0163ae6aa8d5730f20eb41d295f0af5f02841c454cb8dca532ab87cd09267a43bc6738d4519de5c3c6828d551aae4c444428d111a124cf48778ce71a8a33bcb878d05292a5ebc98855eb9a8a54e4acb8d1d268e6164b3e8d3d26aa3534af558e9840627dc10258e7a23630aab4bc77f2d2d639688d9322b1c760fc629911b2a6e55f286ecd551aae5254a825231a4624372bf7d7ef26e163869b797b126e1637e6788d04aa0b2214a8258dda6464db2c6dcd4931b33464c2f8d38aa1f543cc2f58d793520a1c1839086b1ab61b47dc9604b1a72fec5fe957d1f6a61c298fcd05262160fe615983eabd757ac98f58d180660662c67d32d1856319cc1fcc352a2230f4c1f58cd92b2254ac65cc672659632688d8c2b18794a8e03f92a2aad70e4cbb5956ab18f0a341c458c580720c3417558c3ad324d54aed8dbf1b9e63068ed950cb17f04644de58bd851a4b0ac5dc51509de4652c5cd76b20715d2611d9748a93f527cc2f58b7935a13e40a584912d1a4acac5ad31b26d962ce4d684912421512e9aa95db28964c7ac58c9b32d1a4ccac57c77b296d5236a8b89a5006a5234aa058ad8f5a2564a3b58ab9b8e53bc6e458a98666581ac53c58b0d5562960f181e9256546b611b819aa73f012c05f939ea8f7046ca3d51a7a34e46b2b56d6ad1f454d9e0189366b147028c92858a1847e0efcba456f78b0e5bdaae3c9ad09f2571ac4fcfa50b965b02c4ec77f240e) (ReplayFast.packedGroup 6 0x60424e89a91f460754cd0d24313164122ccfd02d2035667636f87672891666e369877b0eb56666684933d21de5c3caf594a326d5665e4d398252c6566564d789b122c646942448a3724f2060424e89a922fe4fec3e987d1208e663cb03898b216a3e8c98289a72eca269424e9243135157864c589592bc1663e28f984320913cf679e8fa8b2f308dc9c054378e322944a1b5511aa22632ab83cb7b2e0e2de2cc9c6bd0d7e26fa779d2953195493e51c924ea68b4db4a519537268a2dec5bc91cb022a3ee4c3655f7a03a409c5b28b4f2a531d9ca50589189e66242c8dd01d2641638e68e985cb27364e4c718c5322363ee4c8d5955885a61d298acd091a3a61649a39314b28f13f40468204b15b13bcab758978a26625abcec6d32ecd4c56682985d320a353498a56e1a6ea5b82788c3291fb20e3a8d2c9b108ba116490891a509a2134c25e84c513621b9c29c91ff08c61184788898f12b226bc24e84951352569492189a52e763ffcac386030c0e269c9cc95e112a6581cbce87ad0f9263d4c569881205657a4aa1941f2ed657bcbd7803b1f465364070922b046e3f64c98981eb15b26a43e489a7134a08e4bb2951d2aa655dcae897951f4662b401794d92f3e44e407180e1328d5e764d88461234a25644d784d1131e1b9cad2849d1352490c4d2973b1ffe181c9cc95e12c0e180c4d3958709a6131422e845908c65094bce91f8a4574a7c94d938127b248aac40c6072b224ff4bbd579d934a08e4bb2979d2e2a6204b138e8132aa4b9a82cc8cf2e8963be0509112a34b46944d754f3808e49f294acc21185240c4c9c51a59362117422c92111c06469494a94f2b12326941aa835d09da55bcaa05295936212744d49745119e11844c79243134a5cec3e498f51ffe180c4d39587092a14e422c84631e2208e428f89a500763aec94a83292f7a5e5294ac7ad28624b1c8f4904f20f2041cb078ef705160b5c94a54f39362263c24e89a92486269423198fb1362263c24e89a92486269423095c92e763ffc30189a712d2181cac384950a7211642318f1129e64ff43d4915b27b2147c4d2803b23f2509411c98812e2a3bbc75d979f3122589c0f898eea9e726c44c7849d1352490c4d284612b9234cc62f8bd720524d4c24f8be917e22d3c813932130b630bcb9d8fff0c06269ca738b652fb630ac621920f3252339cb63932f266e4ce467d8d09267a43bc01d86d30c0e561c3bd8dd71ace14e48ff845908c63c4480b823d2b323bbc75d94f32a723474c2e90591a8a147cc758d4d268e357cb4c9529047a269401d8bd720522fc45a790272642616ca7397db18564c645fe86ff03f207c40e29161312257dc7795529a69e64bcc658cef1a0a641469c8d491ab654a2c7dc23903f63bbac77d0832add54a6aab94592a52430c9ab935d217640dc99391db1b9e36e46df5059893e1dec8ff94f312d212744d488cf229a5fdc33690750d5e162c82b9059221616d43d59870a34b2f5c81493531362127c5f48bf1131e12744d49243169e409c990985b185e2694230973b1ffe180c4d394e716ca5f6c6158c43241e4cbc99b8c5f32524ce4303958719f612547018dd71ace14e422e845908c63c446108239206264e4c6596c91a124cf48d287c9241a5d143d698f51a3a233cc2c851f31de3414c82997f31f62694bb282391f6236e4cc9906929ee109ccbc59939c06644c8a98d32b1f74ff4c7d919709de55bc01d979eb1f7263c78889b108c2118c22c85391ace375c62f8e03093a26a492189a52e763ffcac38603134e2d948d287ad2e8a1dec22e98fb20d226c424e89a9131e3c44230846308b214e46b38dd718be380c92189a52e763ffcac38603134e2d948d297450a3e1eb49068bd72052127c5f48bf1169e409c990985b29ce5f6c6158c21206264e4c6582390ef633ec22e98fb332664146828cf1308a556c61a97152afa0744c86828b20fe411cab99990b32726c44c7849d1352490c4d284612e763ffc30189a71e22118c22c85391ace375c62f8e032b0e2d948d29745119e5d9428f8bd720524d4c24f8be917e22d3c813932130b630bca7397db1856310c9079929184240c4c9c98cb2d924cbc99b933919f6342499e920d1a3a61643e498f504721174cc9997f099e074cb038fa3005e614475d97951a66663acc9d745119e147c7018d6721f234ccc2e8db9322563be5eb902917e22d3c813932130b62694a7397db185630848189939319608e467898452ab630d4b8a8bfb17fa55f405181c5051663bc1c55991a9b244e483a598f9b72644ac22c9a529ce2f5c5a797db18424c8c8148bf1204e4c84c2d8c2b206264e4c65823919e25c549a258fb9362263c24e89a924862694230973b1ffe180c4d397652b0e127c29c845d23fe11642318f11084a109cc3a98fb134a08e401794d903363aec89c960f0d565e7c36586c5308963ee7d19047258561164b18965227546965eb902926a6127c5f48bf1169e409c990985b185e2694a7397db1856310c9079929184240c4c9c98cb2d924cbc99b9339093a33ec684933d04721254673942523f2572401d8eef2e2a33bc1da98811a663aec0a591c91a0a60dc740962721de61748d28da51f4e35549a48d131dd259f4c828d391a9e61149b8936f2ab64db45fe9323038a30d4779852131f613bc841598d9a9e))))) (q (q (q (ReplayFast.packedGroup 6 0x4f96823954d25ff076497f522b847a554a735d74511ae269c05190db0f5a08e40e897052eca39acaa68145042e02fc017820b315a5e7ac48d9a3312226c2aecd9a3136212744d48a37241e3b343d691a504720744c48991f271645d4735c1d1323e42f4c0f97050a425d1486d88d7134e028cbb291372a9a41340c080bf222639acaec5891893a41644d456a592d21eb442696a527b26244aa0836b073655ba9fbc2431f8550de335871d286d5ab68b596aca05743c4bd150a9a14242fab1cc2c9058e4822a29c9a920ce514c2c59470a41f483c4d75465a7fa5192c56c4f53159576624492789ed7294438c520f9362668c766849d135208e4ba288d7134e483c7b5808d2de53dae4d891ff334612744d491a511663b34ba288d7134e483c82c97650936125451b82391ed6576445994310df61bfc38187ad12d24e2ca1693e7258e235c4d3851f1196436c3e4877b0472561c30495532c7262049cc90a91e4640ac24493f72a861fa4c87803b324a48aca7193e51ec6042c487891128325e5c7d45639916608e4ac394310a3e58e40f3984303023bbaaeccfff131657627b5c9b1093a668c4d491a511663b34ba288d7134e5d9411c8f6b184226c424e8cfb334626a49068bd720522fa45f891a511663b343e4974511ae2d9480e932130b630d49a98c2f188252249979337134e539c907900d307e40d499c93411a6643bc6eb8b4f20b2147c6a288cb21b6359c51b82390f5a561c304860714b64c7c24e89a914b6561c67d920d17ae40a45f8901d2642616c61a9353185e3104a44932f266e40d499c934121de147c51b823912b2647c701984318be0604a7b98cb308a5b248e48d0530ba64146dc9912a63f4e2cc0f93e328ee554c802931f0b7e43049b092c1262a4e643738db912a612244b692bd09b6317cbd598cb308a6494b6491c91a0a3694c2e99051a9a34e49c6934d1a925a649a895db26aa36fc6e791db220640b480d9231200e372c6de8dab2aae356cb6f8d5530ee4dc443f98d330da477295ed47704724af4c118fb91efe3e24a5492692eae053477c5823910e0ebc1d48fa7028a00ecc11531591ae269cac382390f5a4e2caa98a5b17ae40a45f48bf116ca4074990985b29ce4034c1f920d1c06317c5f48c35308a3414c828bd720522fc480e932130b64d4c6178c41291240d4c6596c923926174997933726724d048778d451b724c54c3c8fb732265d7c8344f6b9ffe262caec5345805e4822b1cc2392c72625c27a956f23d166860bf8f40abb31224aec5823b046065a77cd80704114c565eb902917d22fc480e932130b630d49a98c2f188252249979337206a4ce49a098cb308a5b2498a520f936212744d491a533463b34ba288d7134e5d9411c924313161224aecd5d908ca4e82766cecd241e668c4d295cd131626bccd189a530a60ca44d891a5146e147c86a520fa41e26bac5dcc3518422fa45eb8b4d204e4c84c5d89a4a41f2694cd18ecd2b9a262c4d891a5241e5c1451b81d1093a26a477c99a0a41f668c45989a5136212744d48ecd2b9a262c8d28bd720522fa45f88b4d204e4c84c2d906316ca646494a8c21186a4c8c9078a370a3e3be4c21520f9b7222cc8a690db0bea12744d4972320c6269c28f87ad2b9a262c51b90d50652647c8859477263e4ccc6d2920d19f62f5c814935317d22fc4813932130b630bc6108c291886483c9979337206a4ce49a08d3321de35145b28e031ace375c62f9344ae0b05fcb82531f9b8e3724212990f1d8d4e8682882c927414d165eb902926a62fa45f890272642616c6178c211852310c907903531964d14b648cf1263d3d8e3358f630d523dac9345069890241a277cc2b52bb13b36cd189b10f9226a424e89aea17b13f419490bcafcf5f9c10058bbb2324c8c9a255a78a46569a831c5eb20c5647e8cb89592c713bd686d898b24863bd444693b51d76066c9048e81323e0a2c7d38e931d3e4bba77ac98b24862284ac386090c0e56449cc87a92bd23b9c77a946b046e090c7ec89bd075a5152a91c23d33354e4e4678ff9226a4e649c98fa4b34b075c83058ff83b24182c77c9a7017a63baccacebb1f4d668ecd191a513621224c50803b332a63fccd2845f055e0ad423289a927464b8c8288eff010207548239765134e180c46b955f2a46262cb0e82e525ba62ec7668ef91e2e26f2cd2d9a3332a26c48d2973b229a66944d8849d135d66964d488d7134e5d944d78489146e49e48bf8181208e581c7d159a7ab0e180cb8a89a6b1ff668c01d99951362122445b98ff055e11948a689a92746235ccd39050b1ff17d4cd1803b332a26c424491a531fe262caec89aeb34f5d944d355d9891228dc93c917f0302663ac86c33b068e0e3acd1c9b1334628dc4d759a3934a22dc2fa99951362375c24491a533461194450898b321a576401f99a7007e1224cd29050b21b26942fa88b71142262c15789a9229a235c5b288cf19f6359c23282b5135e2f5c8149353265e308461693371c062d34813902f19ce127ccc7851f17d2395c0e9990d30ea55b487c9321316230d42138d3330b664646d28c411b8e36e494a9323291240d499d9998b34f074ccd359a583aa58e40fd99a4b34f04f4b1c99a583ea0662cccd6c73331668e4d791a5136245fc24492790302411cb0391a51362122493c89a522fe) (q (ReplayFast.packedGroup 6 0x67d4a9559f3860e67cad04c1d11869681e8779346b40b20549215a038dd21d4ace7d155339d67fe25299ff14765452d00c479061647e2cffc4a52f91628629c98a0afa30c1c18697d0a86763e4a1959fd849e3f6acfbc77d33ed67ee0be93ab036167e6b7a8fa2a4cb1dbc93259f78dca501acfac2af131e1294be459718eda65c44d257d1b3a25f42cf9c28724c567c640a896310da607acf7c51d07a63f6ab80c23d2e0167b6c7c996eb3d75974af359e99366262cb6659e793661b7c4c5906caccf4554b338fa6a61b073498656e38eda5b8ab57c9b30dce5abacf1cee533c552966a494a4a4cb230493259e5823a048c7d359e39db24a22adbd0db21915ac64d986df2d61636eaab98db1ab5630e67791c91a16617499e8d4d30b24d34c615701ae0256dacf0c17d2ee1677e10c8202a4cb260c4ab9264b3bb3afc0ff59db843e547acecc8d72fee3f2ab45c6072d155dbe0be976eb3af5fdc7fb589f91a6180c91f504ba096627acccc187333167563b295b6b3a70b7c1719516b3a308b41148fa6b39f0554109589787f6625a9f7c1d327dd5e0e4d7851f2f0567364d380510492628acc4c9a705e6662481c59cb8eea1d627dec1091f7967266eb91da9e77055c79d5669acd2371ace3c087253d6716374875aaccf021cb3359c3935e147ca7d59c1a2724472cdfc1d10a4641fabe4c17d2f9166f60e981d52481403e8078338b3771d94bea8752b1431214c5059b9a05e48f4c8e59b78efa3cc2bbfc5232efd66d6459912f31e966ce4d6814922963b14945588d830a074c0ae988cabc31b9c9cc95e0b163085cc5859b19db23b84b8d59af934a4a647d193071d0655dccd6d04d1fc966ae9cf8fa2b147269c1e598a2b3530c3488e5999830a3e8ac58c149229555b61f8926cb0eb1d4c52b87589e2f1d9c2fa8752a0d3314c81a4ef98e5a5cdcc0354a983f6079c83f4f7fa03a409c5b2995d169d455e9fe986a9eb33d648ab5823ac4a3e9a77acd4919e23bd28a2c9b1228a127c4d758679366262cc0b51ffa3fe26c2befc9a5169e5f7aa0bce5f1cba3984a0b56dd9a3a6162bdfd36d2446556acd0c9b307d6147c83f5821aab64c6cc1056e5a41a339a7b2d01d204e2d948538b4eb043488c9b656c3836658c279bc7ad24213de67bc8f36b3231eb43f15145a28a26bac5ac2391ddd57ae1f8969ca28b4514af598b5332226c437191dd0dd2263c411877b2d86127451b846308b211844d48815103a59c4c1095911f9e3f2cb298fab0b22147cb0390db0d4e1aac7b2866f2dca66847d197652f5e2694aa197bf2dba619c8225991b32212744d851dd8d163f3acc8d5eb316a263c3bd96c3228a207441093fd326a60844d8898f1046118c230962f270e581c4d28fcf2eca3ebc33699911f454dc6a3f9537321159fe402967eb04326a43bd89a70c06164c8d199973041548e3bd823d2a46296c3ac58b5b16a4514af588230a3e435451b89b0b16b207c8a255eba28a207c4d9574f9e4a4542988cf77259d65061589940b2173694c2e8d4d269659f4c855939984230d4c2d9441327164f64d48cfd244a64f2b87d0570d8e47b2c07c8d112ee1e1c7e25145a28a26c496089b313161b9c4ba953124ae4c5c4ac89ad301e12044d8589392b2624a8a2c9b125824514b8789a513664c4485b89a8a6232634921570f93624514b8789ad08b2118c01d94f5847253d2b87c9b12582451423089af093a26a44d9898d2e765b347ff88ef11da5642b19c9b327325b328a2d145135d51a6a3496329deb3414c6c514593624b044d9849d1352126c24a8a371c022f5c8148be917e2375c6b3898b24862d3c813932130b645144d9898b24862694373877b12b25b3492b88ef11da14acc8095911ffe502c9da803b091222e4b9d8eef05ca458c15a82b32abe227c4d392091dea3a2409e8fa2a28b26b46d38481218645146dc970f135a12048a290c31b4e26a49218d672e8a235c4d38b6526224a446995311934a539c4d4920d1b722d3c6eb8bd718be4c42b87d70f252234cab87cc3517ae40a49a98c2f18825224997933719ce4cec62f8ce719f626a4c9496c71a125c3c99e98cb21de5d3caf5946f22354c4667d902917d22fc4813932130b630d49a98c2f1882522499793372ab25d3c81a9339268243bc4d48d4531965b2468493112bd63414a51946f316a33c2c5dc9a716ca62ea80dc48102961434211503793061da43ac592d934e2d8cc9650bba17640da816c523208e13a295ec98b222d4c563b385f533354b06cd189ad07e2120490850c183b2075cb4e5913add24602c22c8b720c54c7e37486df25b960fe74f929eb0871b24354530183ae4c02bcbd19712be613aa1bc77b0da650da77bc1071ded3d8e2e49248b17f62fc5bd4fc38b263d2ab94c77f0d124ff4b789728ae1b1644b8656a5a7f249e2794cf271e51445e3019116a013356c8044e6ba1b6569acd1c9b13346127c4d758219352269c3bf88d7304157661a784e8b347668c4d75891ad923422907c03525c549c612392709d9b0ed4b9059a3a34a26c4cd188b31d9a483c24e89a931225764290849b092a28dcba290db11ae269c0518e6b06526434bd195a705220d3c1cf84e903ae4a64b528243090e3f0a735d9a3136212744d4920f1d9a469445995d92862614c51b8495093625a4c4893d91cd5) (ReplayFast.packedGroup 6 0x6042448a3b24ee5d0c8d25a6b931e1f24d35955f134e66744d29a5309a212f426284d30a7214ec51d9a731e463c84d348f1d1e423c8c3e4955f134e26940c080bf29b26144d3a90590f4a66d44d79a4132ce4e649f095e934ba0d441a380e12a8169d60c087c92abe269c4d2959b135e0e6c1cb997908f6125493b5a69b4d269b4d388fa32b3657bccda9a40b4e7263c3e49a6b2abe269ccce89a50dbe694c26884bd098a134cd3693f934de566cb9d90592a326404c7a95871f5e1a241c78fa3005e5364a9180e1270169a626884bd34160edc96b903334d169c62699a6d073a62a2cbcc9a5017e00bc4de956f32f16976aa187b72f45659e4d6848120ed69bed2984d3333a2694d3693f90dbe14e429d898f073a0e6caf792991f4600bcc28906b34de181c9229a65047a11eccb35a6f934a1b7c9fe9a6eb4d766744d286df34a6134425e84d30a7214ec4c7881f106a20dc4d5959b34d64ff41ce839b134e57bcd36929927f23e8c017985120d669be3bd93890eb208f49c08ebb08f655bad36c0a11f9969a604198a9abde3e8ad29da53135e0accc545a6b91ae553cd3350b79196228ad29da5304d626aaa32c6df1f4a4e6433294649fe31d7c3ba8756a2bf022c7d3808d134a17d4a695177a80e4ffc8bb54d3a48a08f43b696ff3091699e9fe93049f27269411c8035241169862fa9587134a08e4abb95531f4d694e7d884bd09a614e429d8a3b131e207cd2994271d9e3b44135826704da26b44ac9a611f26456c9ec9a670dce4f64a698489103e457c40f9243219226a48b3849d135d457e4d2823922be3fc4344963d2b223ffc85b89a89fe3269498289a7209a3f943bd9934a9a700ec4d285ad0dce655aa90c5f52b0e54844d25a67859663a4bd097d1248626a27c9c489116e22e4459938f134a0b3c11c915f0dce269411c97a1010e3e9c73f929b2b0e12248008f92a2bf611c0a2846322be081a7c9c77b2e4e501c0cd57a1934a08e4abb98e92c3a57ccbd051ed8eee1e048f65747a2b6442c37e97471f264b42d30da53284e09ac13689ad04ce3b447678fb109a2131451d898f34c222e44599a67103e534c4d2803b0dbe12247f886092b0e180cac886072732269c332868934be542c3bd9a6a9fe31b7c4ac8ff10d1a698ad33c6df135a25647d89a6734d258f43bd8750b4c3694c13689ad12b209ac7688ecf284e207c7d884d1098a28ec4c7910b34c2207cd29826d135a256413594272216456c36f8ecf131e69b44ac86df131e207c477895310ae3ec426884c534de3c6c2d786df1f6243c40519a5cb4df0e2486d9881114969b6bba89a6b4c356447ff88a51352436c42989af2e621274d305a6ba09a656ad34c9ad12b2699c244881f29a6269401d84631fe31b7c9229a652b324004d3193fd1fe216bc87897cf075e21641c65a67935a1824ac88607273219949685a658dbe4914ade823d1d75698e3bd8750b4c362e48b35a5fa02219bca325a5d8d121decbab86f5202d696e1198206b4b326a44d79731093a3fcc7d38e752439695e4ac884f10a220f44a9924b2731695624f9514b4a7134451d8e5b1cb241449e389aeb4a308e48aa9667028a452ad27ceb92ad545be4d6814b22dd677e25e84d32bde04f404599deb49b1b9cad295e0b497244cb2a59abaeca66aa80cc7c920316836d0689b2ac67207cb1989b2b493263c4c5984eb48f08f43b396f2a4df288c937540da81a55bc8f351cd877647328e0c407238169164d283b72afd3a4e74f8e93071d4ab636a92729ffb26ac7fe92acb48726ac7528ffd1d3952266148c43291169067318e5d013641ac1c74e9d9d4a3a749565a3f864e0a449735a3da272164c7f95a3b8902052c9d5817d32bd68e613b836aa3b30a4cbb5592f8076066a98cd02726562fc4c8e8c2b263264bc8ec55df935e0a441fe95dea38f0a448e35957a7fa655aa86cdcf23b65432d1bc9b31316207c92a5a358dba492ad19c47b24e968c604095ceb45f09d49d55a2d934e2d94a73955cb45726b41f4916d28f168a64c59900b44f1c9c9cb5a2593620fa424f927aaa1b4ca4a869327131e667ad11c9a924de289c8435a21ac8a207c28f92daa7cf26ac41093e6b43f1d9c286808b2d4708f4b515a1d847a052c0cc5a1b8dce4972d0cd6d90732566aa7bc23929ed473624791ccabd757ac4d850458ffe24748225a17934a023411c96f2b42b3ffc454936b8fa25642c25cb4f134a269c5b294e72ab5611e0a29847034563066dc98c1135d595645a9654a3b3409c9958bf1323a4c8488d929518424c748ec984b26d5684e3749406b4235b4cca25a0fa7f2122423a59f5855e67d2d06c52120fd623e8b68289250d5dbe0a48443251967d6cfa976f07d226bacf4c3cb1fe55b8e4d989592dc55dbecfa84a52edd5e4ec589666ab9f052cae756e3a7324952b19c823103e66faadbc1432295532e459912f25c95caeb9592b2b3ff67fc7d15a0b902a4162cffd8f925324a8a94bc0bf252d4e160439384b3eb67d4cff89b33416532c4d38051116e17d440f8fff2b6e3fcc4d754cbb41667d44d699ff1366207c3be86e7299658cc34296e2b41726b4cff9a0b2f264c5ccf45793934e0f2c252805133ea26944d78293060a0c1c18689b30dce2564cf4881f11da23bc92b959132fa56d4b989793311d682ecff89b30c06))) (q (ReplayFast.packedGroup 6 0x17d44d28609135e5ca49f089a934a6134425e84c509a628ecbc7901725d601f49fc8fa3027a3ebc95899b52b51405ed329a530c06269c2fa89a52bde5d947d15081a58a4f642da90812a825e3c9fc810320e60ad4d35938f252e5afc07280e1283e42fab47d6bf217d56a6214928aaf1f180c4d385f5134a561cd2984d109a64204aa08fa3020657bac54da650c06269c3039587135e5ca49f089a934e6509cd2984d109a662a440f895f34e25e3c88593d9210256a4d2984d134ca561c2698603134e62a440f9a73284e69c4bc793d921024fe44af910b0bea26943038609135e4f844d484bd098a14e429d8a3b005e5a3c1d6901722824e64c98956f092a112494292870cde550cae99464b263269494f9541046e64c424a81bf08920b2c93f5017875e3b8c7d382b530a15a3ed3285f5134a00bcb9484d12b0e180c4d398a9103e69cca139a712f1e26bc9f089a9097a131451d92e71db24e4c11c904eab533e8c7d795ef2fee63d4bd553938c06269c303860922824e64af49880b4e3207cd328603134e17d44d286072b0e18244d7972927c226a4d3994270dbe694c26884c509a628ec4c79a6d29d20d6c1a9834d2a82040c82695ef21363e8c9cc802f0ef657a494e93fd2e3962a6d328603134e17d44d28607135e5ca49f089a934a6134426989ab34da62a4d2984d334ca17d44d28603134e5ca44d59a6d27f226bc26884c529d2561c36f898f005e1dec9c48239272962a6c548fa334e23ebc977958b2fee63d29cac9a51d764e52d32d3e113521b7c4c79a652722263c9c995a9134e667436f898f248a08f44d2803b241256f40fc8eeeb4cb3ffc41a883727fa1dec3a855a9a7c226a446b86df131e667492297750efe4d8c4d2823d21166854ad4940b2abe48fc9c8916300766994acc90012d1e405c0448f912ae15a3e36f93632eea422cb6089aaa7271a34c355017b33a269401d9a7304e21224d2984d334da4fe436f898f248a699411e9a4701125df29cad04d27013c7e76c92e6a0b3207c9214ff981125502b94d3e11352233c41586df131e5ca49f089a91056233c4c78ff9342a667482c86df0ef64e24d3984bd14763c7c9f089a91056233c4c78ff9342a4e44cce89a500761b7c3bd958713da4ed4ad492a127b2585a78fc9af2722269401d84890dbe3c7c9c889a5007612244d494272b22224c9ca90732a2d3c7e9da92f72816486ca355729934e4c1477d85932e513fe6244877b333a26949f089a91ff220acd3994270dbe12f451d898f1e3e5dd434489a70ea264d480b823d135e4e4c9c88a1713565e3c8f490732732285cb4789aaa72726bc36f8689326a3c8c4d2848932b6620483950598ef666749f089a91ff2233c4159a73284e1b7c25e84c51476263cc4f9059215a1f2491f88bb115e269c4d59391226a561c9c98f230d12405c11e875f135e4dec4ad9a6b27325194332897112d6427c33790a1121e42fc48096cb2a8646ca9c9d58713521f244d294272b224e544d789ad090209d48a0904d011a55029bdc9a5097a28ec4d6848104ea4504826937b2ef941ce4d6914104e641329f0d3e10dbe28ec4c79073272626acd379a5309a212f42699a6d33f2394caf79a7101123ff2839c9a70c064c14b6a91632c7a12744d74fcd9f9a4bfc878877b20e55df68269a532bde3e9c94c977ca7271b7c51d898f135e12749c99a73147626bc24e93031dca5e0c149895f27c220accce9a6f284e1b7c26884c50a7214ec4c783cb2c1e63bc04d839510e23a7c1ce910b27220abcb1e95412b0e698ac77c3cb0526694c26884c5131e57bc7d399f9008e3eb405098ef34ce5514301914f113d4e4e4d39305055e58f29f0da6f34a613442628a3b131e4f841e589af05266534bb59392a7c31b7c4d39305055e26bc24e963ca72757bccfc5a69935e4764d2c59f9a48267e2d37d99d1349659e25282af2a2969ced3989a932ce69bc4d588b734d22692d37d96734e626a4cce89a534d266744d299672722134425e808d25ad69a6157973ab2cf69cc4d484d1097a13142699967103e20ac41a89ab34d2269c1e59a412bde66744d2959b34da4904d375a69931e659c41a86df106e699ad2cc9a9135e0a4cd2c5967931e69cc4d49967243228ec24489af093a61ac983c68d24ed516e04a945ab2cf17d44d28603134e69cc4d499672dea694c98393f90dbe263cd34848927261dec9c4539394764b0493b5a69b4a6134425e89ab34e2566ad3ac9ad09025e42983c603134e17d44d2958709a2134c0509306b2cf69cc15789a8af235e444d65a6b92b64e644a958a981360284c545a73931e69cc8b19a6b135666744d286df09a212f4262803b32ce3ebcaf79a7534d24e443bd9392b4d369a44d75967b33a26948b189ab103e557c4d3976520a1520ea4189a6a7274e4c4d2881f2abe269c0819387336a3f2c9da90db1d264a82cdac9a50206207cac386072b2255049cc87a91d3e57a2d3ac9ad027e3faad35da7322c666744d284d1097a134c4c783b734d602241ce836ab4d757bc828808325ae207caaf9a6d134d69cecce89a534e669acae45a73947662ccd39898f1356207ccce89a52e763ffc30189a72b0e694c26884d3135e69a47d180a1260d69a64c789ab103e3ffc30189a70c0e13447d795ef2fee564484798f52f565152d39c9ab103e) (q (ReplayFast.packedGroup 6 0x23404088d713563e8c7e58fab0fa242d43bf9406b3a3674440f8fff135212744d759d1935657e41db808d2f4161264c7853b0a72134c26284bd09a26994d388489134e44d4231846130926744a7689a70c06429c7ff87d1106e2514d3354ed935212744d759d18c06269401d99d12436575c1db89ab103e3ffc45289a921b6234ca7659d1934a00ec11c98471f4e599404398e92c3a54acce88225076a4b8c77f89bca9db53b417b9708b093269c89a846108c669c42449a65097a134c9c8984924360ba496889a7226a1224c24974d1352118c3019a6509a212f4269898f20b254249d29846a5a32694bd08239010e611c7d35849ae9a26a44d3913508c6180c26884bd131e00ec4d290592a1254acc24574d934e44d42319a7109a212f4ba6803b134a22dc86f98492a115d369c8846108c61224d3284bd098a134c29c853b24360ba417397d131d2474c7d381452296696c4d2974d116e437c4d592e306963b0c84158498c06699425e84d3131e4e94c2451359476263c89a84891476263c8b186e722c944d6373913509120abc8b251359352235caaf9135106a699abfdc4891cba397cbfd5509a72226ac8358ffd2552474ca845165a60e4c12d38da6534a6134425e84c509a628ec4c79a7122c61f243e787cd135245949688f8b134a08e4046957734d2269411c808d2aee57443e489a922c65bd494c99ff2aa63e9c840959ab4d3269c3019a69135e0a4ccef8837247e4874a838e752eed677e4d390b534cd69a624e89aeab3766c4acd8ee71dba5c6ab04ce8134453e2ed388a7d1f1620dc86490db22ca1f244d4916309a2131451d898f2c1226bcd388a7d1f1620dc86490db22ca1f244d4916309a2131451d898f34d2134c25e9a5334ca69c43e489a922ca3e2c7d689af22c64fe453e88372192436c3e787cd216a677cd388f8b106e29f486485f50f9e1f3485a93d910c6492acefd8e933be3e8c0268ff2b4d353a4d345609934e5824d0c9a68b3bf69942698a3b2bde677c7a0822f0cde1dec4ba87169f1769c44c787cf0f9a42d4cab52d18f9e1f3485a87c91352207c4ac87ad25a248fc86d8f8b029a5b6c4d28f5b103e46d27add12f1eb64f641a897f134ae5a241c94f8b903e1f3c3e687c913524b4491f87ad12b242d48b18f8b1f3e207c91f90db13520234ae89729134e5824d0c9a689f3f46d44d24f8b8f9226a43e687cf225e3ebc7c5881f0f9e1f343e489a925a248fc86d87ad12b242d48b18f9f0f9e1f343e489a925a242d48978faf12b2207c9cc8953247e4f64ca397e73029651eca39269212a269c48787d712225ca47cb85b321b641543b1905d34823b1c4d7849d260541563ab90551f1a3db4a0c4f9fafe2695c1cf8393050e69a27c5c9a52e52651c4d351b58b5a46d4bf890f110a20e7c7845165b4e21f3c3e690b50f9226a453e9a6534a6134425e84c509a628ec4c789ab22ca207c4ac87ad27b251dc88592d1247e3e2c7cf89ab103e263c2689a5334ca69c43e687c913524b4491f90db09a612f48b293d931d225643d68a7d2216458c2628a3b2ba25ca44d3960931ee26bcd2c8293075253b27cfc9a50b5a58fc9cc8953109e3e7cca3936511c6402c7ad8f8902965f9c1004f89a47e213c7cc8f8b21b61f244d4916324d23e2444383a934d15f9e11e94489eb705347ad97e6b28f42d4d3352d18bea180cac889a5134e3ebcb945a71b4ca12f4269898f34e257344d2823925a269944c79a712b9a269411c9a5309a212f426284d314760234abb99472b0e180c4d395532b4669944c795cd134a023411c95870c06269c26984bd2aee6582ad1d5a331ea579404695a30c06269c30395870c12574485689a933f24a8cd3086e72bc2566c76c8ee52ae63f32af2d795135d651e26984bd34ca263cd3895cd134a08e40469577328e134491f88a12bca436c9cd96fd1d4a5df47d389a72be600d4aaf92a1135239c4d118293135d4b464d5916512b222cca8c87ad27b25f34972914d28ee182430398e9326e573c7c589a7273240140a692d10b7e3e247ce93612bc2221c75283a934c169c64c78835106e2514d389a67134d68661cc828729d969c6d389427343220dc4c78945106a655ad0cc81f1356699426884bd09a6269411c808d328e6864abb8e9d2ef969c6415881f135624b44a09a6534a6134425e84c509a669c44d38f1f131e251441b883532ad3c7e4d28239011a5b6cbb295d12aee5f1c9fc8fa32532122c48a802f272a658478f9a18ae535d94cfc5081893a26bad38c945106e20d44c79a66a41f483c7d356db84725b6ad32c48934c962a60b0824904256996d3285f5134a561cc54939134e226ac8409a5309a669942fa89a50c06269cb949a71135669b49fc89af09a21314a7498a9111e4f844d49a73284e1b7c25e85390a7628ec4c78107209a4e4c7ec877b092a06fc224938932be3acc9425081811a5502d38da653152224c446888f2722180c4d385f5134a181cac38609135e4f844d49a73284e1b7cd2984d1097a134c51d898f12be69c401d908134ca17d44d298a9116600ec449888d111e4e4430189a70c0e561c30489af27c226a4d3994270dbe134425e84c51476263cbc78181056a486c9c79297202e040c839904d01ca0384d359393283e2214b475017934a00eca8b578fb1524e44d328603134e) (ReplayFast.packedGroup 6 0x26fa8dad16330053d6e1339788b433122401d83b722ba0abc75d95c904d64fe2cefc9ad0a1a26b4137916eab3726bc9438a012505652e13a994aae130864b84508187d23e9c8b6827520353f566ab94951fa9464e4d3858d0bfe464ad34c6df12b6497aa5cd54b29714ea64d5827727513e2e4d6808922da4a3a9d2c26b25ad5c0e0a69702ae9b19b493986910d5d4b460c9819125395c2604581feab1b26ac28283b32b193bfe13594c4abf31224afc54ed9d4a3a6410957a1a09a0884ab7552b8c06235c7e551338eaa29a43a859d181164aa61ce92aaaa6354c44d952f985224be2b8bd5870bea454a937c9a9095201449379716a49349240858640ac4f436c91f5033a066589c95459bb93161b7c77899baa2bf26cc4c5882b2a635abc5459530a9a726c48fb83fd1f4568de4ac9a36b08f26c40c2840923e1506e4d8847f07e24f3295bc08325fd41664c590589f0f0a3c97c4f839f063e1c95b4fd7931e49b2d2fd163055e418c4d44f55a0725f4479ac08b31d14b2e8cb84fd24bd45f64d7849d07fa4c1a79fce5b1caa411c2918388a10f26a486d916713ba421ac2ac9a72de2479a8a4c9192291693686d88a2b28317a4bdc566fb23a48f4b75595393521f24ca94f73a482443ab97d72f25b15e6e24a849b2add61be3769500b36326a4cd8830723f1623e4d7988f1f4d690e4d782932e615bee13396faa26b26b47d3827320ed562636f93889e67269401b810525354c6698c98cab4e3436c467838e9d07509cbe74f3b935e3e9c8b68f3aa13b233c84e59719aba555aaf7d7f72abd570e4d2826b04e24a647d3904d2b8566ce9c88ffeb4a726b413b972cae6b61447d35a65934a0edc0189208b26f11649425849947661244d68481242264dc13b89aab26f64dcd329849135a12f4269898f2e6a64dcd3298492fc228ec4d6848124223b94a139a53097a134c9ec835b3366207c45b915b125e5122cd9c9a53366021c7d3808127f228ecc2489ad090248441ad93d9103e64dca139a531cba57bccb88a3b309226b4240921106b64f6440f9937284e263c15a8e83005a052c240823929ea068c7408e730cfe69c2741c9a50bea22dc8ad892f248965c67d18081134a22dc8ad892f28915cd6ae789a50bea1b9c9225937b4ca6124bf08a3b135a12049088ee5284e052cd2984bd09a6263c11e99372c4a489caf78fa72e6a26accb89a5334ca61244d68481029608f4c9b97e11476484477284d3097a58949138fa72e6a26ac40f93d9284e263c9fc846708c602047418e85134a17d445b915b114a24bc86d940b22ca3ccacb8d54b0eda65c434789a51f4600d40d18e811ce60ad4d38c81f252e4e3c4d3951d125e4c12799c7831e655cd611e91e5010a4fe4aa55849b4ca134425e84d30a7214ec4c78489309217d4b9a9a7122c658044d5958931d23ff489a9a4307321db4c37979b1f4d44d6c24898f0bea1b9c9225589810a022caf79050b4e369c4c2485f5131e1b9c9225a7189a612f4d329a712b125cd4c24848909a214e429d8a3b0eda61bc89a8489103e668c93b513593563ff4bcd906ab4e35624b9a98490bea69c42449a65097a134c29c853b1476263c9ec91351356207c4ac9059116e4afc7c289a91ee66314b3798490bea44d44d588b7131e207c45290db20b226a4ac49a710912694c26884c51cca0c1caf799411f463eb47419a4d231d59beb378fb7028a61bcc2a97d122963cfc8be566f9f4e021cb37876d334649dab37d66f2596491479a90b49e7f3cfc7aa5855a3f2615289ad589309217d489a9a7109126994d2984d1097a1314269898f010a022caf78fa3006657e41739391068a697c1838edb13524b9c4158ffeab135cd4c249a7134ca694c25e84d3131e56247eb89ab010a285c04595ef1f461224019808b0bea1b9ca0d877b25c64ffcc239000ab135cd4c2485f50912699426884bd09a614e429d898f31d2562416797d1135241647fe9a430dce534c2fa962728364b8aac4d5892e6a28ec8af86e70072134c25e9a6531d261242fa84d1131e41644d59a4304e2534c7d3515f9352122493b849d135d697e37385f534be0c348af5a5f93523ffc41a883732ad3f5e40f8959116e3f5acc1c21733055626b9a984934e2122451d898f2bf226ac82c912913515cd6c2485f5131e5c9acc1c21933060c641908fa6b35f3e9c81c82892e35612689a9a53134a6124d3284bd09a657bc04395d0b09361244d2976520a16126c24976527f161264d2913534a64a64c2489a5007612242699a65097a08e4c23913514763eac9b39297135249dc89a9a6534e2685c4d5881f131e269401d8489335e08e426984bd2e6a3e9c90d93911ffe181c9cc895909a2131451d95892a3a509c3d482eb234a42d4ac88edb1dd2198cd2f5589903e3ffc3038603134a08e494f80e301ca0384af09588b0935d947d159afb4ca269411c913534a6134425e84d31cba3984af799af2532060415a9850a26b69c42449a6534a612f4269898f134e180c89a846308c2612472e8e61007257bcce898491cba69c401c8e5f134e44d423084630c0612244c7913327224004a9592e2a26700e43018489226641644d4849d135d44ce4d597fd2bf226a474091bf1ffe4b8c899908ab3a32694ce889a50072398472f8e5d0c0612249c882e920024574bd092e31352)))) (q (q (ReplayFast.packedGroup 6 0x26bc4d493c9248626aa8e1d24d0dd2262c0e881cd039e4d8cbba908b35264c1433f868d0c06491411e98d122fa359c2448dd70efe41445068c5f006653740cc81e303ce470c5eb823d0912537404e8e551a8a359c8459a8f16c64074b7592950c4a3ffc45289a921b644a492a93df12b226ac1ce9680a52b339c610902926a630b4a4499292d8e2d8c9979337204a5964a4a84891bae38045a7961d2fb6047c94a9571319626a467e8cef244a44a48e4993d26824954c2c99d13215470e4d291c3273244a44d488d7342a1874a8051c3934a0274a4a908b1c0249549ef8959135634d41ce932d0c8e470cab880df01ce53028e1cce718422f5c8149353185a2d3481396eb291264a4b63932f266e40946a289a919fa489468493411a3a43bcc85993d19de5a04c6580e932864a52ce8c9591a694936374898b03a207340e793632eea422cd4993050cfe1a343019245047a6344244877f20a2234c452924d11a6262c98284890d1a180c922877f1f62699cac185cb27b218744d2961d284a49248cf8593225226a2926d183006653740cc91d303ca493445296b50c2e67441bf971310ce470c4d7524d934a5794b0e811f2ae249344d4886722525da28e1da3d0c8145f6982867f0912180c922823d0d1a41440a5982d033e0664aa589a500663e8c8be89a9248626ac9e8850d23863b0c83558d1891241444d6814b305a63440cc89a523de00cc4d58fa320b245f44d45a9393161ba4982867f0912180c922823d26c65dd4845868d039a073c82893911ffe22944d490db11a66a4c4d48489039a073c82881d1225226a4845898b0dd249549ef895913560844b445a93935a634493b849d135d44a698b9128ad135a24bd1511f91a6560c2e5911eb52326b4136916ea9bb00cc7c4900103356346244923b02966342d47c23d00666a3c31294dd1ffe26a2d47c9a525324a5c0738fe4b51b26bc24a843d2b356a2e4c78603280d6a26a6f912f11456a1e7bb8efaa137426cca58e651ff141d624e91ff20ea4ff4d42c7d121396a0e0a18e5b31f213e4b125533aa6626aad40d477221621f47d45a7f935e12741fd9302b4fb0ca48358394ad1b5a347d19047317b09b4c5e50658a3e4192b35c77b2cd564067e79900b4f7399473389a9055e40e4144849d2e3543ae28f90eaa983060415a94c09e9b1c5c7a6870eb4f3269c30188d71e9569de4d683eb288e4a2aab6c9b108fe55b2d2ec9b1248244128a7c1d122954fa64d385cf11a61df4301924cb0d3526cc34957ca46755fc91993e8a13b42744d44fd58cda1deca228f6aafc7269408197e2a24b44947d98fd4b4c70a2c1cc838cb1df05f4c5a5a6f935a09d4220928e9f1b3e344d951b3a7325aa2b65c489055e53fa84fc51f065253a29bdc32924a93e464d988252dc551964d988192dc53e369cc895b1f19574e83390beb297426cca556afa32e13dcb575931ac4a68aaad4c0451fdd3d667ae8f58a99b122482894ccb36b1204d12584d9f4648ecc2652eb9366207cb71568fa2c61f24a0fc4890076486aa5fc9af07d252fa839c9b309ee0facd0654d1a58a53449ec929ca02f0b84904578fa1fa356a996c09d2659493e4d9924f23294e4e14983cb0729652e4d68fa722da652ad39d05128354f868a2927a9e3f1dec8884f5f8eae3d7c3aa4f9d9362127c1fd927a9e6f509c79b501991ae4062af9c9ad0902426a7fcc9a5209a3fe47d3577d9316557cb7ed77521154eee15a93baa7bf148c9ef8fcda11626caa53c239294d69860a381b332bd4df64d7829326f94a8e0eb81d9248153360be94cca15b0a4c7cb583b9cc63974b6c881f30763c22af2c9a525325c52bb7c9ad2ec62864bb7596fb2de26caad1d6e9284e0b9a7c4c0331d755c1e7968f2b29ce5c1c4d3501589f240544d9500b87f626ba9b2cfa50b1a508ad2cd2991e2e26928acd84922b13f767ee8bfb26a640a45eb8a0917f95fce4d397f3134950664d9898b0a7d689e4d58823066d4c66ac380c2ae8f5d1c4d5598985ea66229d0ca25274152c60e894b0aab3556498c59edb3da26cabbfd77f1365663ecc789b2b3a367444d54fa19f42689a822d04513516956d2a89b0ad471d9cb515a1d8eda6872cf9d9f3135167a6cf489a8b3c3127ccf0576faede26b2d00c2af340166fecdf89b2b12f625c4d959b7b36e269ac46c40531195c36345970ca3bb1a248ee57c9af9226c29fbc3bb27ed63fec7f89b2b34f17d4cd359a5b34a26cabcec77d2f39607ec0f89aa9edb10140eb9550a1d326cc87492dc9f1b26cc92f8a8724a943ce87989b2a56f0cc495b4f87855a3e1aa2dc0bd28b5473612191ccb0df20dcc375967b2ce26c27b5cf6b0e2d470619991c0a4cb246c93259f1b3e226aa986c3f526193be63988ef8b2eb073ccba56f585765bd2c9ac98f32695bb640d96ecadcf3c74b734fd59faa3552cdcd9b92dd53b1e0458ffca0bb398472e957ca0ab399c731957c9f2f14a41c5509580764e8ab68c9ab04e20e64b6853d7849256549eb52c7a58e26aaa5cd28b2972067a934d505110d6056145815920995f9e9318e7524c147be4d6814b092247baca3c9b1220a281493651bbb2fa46ea886c9b124aa26bc98b910ca74b4e944d54f9fa84e5472d2bd32b136259bc5f88be9094a5f22d0dda1b136562e64d498b90526498abf8c96312ca) (q (ReplayFast.packedGroup 6 0x4efa806cb65134e2694a73900ca67f26bc14484412b354fbe20293eea67b4cf499f98111a115e9e28f97a6b5732f5cd5c9ac5134e2d8c80e96eb205e633cd6399430efe64e4b7889b0b27330840e881d51852317c61a8c3d319664e4629932129465b4c5f499452fb62d3c2f489b102fa4eb47308fb9356246142c491871e52491c86d90f134ba130c267918eb4bb697498889a8ade36b145b1901d2dd6633cd5c8bd72de26b14d5c9ac90dd2269c3bf898f26c65dd498286a10d3e659cccb56f197d24c84c968b4f2de21a344d3877f0bd2649ab78c9a70ece17a4ccd531191ae269accbc9a70c0626a446b99972abe4c44b785ac9b5726b24c01592793626b24c935a0998ae68246205ac5b58a26ba9d6c23930da00d49d658c79f46411cc635a5d93621294d2e4f3f8796028c1468f3eb58b6b145eb8eb1169a409cb7598cf32323ac45a690270dd26b144d2868d18be632c5eb902f2a520744c9c932117d205f44d8591996ca64649908be902fa26c2758dac51d62539c4d8818102fa1a34919911b16ca1decd5c86e925fa663a88dcbe917ae4074b759321319e446c806905d29164c54d58559da04e4c82919c17d0ef61a345f48bd70dd2263cb7f962f2466180c5a796eb26422d94ace98ceb04b26a42c991a311ae6094bb45a4584d65722bb4c9a90b261e14a028f42b54366f4ba05ac5b58a07540e9905113616b16d629ab935426ae44d8849d357d6a86374901d16ca409c5a789a913622d349cb898f091249e2890c5cf11b619029cbc8d70b261df42f487572eea189430c88a3304b60943205abb936212247ce5ac5b5722f5cb7598cf358a2fa4990911b20ba522cd589abb16ca6464a73900d272e6b244d853978ef617d4c934f818dd2263c3ab59279362122493c898f324d6aeeb7598cf17ae6b145f493212236522c82e9ab1358e6aecd5c8f81272e44827c0c9b1359226c47c0898f091249e27c0c9a90c061dec374938735865dd44d28f811d1e02fc94c9aa11f625864825989f2f5a5da44d54f818eae08f4bba89a90b2641545fd8f810f925fdcc768489348a26aa7c0cf81213a50bcd334f819352235c2c99637259e3e04c69909f1f9626aad64c2b3056a63e29cbc9b105720aecc7c512193621274d5f4fa18ffe1ff47d09121272d6b1e7298e5b31f16b16d5c89b1093e6afc4d882b513620accc7c5ac38bea649ad60c5f52f716aeed5d9ab9136263e48ff82b3357d6ace5eb90292dd66accafb5abf9362122493b55798bea233cabc5abd9362122493b5abba3fe6ae44d89abb056a26c2d5dc48924ed6ae64d783fb13616ade4d58fcf30a56ad67e799a2b5671a8434b8be917fa3d8ad58cc2103a230a462f8c35187a632cc6a8c52b55f07840f38198a75b3124a9b81db2759447e76c8ee307253d8e5f8991cade3269cb788f631f493d167e79744a4cf499c4d658cf83a2317cc675233a03a409c5b285eb169d69164d2803b076e691480052c385664b0ab09c2b52c2553464d5910b11725342b89d97d2db2131cb89521ba536486c919542f905a50bc9ec8f4511a608f488f89a524923f92ac9d3d92b256ab68ff849f0cfe1aaad55c68d2ee142662c988dd123e426295ec7c925796aa60c09770b54f5c147d15aa58efe4442d51c9ab102a442ad50c0ed01e65532c30c8b730c16a7e6208c56b53b5f9cab55a9b9206241c4df58ddb0fe637286bc9b30652435a798c9a70f0a3cc2d4cce971d4a0e3a7f9c9a907fe5aac9208e691fe56a5e5fd8bfd0d8a1b2c4df50d38b92434ac34d75530d16a564d5832909fa3ff2b44d7b132095da61359424aa030edc4d59391103e2292ce8d9d11361642e04e983ab3a3129415797c8a4d740e418257c5878a5f12b3cc81f2cf167061e489bc9e973ed47a590393381586e28f961aa1d743ac4d95997934e1df4ccb56d593165b52abac039036e066a75ecebd1d82067a8bdd17b09125fecaba8fa6a1d326cc29090e8a7db056c9f651c3860e470a9d2c9ab011a13f49d25267a4ce297c93551c991462a1445056819d6a068ac16c14b30595d6e4d5906b1ff947963b291e52eb54f7e08f8089254145de1db803b274d42963e490a49de709a4cb658c3ac4a52e2b4dd69b13613f1e157974aae131e0c12492fd134d3cf60a19550ad970fecb6558c1ad32555c7e898c0ac1f583c224844f2add5d4eba98f3ca7a343c40519295934e1dfc3019468affb122415797fca18f13dc86352a9935602249545475a8ea26bacddc835106e4fcccdd533bb0923e727efc9ab232e256c7ef9562a2fb269411e803b25394ba615789a922c6557ad47d74b2609467e24481b325c563466df93572a19470e13882eca49b4e44d0a5a93839a073c82881d10c06262c37493052eea49149b1867f0d1a422c11e8489352649348e18fa31f62699cc688eef007650940f1814503363b3c769919f20026a3c4d7852925d16346374898b039e07348e18fa31f62699c9268d4503a24d8cbba908b35264c1433f868d0c06491411e98d122fa36946b38bd720524d4c99784891bae41447008c5f19ce26945a6999d204e3084b758c2d29124cdcc94933b2d8e6a3c92a919f12b24a548cb89ab1a6a4f44b848fc721fa4f241cc906b2a9255f46db98c31de62f5c88d93210efe502c8bb8be8a5d34ba4b0e529583c60794ab15a8fa252) (ReplayFast.packedGroup 6 0x653c90991cab5c749f47d35ae19d8a452a754c9ab07323aa2d6fc22b0e2d5b7e9ba96deb09b4fe4c265add935a0fc49609a7520a2683ad6dcee525656b664d38fa7209a010487a5919adea6462765cec31d956b5e4d2803b2a024a72d6ac783280d54a69fe9528a9431a34a505ad3a2c6229a8d5c96923555f264d8849f2f915a7e98b969f2d996b46301898b20314ac609d814f08124ac2ccac27109126652a75d4eb1365463628f918cb59f1d6452d875aa57747fc24e92baaf1f34d44d593752f1d514e4d487c928a54b262da871f10de4b22d66d31723e13f265fd8bfd20ba1b24c55593db27a3f24c82532d84320e74996560bb092582ad53c9af2bbe6a9a73ace751cfe43d2b22d64535975b644d9542f936613e41f581d134195da627e936fa32a61241fd84e8b0bf6414c2f981126dd446e0469576acf359e44d553a993560edc9d45233935659e4c7c59198796631abb3c6892ecd3ac637498f91f62655ac01c9b3106654c2c93c9a70bfa1724a345ac9936613e4cd058b7935a3964c5b5311935a0754c7c98b784da62da8c7c51f0711536e4d8817d1f3943fe46b90feae5344a4d1b4f4188123d02b36c5f52cd954ee11c9174a4c348eca1a5abd8cde670eb4f99c2a72f26bc0ac844320215ae6cdd96b92b1564be81c971aa0ef26b413b847f07d25cac83b90392fd53d1eac387509ecb355443d8d56ac370ca4b0d56b193662064b584f4393620abcba058259366263c0e890e907f626c2a75c3fb21d13cde2408f369dab33f44d492252681560ea4a987723215de61398fa6ad0b072ca9a58d1abb66342d19c49734654afe4d592bf25813f6e1268fdaa29f05148a75679876e4e92864d0c90eda2f5a9cec03501b53dc63448fcea1cb164c3c29120a57f509c8ad51af935646bc95f942731255d663e79758b37345d4826573382065cca864d0c91366262c4d899b921ca43248148f71203a2d8c4d497dd052626ba7b8cbe917e264745fe8f711366409c5a686110c4a1dc49ce8bfd17f61b2c4d98835114a22844668f7b2162686a9ced01d16c6409c5a6861f0c4a18449ce93fd0dce4c129cec8370de24e7431a88a49d5b42d4d3350e58eda66e48138b4d0c4a43244d990e51362458c87388d70c2240745b19029047a00ec7569027169a439c01d862521ca1f4c8b188d70c2240745b1823d13621224b3c859311ae5a12b3cd9090206262c7ff95012cf25de484582e7255226ac7d783572b053ab6244991d17e22fa40be93af03363aec0d6951524ea3ab44c68fff2a0259e4bbc82e720024aa44d583571daa040c9b2d29901b543968729062a1934324cdc90290eda4d945f48bf1323a26c4a759365304a3d0c4d488d70b26409c5a68625203a2d8c8b190632ef23d94c848a25056a5d947a399fe9e8726a42448f43204e2d34c97898f2ce24e5ac97c9b10912409c5a6901d16c65d949fc927907f626ba7a1d8251352235c2c99027169a18948538f65131e26a42c989b1204e2d3480e8b630efe1d2c7a1976523fe4fe493a4f47a7f242527b2d027169a1844b42c785280960964d489b11caa396c203982522c65a12c12c9b11f6226a446b8593204e2d3430886190c4a1224c12898f20fe3d943bf86411e8e59c4d3358259362101cca391ff0c2218649fd877f304953ae5fe8bfb039626c48138b4d0c22186480e8b6307965bd4a7582af136153aea75859311ae64bc72c8e5b0f0a1904878954d135d64be8138b4d136240745b196f5325e5d948b593f9357953ae5fe8bfb039626c4a75849d135d53ae80e8b633316415482e94eb079626c41998407051a4704ca392610a7214ec07a953b072153ae80e8b631362409c5a694eb08125ca2a75d01d16c626c48138b4d2eca4fe4d5f592f9362128c8138b4d203a2d8cb7a998b325e409c5a6901d16c61024b94592fb25e14e4a75846308b255f43b382872e5263e49d180cd2ba213bc25b84bb137a0e84973592fa04e2d3480e8b63136245fcb9454eba03a2d8c04d9027169a5bd430885390a7654d43b3967b2e5263e40438f09096e57429b2c9b1203a2d8c9b294eb13624d942038e5b1caa409c5a6817d047a5a148b191b5357a06b422c992ea9d726a41e58051051a129415c9260ad0b409c5a6862520c6429c49f898f331e26ba9b2d027169a40745b19765136218949d689a926ca05f42449027169a40745b191632d0a53aa9b2d063214e5de449f898f135e147c1fd90d4a9d742547d1558381b609ac94c50c9a19220a4cdc9027169a187c31286112b06234ca758815135620ac414882f136266e48138b4d113a4d92a75c8a327fa409c5a6877f11a6184430c962f0b9e3de432053659366263c31186110e961d1c9b294eb29b613f44d9898b2609536ea6d89b303a241844d754db8cda26bccf583fb29b54326cdc9027169a189430888d3114a263c45391630c321dfc86489b30b9e19042c989a92e8226baac1c8d3105a560c3a388a4b4bb2fa491e8f629e535224c945149a2923fea8c2c48922c96ac640a882f135613f48ca507f931e22928cad195147641fa9d6c9b133a228eccb354a3892a126c4de4f3787e23cdab78d82d135939be7378e7303353b1e8358ec71f4d61fec3f9322a813502461a5939ae265e8aca1c7630ee226facf9c2af33e56b1ebf38fa6b19f55ac9435ac59e7e))) (q (ReplayFast.packedGroup 6 0xf2cb59810d013a091c9298e692b0e26bc1f4849d26fa6c5482389b309023f5cb939276b62b26bc1f4849d090226bcac38fd724ee5c9ca175b13b1ce53f48175b11a1b622a2d87c81f2c8a43aa8b8c6892ef5660ecc19170b61b26cc0e897d2b6171e0c81155a9934e0414ad45711935a0fa4947516193563f3c8b0585b8dce5122813d027323a616cb88959caa0734cc4d58db92a056c268a09134ab431b4cad05b07a6da55f4c725b05b2ca5eccc659b03a2324032892d557224a356ad80c9a716c654bcaae5affa92e6472d7ed49731c953e61fe828f29f16bee4d7849d2b355f764d482932fb9443e4d9851f21f21decd095063ab223ffc9c899012486269424498b50076066c0a29209010e4002d57c9ab12d24b12a50c9b1093e611ac99c76d222154f68979ae4b29b147c149994cae1f21b4cc9970ea25b0ca49905a638a3e698aa71c3290a3e63e4bb44ead9366147c87c4f6785260f2c7b3592d8cfe408c34986aeacdf48d4a564f67935249047b38fa29fcf1a2cc4e53218a420744bb44fdb879e3f6aca9cfcf24856ace9f9966c9eaf411cd644f519ea23d5cbe75405931e3f2abd3d0db119e5e9ab3fd67f28896bc6467882d113d514e4d488cf28a5403661a98e4ad4b5a944d850ff8ef61c3ab52c4892d49614e301912aa51b127ccfd528ba51628649465013a02626ba865c6df3092263c7c656ebb1f25f4ab60c81f136613e4b19593f9d1e64fad7cdaf9131e5b044d996eb13620abcba089aea03b4074c8e985b2e22646ad2bcf7f17e2616cd2e8bd732353ca681798e7247a2f5a998d3311e514096818968d266e6a7c8125729ae5226ca7a5cf4b1351475e7bf91d6b0bb347cc2e597f9a3e65fac2ccd1f30b14cf668e997ead935b2499e5a09ad92342ab63d6c726793fb6b638d0aa06b315481a58cb98aa632a7eecfdd18595fd67ee8c2ea65f3f749975353a6a630b2b46d353185d40c69a9932eafb75f6c8185323afb64c8a817d7db1855409e813902ea657409c995501da03a40ba83bc2af20ed3b1e76389aaa76739649d9569f93165a7abb3c6db2ecd498693089b0b5636ac44d95a73b4e626c2d40da81135549364c7924ca0fb41f4b464fd58db63f527b9cf7313615a864c596a0a35746ac4d552b1830a4ac28c6d18d135d68ced1989b09e8305fc7a0560bac165fd2d54daa9136168ded1b89b2a6774cec4d851e5847a4792c85c82b321545f63b3917cb4d369a44d94fdf92be3f7a79ec1cd1e7962f615698bcab1f259cac757d3afa626ca7c8cf211f2152c61f594b0b07720acc1d5259a4b226ca964c5c7259146564d9852303b20cd48ca5af3a32a26cac5bce55316d426684c89a8a7db07349f65a839ca66a0acf0d9e113615c363e5970cadd75d0cd7c89b114b65bac4d48c5f131e5b044d995f719ce2f5c244902926a66bcc6178fed244664a4d4f9a0934ae26bca6d83fb20c253ac8659645135626b4459985321fe4032b75c9a935f2263cb6095f719ce296cba196eb35e222544d789a92dd640745b285930efe409c5a78bd7205226c424489b329b62fa45f8991d28de1b4ca029ab332a56bc680e902716ca2d3c45e90fea22f1f244598fcf222d6be6d7c8b4f35e26be499096c1136657dc67386d326c6480c3be86890d421a7c9d69997275a26a4d0b89ab1fce54aad78cc5f204e4cac9a989a716ca6bc4a73966f35e63fb4369992934ae5f6cad08bd6a6436be45a7902726564d4cafb8ce717d22fc4b379af318be3fb436999292b42695c5eb900d26424d8cc969a1713563ab43448fe72fb13ab636992029fcf63b48975af98bea1d9c3699244ad831b7cb60898b2b415b06b6096eb204e66745a756c193622f5c814935318be57dc6739af31fda64a4d2b96c11316561cd7c877b0472122401d86df26c6502c3ab9ae7305a3f9c38086ff30de3ab4a7187e122595b06d7c877b333a454c4d5898b103e5b0436f93631356257c301977511661d5c37f953cb5f32f5c4d38b6529ce5f6ccce8b4e9e534cdc7945025b2523fb2794cf291fd957deafb8c5f204957deafb9af917ae40a49a99af32dd640745b29027169e43243c2932f266e30b46109933007617a436989b133365284244868b0d126abc8719063219a26aaafbd5f726a63f749958be9203a409c5b28b4f0eda19fc3bf85e92046448c4d989b102fa6aec4d755f7a65e57dc616933718be40927bfd01d2655695e6178c2b301957deba18c20a0c763b445b8fcf2fee418ad7cc9a918be4094d7c932f35e64cdc6168c212bee695c4c58f7eb4af5bac4d882af0da6695c4c795a0abef26cc36989b1055e5d0cb7595f71efe1a344c7910f135d6be69a98fdd20524cac5f48bd7203a409c5b28b4f22464eb44d9501382c2404ad4fcc3524466a7ad7bc1030112036ad7ac27323f16bce9978c2f266d6bc64d38b6529ce475ad77d04d01b564ce61a932f266a4cdc9118c2118594cfe4d783e9267d63aec7581bd037e64cad76d6ef033544263bd9108b5d747fc24f86a6b5d3528c8485ae78d12481a9d9d3b3278d645628a9914a63b4c74bdf5ae5917a17d48e4563ba1b658ea8e5c68d286943d602690f4b1630744c58595f811a13f4ae8c1d32ba1571e1fc95c6b463396472898f934614e76b6d8239028a3e9c826939cb45f26b409f81792f2268bccaf5213acb2) (q (ReplayFast.packedGroup 6 0x34ccd04533da67a6044cbf51a1a3423d94cc94fe9acd25f0c4df4f0fad926c8c8778f0eaf0b4284bc2581d880a60727a2cfcb0c123d12cc9d9932d896cb64d684f9365a44d2ca5c9ad09225f8cca55b2399f626a4c489b22b18359f467d97d71a6a36e44d48d45364633bc6a68d051abe6304b4c8fe92bb664146df9b272ea24d6cc55950cb65f02741ce8f08b06340e4c188fa6a60726bc1f59302a6f759149bd4f159e2a511ad8dcc3d205e6c6cc73593d99e23414c9e5b2d935a13e4bb15865adca6192ce5c75f3395540ec829502b657312c3968c48b653399c73297b4aea33c9479397509e5f3cb47979750b64f397472f97b4b64b26cc4198f8cb647638cb729a08b64326cc36f9661346d5cdeb9b957cb63f3a4cd4c92e0a46726ac0e9903f2465563e45d958eb46b170c2d59a34b63b0ca48358f08a8975a64701944aa7bf4f7c4d25b1ba0aa6512d8cc03b076e09dc8bb8a2330316c5e9e48fa2b43f047c9f456bbac325aea832d7ed20c956561e595952c4d6bc63039af0ad775aec7d25965b2ca6342d85d85f1a716bfe5f89afea227517c7b54f0ba56e67e2750c6df13653a6ec82997ea1e7561c3a952d793560edc04192d69cd362447345a0999de6822cb7c9ad262265bac2ed8e732c96826d04985ca42326c4b559a54a3eb26c41fd91f49da312044d983f12dd63b449085007ac8a229ac1ec49f2ee54eee4d68277277660f296dc9b30a3e0fec96d5231a462375c803593ba0a211d2d34c9b334d2495c41b9398a4df26a414983cb24dd43360e890cca5af26ac13b84f725ad43ee4d38099020643eac49ced91dc6433aa0cc9a527464ef47d154eda9da596a81dc2c5334647c28ccd0512d4953de7d193f929ed5baeb7589b2ae2326b48b69710b1fb269401d8489283e63f417453b9b2821dfc5a7938917ae409a98cc81f12a55a060a29680a42f1adc90b4e6d88c6447291cd1310dc65f62892d1251b556c5627c97929cd34894c714f0da47a639c91e8c5f2e86555ac68d1192f65540e6dc933d2a06353487e98d09e1f3534c68d3491abe59f4b4c98d0aaaf3084d8256dfadbe555a781c7eb0fda428ac42c81d310952be28d851313793a96b079284a15b436cba259c7934a040cce3534d87d226baa87ccf119fa543c6828d3932fe353c9a693511abe3584930d2211a8a3522c4ec6033139558604695609caf26c472b8e5302fe4982d6cc9a7017e6b628d9d1b313655ace4d7849f297d5a165fd8bfd33165a14abe4f67935212747b35a8da2c6436c44f5545a2c64e444505831836e012493e51d3b53e3084a444fed99de3fb2859c23902961204b11c17d2c4560ee4508fff22c65d044d450cf871628bc1c8515986520fc48ac90cea18f263c44f5a6193561204d3090c6ac8f00ec1df824301b548ae3ac962f2455404e2409012ad2f262cc29501383025492c57c67f315d477e67891dea32b55f4c73578f8902484296ec823103e4b72b6fd6df2f1d5ea619597a8b627144c277936eacc34c5c8f896611361677676299dca7b74f6c4d9576d893e5db2aa5c4812a954bcec738bfd17f6269c5b192f336254f560be848927a95f0e6e389091b91476628f91d8aea35d4491289a8a1275b74c089858b4bb409cd2e8bd69e6b086479a507381464e4ad2bcbe934ad61a6c3498e4b0bb638cc2e9811b02234127f0cd33107e34d2b6ac6032da960f67d1923b34e96bd61839af49ceb0ed4af85397aa3e0baa99fc30704e60baa9c1c2af270626cc4d7829307d26bec99f916d093a4df429493971cea0f2c4d3983d1fc226bc73a83cb134e180c86d938307d241cc8498a7d131e2294b22942e9fc311fc81c8fe100865f0c83e840b232939d64d7829307d26bec99f916d093a5f9c73a89af052612741f49afb267e45b4bf3852920266aac9c189b329f619bcac39697135e0a4c24e83e935f64cfc8b68047061a0c12b4bc9a70efe5a5c84987eb0fca263ca029647326939d6c1e89a71cea56060238304b07b26bc24e852920266aac1f494fb0cde5a5c3f587e520e726bc24e9aab270626cc1f486032126263ca0293052c8f591c4d586e920e54e0e4d7829307d26bec99f916d093a4e0c4d383cb008e0abc1868304a33b12048ce4e7b9cf660f29c1c2af135e1dfc24e9aab0dce4bf299fc9af0a52127499f82931cba02749c1877f0c065604c1d898b055e6aac97e90b3313a1ba411e92291d3e474cc1888a4ab034e0c301809d135e14a41f4849d26fa26ccac0916305764a8c82390cf261e5514a0289aaab0326ccd559093131e6274b3d942ea12714a48495383855e269c1e59383049a560424089af093a0fa493b89a7270614a47ed853b1366263cb9355818bea561cac089a4a70726bc24e829307d24e0cd4696b3215a3a7c75183a31d4a54d4a578fd724da49dc7818f0f1e1a14e44d99aab1cd217d4d8a4e69a59a561cb9350adad66269c1e5809d135e14a424e829307d24e0c9be94fb351a42b41ca84811fae49b493b9aab1cd226942fa9239134a17d4b228e911cda3e8c98c904727723b4c8cc89b31356150c45b903b2832214c43098933276442c47890f2a47348e474d8ea1021e26f47859b14a47317d4b2289a70796027491c9113041a6c2c02692e1343e411c9ec89ab1366474c81d8853235d6c56b5196429cd3596c4d356b3934e) (ReplayFast.packedGroup 6 0x4d54b4c935d2ff24a3685d8dcf26ad4a969ae8dcf333e4d5e8ed9326a6f34de46e65459a8b24d5a8d3d4591b81576eaed9356a59f576c6e054ef9a9e35829a5cd4d26954cd66a68d60a06340c499a5337a0624cda997d32f266d4d76700935ca653380499453279c024c9a838ce0326b947ee70193289e2f380c993524ba7b2492ac8ec98b1365633ec6789aeb2df65bc4d94ed19da226b2a19d43313655c3e434970ea4b7496c4d659cb8da6672a809d013136160f6c1e89b0af1f5e3c4d65561aac226aa9d9c33327655d9e3bf9766b56320acd5853f78a724fda866d0cd13653f6e2938fdaab8f571c4d6528ba51626b2a7cd4f9135d5496a9289b0a563074c95857dba05e5f6ad66c68d35993d060e98f409e7b0fbc79e4f919e3a3e42734ce69364540be813902ea2e702048b951d7a3ae64727c6d0ef26915a26b448d38b5775c34bef525b8f56242c92d56b1936625d4b584fc5923e3f12928d2511361444e3699112a4a34944a8693ad22bd49464d7849f24a254344d488cf34161f244d59abb0c06561c52d86090c0e269c7c683fb1e2e058429091fb20e2092495b8edf2a8642fc40194ef32f64b3c4d487c92a1a233c4d783fb093e41c4aa190bf02c2148476f89a7049247ec0be958f0d4a1a6448f91a7254a419c7da928d1f4e012c75f8f6d2bbe3e8a967d2cf227243ea78bd50d24a226a4d5d86070f923c5c369877b359e1be47b586a50cda5644351909cb5774944a8689a935761f24d788f1730d56aee4c589b3135e05f44c79abaa1f743ec946557590b6217487f5b218c061df4a0355c38c1265aa96bd03f25ad3e364d986df1f1949464d8950d22be4eb44d7817d09123e744d4950d07f64944d7895c31e2f4ff434f86a12139570e4d793ef135e127c1fd9515056605f42448f9d2b861b4c78b853913524944a8688cf00766c849cf8fa325325d0c3bd9523235a6b3c75d957503365f8c0dc81a7102a45349c8918128d60424a578edeab8726bc0be9abaafc700ec4d583b72fc640fc0418ff92b860b9477392a6b64354348af93ad1352269ca8688d30b265902928d16334a95aa6d0b89a6ac83269c30199b6af1b0edcbc6561384ee584ad9adb352c815d56022928caa1b5d0ca86898b2ea95f76aac8ceeaeab26c44d7849f2a1a1b7c244975526c65dd484593dd25d245928abd50125415d56baa950d22ae256c4d8817d2fba26bc29489a72d5259849289b212aaa26acb6c94e92f7149464d796a9136205f48fa56a9aa1a269ccce96a9103e685c4d556a993625434c249755007612248ab817d135e5f7436f96a925ea4f744779a552b226a34bdb9251035656628abc9ad27625d52bdcc03b02fa63ec9ea97b8af934ff490357b9a33e3b1abeed50d2fba1d94b4b97b913565f743b289af2a1a1b7cbaa89b1134e5f244c58ef122ae256c9cf93c934d2538c4d85a69b4d25ae424f817d33764f748f856b98c0e46cc9cc96b8a2af455c4d889af135a5f24cda515782fa26c2be4d7dd131e5682b5cc8352d724fcc3848758af7354344c589b12a1a1b7c4d7881f27ba5ee424f817d23e15ee64c795a12fbb54344c597dd136226bca8697b90c065f249748837106a455abdcc9b102fa5d54244803b235a6be4bee8db917ae40a4a4b89af093e543436f8c5f1a8a269c5b2939f203a5ee4b4698e7353e5444c949b1f1c023f644d58d3521fa4f24d12895b2cc251349bd99fd29d2375ccda91f133a247dc6b38da529a64a6478780831b8e37248d8950b209a591ad12d7dd344a26ba7ecc9b102fa127ca8686df103e4f748f85b1f93625f740be91f5135d46c61db91b12c066c7c7ec97c4b44b26c40be89ad09026892c67cfa70516633abeec9b12a1a5d544c798492fba614c9d889acb0a7614c36f86ff30de5694bba908b23655f764d889af134e5f74baa939f18be2f5c8148b65203a5a34d4f9929204a5434c248e01131e36e4a4b86df1a8a5ee4c7395112d92605c4d58d3521fa43bc9a3906d135a36944ad8dd71ace6304244817d05260abc1e591292e6e4842c60cf0f318259a4be18ce70dbe563cd0b85f52c6a44ec8705737a89a5d7605097a2a0db4ec4baa581798be2f5c8148b65203a5a34d4f9929204a525c4c7950d0dbe5ee4c7395112d9226c44d789a72fba1224c248e0102fa127c6a2895f103e605c836975d27ba25b4b9b93b12ea95cde4d68da52e6e4bd44778dd732ce458cd14959119f6359c6738ff111425f5c67788b520b6424c682942b2cd2540ad9bd99923e96cd64119834aa1b5d0ca865b33969e68b2d98c6d3366161a6c34936cb6631df4d45550d936626c40be89af09123e741fd851f2eaa543430199931dde6cc44d5832929516cc60be84891f3a0fec9d69a551352458ca955b1f9b8e46c4b0195492c1e0f1404d9535363d54364d889b3135e05f4baa851f07f6269c9cf8489136662d484a904729513e764c78f9caf735f7c2fa97b8a4cf1f6c3ee9266a9df200c400997b29dd4d6eb3497c3227567f61e799fcab1f2614ac753f7890e4fdacc9c6d30efa4ed27b2c98f0f9254aa8dbd1b726d95d564d2999d2ea95cdeb4f9276aeab26c40be89af13665d544c791f4aeab1b4c4d285f50ece4912cedd9db2071526ea4d97552e6d4e366a2938ca67b436c7e5538da71a4cf46a658119a8a4d2c9a38d4d21fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xccc19a89a92c521deccbd92df09ea5f4c6d29897282e36e46eb8989130a0ca46999645116e359c6a28c21169a6974614932b26a652245f48c5f266264a4b5293f91e8243ecd2f91f10cde109c87789a716ca125424d8ff51b8e62fc8d0944b2aba6cc4d915a69a06a26c44d989af07f6147c86a8333066a4144b52538d9a8a4d2cb3e8dd719e264f49c68d392d323524bfc96af34d241c48a895552932373acbdc1d309aa4144b52509b8bea6182d02c98f3409406e81a941713522694900903513523f144d2520193621a2c3449953131e56ba7e2c77b135a26cc4d885f52b5e263cb1487510dd26b244d755af935a11fc4d983f12fa607540e9905124f262dc9fc54c39366148c0e884f92fa66bcc4c79628a06b505c4d4905913496c0e8349b0320694a461a99290ac5b19b47fa520ba416468448e86aab60b2d944d39b0536622dec5bc96592c5a6422b10c67f2f953b1ec9e8d38a63b4e6498c594fb29e4c72a0bc9b1282e26ac4d489a51d8e26bc4d3877f0bd226cc27e83fb11ae55c419492db1d5a263c7c086e9324e655c30b87d111453b1e4d789a51356505c4d985f509fa26a41fd832927924b6c75698f9131e14ec29c86e90ef6585cd0992452dfe427c11e848900663e2497181991d8e078cadd9a94ac2f263c46785f50ef6585c46785f52ce21b9437188a32c4220a4b0c93fd1fa61884b285617a70e58bc92286892c32431c83f97f70c3a585ab1ac67f2cd94aee3db92bab0071a24b175417936226bca0b898b0ef61b9c9c389a52c5e1a2484589ab2d4212242fa940b300658d49e4984929c60ad4a9256359b722d349958c2126a6697462f9331291264a46eb985b0ee258d45f48bd72b3a4ffc4d48c29298629fcbfb95af1ace3ffc45886170c3a3f145bd986f16ca4802a61c9a5282e17d44c596a109121b9c3bd940b30064e1cb1786892116375cc2d8771169a4cac610935334ba522462f9929266258d45f48bd72b3a4ffc4d589a9185236e46b3977d1ffe58845b294c30c2e4d6c5bd9201b66248046d2850d04ee406c04595629f8b59a4be190b11f8a26fa80dc3e904ee052caa5916d2035600ec0192f730925492c01c6e72a6220c4c019956b2cb30847e4952731ca51fc9b650e7a1ce339a946d45925196cc69b89b3132ca53f4bed586599f626a4c3291d4ad5f36e49ac530387f6586acc9d0c3135d505e4d589ad0a1a4f2c4d75b31b1a24dc2d30c1812bd563868769971292a63849b958438b16610a9b8cc35187a5ecc9b89b04b4bb4cacd2e52019a6a26ac87d9200a4a326cc41a92f4a32b26cc4ba9194b0573e8cbd4982aa4036c8c87795dea32b206492b53579b7a42ec6e89356abbf351487e95deaa236c8cc71951136524652b43c30d2fd551464d38b6529ce5f6aaefd3472bbd69a69a490ed2cfa36ac9ac8dbd1ba269a2beed7dd1a0951a63c29468acff59fca285093adba424c9069686a8c30f3ca3051259b7226bc6e78dd11b8e3724a4c8dbd08aa4492d3ada752a1a48044d8881524a226b4d309251135a6cc49d85a619366679c4c5931702fa26bc23f92e9093e49dad98c9b124026cc40be91f5135d4b3e6d392cf1359577eb3e95dea40349444d693b124021d94369964aa4035434d3a96b1136249444d689af07d2269c9cf898b131e5284cc756b19366262cb585a3989ee68e2d84c9ad09226c22cddc98f286969d692889ad135e69d41f489b0b4eb5434d3a88d30c0626bc92889ad337620ac4d8849f02fa120490059bb936669d430189af337649444d69a61136205f424094171f3a664ad30d9bb24a226bc4d989ad2a1a69d446986031362127c0be84811f3a49dc90091632c8a47249c89a60b4eb26bc92889ad34ea0fa44d85a75b2ce69d492889ad135e26a44d890b3134e262ca86882b119e127c0be9251135a120498189ab076e5abc2fa9200ad5f26b4240950d2d5e426a981d587240169d64d389af337626ac92889ad136613dcd3a84a9136205f424093f72dea4c0c72e997b006a06dcd178313062a46b481f94af298e4404d79929933f214ec745944726d24a1a981c9ab135e49444d689a7136669d425489af2606147cbc183cb052669f404d916cb4eb49444d689ab136613dc4d8848134ea26cc4d789b102fa49444d684811f3a26aca8689a9134e55e4d0b5a75a2ee584c13b82b334ea4b5c7d159bb935e49444d699bb07d226c2cddd9bb252649444d689b12f1626bc24f87650dbe262cc3a950d11a6180c4159200a52766ec36f89ab0eca4a4c3c190e32d514a4e4d39251135a26bc4d582772a1a66ec36f89b1269a11fc415898b2d5e4a4c220972b209a127c1db876526760abc83b95bf011243cc9578e992ced4cee4d39251135a26bc4d582772a1a66ec36f89b1269a11fc415898b2d5e4a4c220972b209a25d424f83b71352233c99d817d13614cee900933b2b0e495c7f780451f163f7a946d35d25194b3e96794ab23b63c5c77390baaaab263c6eb9554b37726cc4d5832924a24ea44d64f63a92e3d8ab5ccf17217569a68389554af733c5cccf54c78572531aa74cd492ea263628ebd49723ad512e9a3945d2cfa512aaaad555333d4a969ac92a4aaab476c78b55dfa8ba577a953c341067a5e42773d10326b2576c8618db6afc736ac96758758d0e61d287dccfb13524d04b7296c6abbf) (ReplayFast.packedGroup 6 0x3694286965f2101448e4d9898b135e26ac89189b313621dec37383cb0526269424e82af2c5e19fc34586890d1a1224b1e91290bea422c9ff94212f46028404d96ab009a3e249355767ad566afa891c9b31316269c89189a90b261dfc4d285e913661b9cbb3901b35ce58bc9b186a1332d5d9e4d289a72ece5e74345908b21a5448e5a6932b134a26cc4d3912317ae409cb469567301a4cdc62f992926722d8ca97901f136212241578dd71356262c2f490fd1a6a35146dc89af0dce6574b93912b356a6b9c9b18eed2f4a44a46d296c921de4d1c6b390e721165fbcaef9a1b21a64a94be1966912e65e64ca1949f119a48fabd2cc21134a269ca978b63169a6cc2873ce6921ce6822c37c3cb00a20abc9355089a3064222869c9a70efa17a4af788d71ffe434cc3750e7a1ce33f2844d15531516c964d983e927ba6c944d651ef9366262c9285a03890210540cc51a7a92a43b2979d783319d559e5a69027134a559c97957ef9a8a43f4a2e5557a92e555ad50daa11361441e3369106b18726ccc61925caea362acaa497512a6e5fba952d699254a3f44cc98da5234d5d567309754a40326bc9abc49d355565968108f2532c9469e6d591a72d5e4d746dc9356b153028c29498a8b1872a2c92b4febb64e5d44c5551dba3b66252946c2932fcd4a96b4c8fd12b0a4a944c7928cb29f2d944d3905d329d69a699590272d1a40bcc0699293412638cd349558a79740bc61e59bbb37626c2c59c51f01424e4a940c1bf25015de62e3871f2c5569ce276851326dd4496346962ea3b76ca4c695ac38ef66b0a804d00921da56149ac907121763c5c8ed8dcf224a58fecc98da4b0075bb4c015759aeb217d4d0e8f23103a58fad0ed65d2f91478687e998ca4eb128c93a58b7b3ea2f5aad7cbd7205e3084d98549baa6e526a776ceed2b5e26b473989b3262200ccc5b81d523c212444d285f5343a074c3749a73131e4912b12c9ad029613e4b12977931653bb6ad78eed1ce626944d985f5135a12440a584f9279626c41f88feb02fa4f0cbe98273318626ac4c792012ca53bb64d28e7313663bb43b681d503a626b49e595af0bea26c4d3983f1131e680c342868332a647bc4d54eed9ce64f2c4d689a513623bb473989b3135a26c41f891ef13553bb6be9898f2cda490c34286831f9d598e2489662a94b34e4a524e73935a26bc73983e9136139ce9e589a523de41644d557559cba5d52c98c9b321b250bc4c79656afc32074d595601acb25f6a9e5d5af135a26a44d793cb13660faccb353cb935a56bc4c589af279626942fa960122c667827e2cfa52cba19b47b553cb935e4f2c4d558458526147c21d5219935a11fcb8859afb35e26a2a4dd47f2935480e3739202a44f3524d9398d8aef35de44d68149244e4a2aad7c9a52b5e4864c228fc51361611690c89b3135e56bc80d9845134a26c44d683eb131e13e4157847f093a14ec29c93070bea58d43bd96532c5e052cbf086e9087e64c4bfd830d0072065caf88e731dda42227e2c9b3147647bc4d592011f894b3e4c78da71bae4b3c6b397a4b56b5c9ca0bd4171361597e045965ea43326c480d89af135a0fa424e95af131e26942fa9218b177011c1869114a4335c9c9bf57cb88fe0abc139830705dd61164d889a5308a5f2cad792191366406cc5d95af243226ccd5a91ef135562eebf089ad356a5e3c7728481029617a427c898f31763e04aff96270dd24774903584593625f2c80d89a7079656bc90c89b3134a61147c0d7e1135a6ad4bc78ee50902052c2fa84f9131e1decb1a98bb2bfe1ba426184cf1f02502ca5c98f71d265a8aaffc98f2c6a17d44d696252972489c7d3868d08c6119cb7f86e3226257fca00830d300162ee3bd85f52ca64ffc3458689226257fac22d5af243226ccd5a91ef13555f2ebe589b0b56b28ec4d857cb935e56bc4c789ad2036269424e9ae522c61f343e79aab3241600e3bd9ae52a7a44c4c015931935a052cc9852198ef656bc4c789a50dce58bc344868b13621a344d6901b117a422c2fa9219135e505e24e97709eaf3d5c4d94e7d9cfa065aaf3c6e903a2579ac61c9ad0296630acddd3f9337556be4d895af136226b480d89a5135e0fa4373877b2396262cb1750d9a1b226cad80cb4d360226929e5c9ad0a1a4f2a81ad0fd206a26aad83cc21292a61dc81a9b06a6e33084d2e8c2917d22f5cace9370a06b6cacb699596b0fb61f47d4501b935226c4244901b135e40d44d983fb134a505cd0285f5116e233c40a9ad32a4a45fc0c0998eb4d36ca479798d2a037406c81a89b3282e33ec4d48c21169a6974614932b26a652245f489a5136269a433f868d0d12299c3458bd709125674be589af07f6147ca928d6732a647c486a91631dae0ad47e791ff356a0ca4c22998f2dd640ec62f82c31a665c147a08da519ce4cc4c9498bb26e24b8cd91866f2fae43ec84998431b724e32be5c98f32a569a64d88d45203640d44d99417135230845a69a5d18524cac9a9948917d22694d34898f18be58a49218d67266264a4540881d0bea43ec4d7851f0ef658bcbe590230dd22f5c3b187712ed26b24ace8d331b4a43bcc9096712e1a16448df8db9280a339cd8288d526b66044d04920b2cfa51749aa96992ff2373c8fd90bb1e2e375c8ed5a69b4d240d44d989af0a3e26c41fd89a521aa)) (q (ReplayFast.packedGroup 6 0x269c88689af2d1a406c4d893c930920feca719203056a5d2ab65c68d2405406e4d5910d135e406c7a1968d134a41644d4501bad1a4434c2489b0ad1b26bc88689b107f65a3480d851f21aa0ccc19a96caa3c7372c8f15107acba441ab46d01b2c2a269c88689af131e5a344d883fb093a0abc24491650dd23ab2b46d10d131e406c9128b4d26562694b0a89a72a5e2d8c8eb968d1b7226bc4d58d3313620fec24e82af18be65746b396b50efa17a46108eed1a8a5224998851f33865e0cc94996717d23a7cd8095af09126afcb6491651d5e060437486e30dca411c7ab99d92eb262e46d28cfd19ce436c734949d299e461c87798d92a4e59f46a4935529de41c4b4c90bb2ff265fc78b584798423ca280dd01b308e26bc88689b109fa54a619492daa0372694b0a89a7308e26c44c7995d203626bc24f910d07f64f24a7182b5030e6afa7e3c33325f1611e4d2910d2c2a269c4d489b113561e14c939847116e26bc1fd8fc720361b4c98a95292e962074d2f5847916e17ac46b898f280a46fc3e89a1c9f8f26a44d88fc7135e127c88683fb308e47c40c3998e9f8f2694b0a89a70bd6235c4d7910d07f650148b19a54a34f40848d3948ea407262c9015461849e1494a304f63a6563d8cd2e5affb4ae3dfcd7f53299ba24ca28fdcdd123f5440e6e89102b3933744ce451e39ba2478aafacdcf26516cc66e791fab2ff373cce4534b9b5a36f2838cdd720e14d766eb935ca64b375c99256ddadba4d2ac2cd859269543be877934aa68f5b749a3580db0b24d1a9a4d859269140be817980cb0bf617ccbf5865b0be34eac82d9051a75626ec4d98649e533ca4d9855579e52555ad92c3fb3649568ea9f95a2af975f2cafa58b3866a62caa34d469134d6bf6d7e987ea76739549d94f29a3ae3ca2a8ad33921f53d56c94933121f5585688696151eaa54544d789a50dce262c4d883fb1f8e1decb174f55aa2a26947aa999d203554f61ac92c09eab44344d89615135e05f48fa5615aa2a4434c2489b0a03f1274bb95515aa2a26a488689af1e8626c44d7951513521274157901f221a58541fd89a5131e14ec29c926f0ef617d427e9abf2c7a594c3a893f90dd21b8c372994d010a3d54a9e8201031a57e2a8ad515221a26bca428f432036407c4d883fb134a4c54346974b23e20ad415983fb2ad26554a195485aa2a443480f89b1135e0fec4d2926f2c2e406cb0a949f855e1274ca69b05a7f26afaa8ac9af1362127c886901f07f6545415a82b329c53a7e4c79634a727233cbfb889ead974fe4b65558398425964a9b98dc9eab5f447aa8145040d58360c4927eb0e726ac4b49872a4df263cd61501fa03e26bc4d4910d1e862d34995901f135e49bcd2e968d17d226a414983cb221a147c9128cfd1a6626ac6dc89a5131e26c46eb83fb2c1a69ec24e82af0a7614e4c249731009a4644ac18c5f1ace596404d85f5358658d46108eed2cf62f5c614948926620e249c9963d2b3a64a49a096b530065bb474f96852ca66c14734989121de2d94a4f8eb1290a556c69c8da530c6543c9ba599b935e5cbcc5c501fa03e26bc88689b107f626ac4d285f53336269480f910d0bea26bc28f9ab30ef626c41fd89ab20b222dc86a882306660cd4a6a876d22225d0cb38901b229a6af478154d5935e44344d883fb135626947a192c527f2406c82891f112d25354b829144b33726b4776847f0ece666c9fd9059056a3b42853d7f721356ace4d289b1203e26bc88691f5030e52841fd89ab0a3e411c82c90d4a03f26c44d5910d134a263c92185f5103a208480f89ab221a26c44d2898f248620744109ab3135e681441185f5116e359cc2485390a760feccb39a5522c6429c7e59a4d16ca232c46a93fd2a1a4f54776817d135e127c244910d0a3e317c1fd89a52ca2594c3b1877122f23fa49e99497319d407e3bd93fd358659ac80d87d30b226af47e59a998fd61a9ac3ed87d1355441e8838fa4a92f35146998b4d26562f5c813968d18425224c94933121f643bc9a38cfb292e26bc886851f1b72596404d95372ed63a4cd4c901f2b5e0e3c148988b36460eacb77945d2c624b8cb4c814b00663f446d298f926aa5fe4c548dcf186a47ecc7290bb26da3c5cc9e94a4a6eb4dd4cc69008ac3f26ac4b4881d2c3d47564d783fb1352653479f91d4a18326c40ec81d720a20fec4d690c103024efc82392f8a3ab12749be8f66b55f1ea4d57592584e664928d4cbfb17fa662c8d4510da21a47548af8eecac9b550cb2652c5936212249fc9524a3ab2694cce89b2adab458cb6a51dba3b64752798c58d1e6146564d9895f0db24652ad1d5a32589443688689b0b21f0a4cc8790392b023e9a739d8d3304159be35a86b92cdd475e8eb9a5ca21b26cc4d2910d333a39ca886c9b3221a448c4d789a520b226a424e82af134a17d44c7969f2e4e6afa886c9b3134a4434cce8e72a21b448c4d989a512b241644d482af13661b9c40f85f513165bfc88651239366262c8918cfb135234d44d58db9135e26cc5a6932b134a42046108eed20364d4c62f86e70ef626c46eb962f0cfe1a2c3448bd727aa12248139489266264a487d90ef1ace616c2fa908b047a1d8c3b898c31ffe45e44b9896d117a22c48358fe92856339cbeb98e32cbe577a840c9b3333a2692b59ce631cbe26bc0ab96b2acbf) (q (ReplayFast.packedGroup 6 0x55c434686890cfe3f2cca999d922c61b74ae492e3276a48b49ef99949f2363fc7c85541935e69bc4d983fb0a4226a41db9825256e3e44aa086e90db61b74d0697f7069e0d741ac95c920a21184233815f303a3b7c826953d1fee39ac7e55541b04a26bc4d992b71f220fec29083b72a820acc15a905108c2119c9df815f303a683476f904d06ba691ca9e9244aa8326ccc1289af256e3e4429d83fb0a424fdc01d83b72b92507cafc826b06b20d341ad93f935e6691c0eb93bf248a4a64c2885f5253a55047fc82370212583c0ac92851dfa528cbd09082aa7b561c2fa95409f2326cc1fd984f334a0d647b6d0512b9169be24483b7304a1b7c4c5999d103e4f74d379825103e66744c586df091200ec4d483b71eda3e4436f898b304a207c9ee984927a6269c7b686df1316609440f93dd0a524adca9e4f919f2241bcac897b7047a6a344d3877f25d255c4a0595c927be3aec1ad98fcb4df26b4af991772f224ba44d39a8d2b0e5754d378ff8b51b262cbdb9825103e691c1ad83512b924bdcd4680a325dd4f4e9749a8eaa7b61242449a4d05660ad49df93f926de54f493d4f6db04a207ccce898b0dbe5074ade8ef1011a269c30396e32de64bfcc24818f032a69347b69050af730d3cd795825b04a26c2886d8e331b244348f097b8b04b60949e989ab135e14a4d97957b134e127415795c3136669641fd898f2c7a6272ae1c6030efe0abc1db86df1316507497e97b70d1a08f401d97fb332a5722c12c9ab304a26cc99089aeb4b326bc4d983fb0a424352c12d3d3135e12744d58eff055e1b7c4c5882b27ba6094c249b19091258f44d6916527b6269c8948489007666744c586df02fe06049fc9a5920a63eb4ae19398b04b4f4c4c582af0dbe26bc41593dd093a651a9e9c9ab27a626bc4c59824a7a74f4c4d84fe9ab323aec7f453d3935e26ac9e9932113654f4e9d489a9135626b44d886df333a26bc1db93d30d1a299c34586890cfe422c01d848934da47bcac88757276a566475d9497342e26aaa4bc9a72ae24ba49ef9000a7a726accce989d342e269a7f4c089200169b636f86890d16422c9ee868d27926124ba582b525d24efc4d39a6d20a204f47b65a4db49a5722a86d3f93329693613592c49ce339c41824ed1b1be4894c6c58a79d764002b62d1512d8a629abc0c9a90b265e0293ec1c924f949b64d88479092a49b2781c98b0c064ba4a80921aae5b26b41db84f704ee5754b9697e8a2233cccabf99aeab5b26bc0ac95ad20223b0c0cb5445a89e4a6a99ad1f91d024862793d4e91e4e4cd2d42da85135159fe4d4967f28895d9ebb389b0af2326b413b848901060d74bc89050a0df23bc83750dd866609b49615227ab2e636ab83d44f1e655806bd996012e0d50264d983292f665024d8d5707ae0e5ecabedc9ab23d24a6c9c89872ae0f6344b8397dab24b12440829925209953ce08294f2a66b351469989ab28ba4cd491390dca9e700dc18694f2a9ab3c5cce48db9291d6ace82890009f8f0acc7e35695b29a5a529bac6bb0d5d4b4e48e92d2ab3769ec8c85815935e45b41f494bf302a566aab9d5731fe952564d794952b2e4544b628e5f0b163fd4d56866f297d6a663f69a98a9d334ccd04949d1a6626aca2e933529d24542a7eda5d17d25574a7e550f919e1f244599433902a22a2b13d23f2c4e459cd63cee9358d5c1eb839908b1932d94d2b8be9345a53f2c9cc09b32725eeaa7ed3cb29fa6322d8ddb1b28de6322caad25131013f0e4d388d71f854f864d883f113621204d0193e0a3fb26bc24e91fca90b1274149971aa30f52ccb9754cf916616bc42654ef823a4b82930d98d24c253bac79c81f31e562e68b1889eb6372d8c80e9b1b134d537ea6f99d8aeb30a3ccfc5767855e1274bb34ef59a663bd44d54f57841e6132cb8cbe917ae65c2d80d0fd1a8a3a6cbf796991fa26364d80580d99f66244c065869b6523cbcb729868ad136364b72936cb60335248769b01131e56149ac935d2d1242ead80d58526b24d74ccf9689a64e58fecbf99c92c7e523ac2cccfb2fae5274d9198592cfa4d549ae999f264e65fcbfc96892d31626eb4c96b5264d5d3e6998ec71a925d3a9bccdcb2c7e4de2b5ccd4929de5a64b5c5373a8ba6364b4c8d492d733f4487694592b0a5ae2806cd452fae638c877967d26aa41c485d8f1732fe5fe4b4c945d266a5254c3b8d492afa4034c6c59a99352011ccd45971a1da65c46aa8d57292a4dcc442990931353bb6b4c96b5aff265fa815d0db20554b764d5927b25ba4afa77ad45d266a6c1c77a57b9acfa5a64bdc532fb1964cbacaecfdd265d632e7b197f4b5ff6bfcbfa57b9aff2576cbdc5689a8ba4cd46aa8d57292a35244429688b39f399c72f81d10492148c05199cea01b6344a4e58dbaa72636ac68d85d31a24034c6556e5b6526c9cc365347b08e5272ba7cd332e9d6abed5789aab01b33ec4d4980d268e5b94a4e585f99f626a4c6f985eb1c330d4a204f319e62269a8dbc9a931b23b1c6898f2f236d477e8ef9b0ab17b0fdc19998bca6934d24bb09858ae9f5d3c79598e09d8f33ec763574f9a6626ac876974f31c333ecc7089a8a0370abcd5f553d903e54f2b5cd97f36625ae2bdcd97f36625ee29bed37d208d5a364428d56b0bf3a6cb72985eb0cb6414b729864a21b43f49a45615ac2a) (ReplayFast.packedGroup 6 0x6c946738cfb2446317cd3a94e7186a2d942fa8b4f29fa5ecca4e86090c0e296cac389b12e86122401d8bd717d26bfcd4f99292fae6be4b638db9284a507c6b394e922ee09b48618d3334d24d2479396991fa24d5488189af13625d0c4d386d308264bac28f936f047243fa881cda72ff265fc992999f1e2e4c9cc249765258953a64d789b1134e668cb989b251ace5d0c01d8489283e50946a285f52b0e36e4a74868d047251aaa74cda519ce33ec9118c5f34ea269ca738c3516ca17d45a794fd2f66527452d95872e8600ec5eb8be935fe6a7cc9497d735f25b1c3bd86d3359e548ccad959f22fa55fc826954906b655f47db8d33304253a4d34974f2d324d24ac2948f1fa2576c88153739a66339c67d949d135230d4838999f1e2e65fcac2974f3042417482a946f30f254e49b95079ae8e44ea87fd46b327e4fe2881d97f2206372c985d231333d6c96304860714b626a43bd86d3102a233ca1b9b251172685479186890cda3f14d6786f50dee4c2c42b885921fd6c964d88a5b0c121b4cd9289a9119e181cac3848900761deca12941f05d241e48cb8969228226b482691c532b61a24d5593fd2fee4aea83cc5f52b0e26c4ba18489007641e4346823928d541e6a1389a9119e20542fa8a5b2b0e00ec3bd86d3359e548ccad917d20f255fc085835b2b46456c964905710aa224cb5f858b25715cc6b8b89aab04b06049b350bbb2fe3c5cccfd99f131e42eacd1c9b1334626bcc1282af093a5cc4abd89a722ae1b7c4c5881f27ba46128abc9b307f6455ab98c9af33461274157973113660fecb2799a3270626bcb9889b30a420fecc128815334612741579a6f135a25a401d84892dea651cd5f817f1fae14ec29c9ac301460f2c8fe907329263c14ad193d925fe5ab4a13910b11724e3c9899208ac9f269c8abc4892c7a3f5cc4e5313846e547ab98d825102a26bccd1849d055e1b7c4c593dd230a269c9c189ad304a20544d7898b0dbe4f744af8529333a668c24e82af34de028c1e5829323fa53ec83994932e623bac337904d00761224ca3963d2b46612498993d925ea495cac8886132d6455a8c2c98b0dbe4612cd1c9b1091226bccd189b307f626a4d37982534ea593c4d3877f0c06235c2c995711f866a944c79061334a63fcbcb90c120a23f5cba591ff2f025d4c44e88910f563e0c8855aa5b04a26bccd184892c9e269c4d486030efe26cc1fd8521354a00ecc4e8fe70d1a1a247e78efb2faa4ed4a548198ac9f668c4d7942f334626cc4d7852107f6593c4c790d4ac9f26b44d49a6f304a593c92187670bea587c41093fd2c85593eba19825135a3694cd189b32c9e26bc29089a934de53445b28603313a3f9c7b8968ea9a369d45f48b4f31962f5ca7389af1a66317ca68902f2dc669d45f48b4f31962f5c6b38d4529ce33ec4d48db9135e34ccc129af919ce317ca68902f293a64a4b638f2721de5a649a897f926b241c491390baad1f122401d877f0c0662747f392e92abe3becad6868d2d1e5f549da92e328d6482475d900101e63a4a913cf1732fe67246e38dc92932523c22a9226ac9f26bccd189b30a420fecb27898f21a9593ecd189af285e5d0c5eb9825102a539ccd189a9135e69bc6999a7517d2317c9218b4f3196412c5b2902f29a25b8cd3a8be9304a20544d49243169e632c6b38da52e862f5c91094e7135e668c4d9852107f633ec6dc9a6f1a666be46738c5f205e64a4b638f8d2cfa5344a4e964f135e26cc29083fb1b8e37242298455209a08e486a99bf31f61b4c3bd81fd0d1a64d47f2564fa6aa41c485d8f1732fe5fe4b4c998d31b2593c11c90d5337e63ec369877b0a7607f43469935315a3f92b71d9293645412e40a8603313a3f9c77d8689209553465eb9a7517d22d3ca7389b30a42317cd5c955935e641845fd8bfd331607f4277853b039657b4c56961cb54b1d9433f877f0c066a94811931eb34726bcc12898b103e668c4d6974329a20acc97496e3134d5346cd197430dbe262c4d694d1135e668c4d6974325f25b8aa68c9a70efe180c9da940b30593c9ea4e8d451e4d4c86ac392991f5e675ab71d70532ea53dacd1c98b0dbe609440f99a312be495c3bd93872dc61c3497655ad91723ffacd1c9af2e861b7c4c5852933460acc15a93bf26de1decad6898b0dbe26bcc12881f12be14a49ee984927a6269c99099a30ef64e1c8b1823d34de66744d49743091200ecac3860727325344ac88faf2eca4142ad6d40b31f553463d495e925aa5f6ca6883a92b59668e990823d135e26a4ba19825103e1b7c4c593dd30924f4c4d38489007614a4cce99472e96668ca13977b135e1b7c4c59825103e4f74c249321047a4f4c4d3999d007614a43a2983b117248240e881fd26dd5dee3a893870c0e4e64bbd958734de56449b595e925aa5f6caeb95adaa8656b48265321935e5d0c36f898b0a524c8415982b5277e4dbc3bd87590d1a63ea990c98b304a207c36f93dd30925d2c3bd9acea027651c80999a304da104c784d3bf26dd69bed3789b0af7326cc05185232f723c22d37da6f13664c844d75a6fb4de26bc24e8eff055e609436f898b103e14a49ee9b19091257244d69165069a269c7839a8d0c0e18248659465256e683ad37c9b1135e6094d378f91131e122401d89a9076e6094aa089a70efe180cc4e88d71fce)))) (q (q (ReplayFast.packedGroup 6 0x458c4d4877b0da60edcaf982772f2260648a29a47359e1a34345868923e23f3c4c79243248a561cac895d52a7a652cd42918932fa609aa04d46b275226b2a35d1031362458c4d789a928d6269ca04952b131e262c96d81ed21d5502667d8ce718be668cd3a8be928d62d8cd7f9a9f32525f5cd7c96c7134e440c4d889a9252a173c6a2859311ae180c8f385c521e25d0c5eb991b34ae1decc93803b1ace28948b18db9135e1b4c9118c35135634d41db90fd340e50244c7846735865694bba97c9276a1d5cccb8b4f27be5df48f78ebb0ed2247cd8d902132125444d3194672f665ae498d949d236d50264d58cfb19ce317ccd19a7517d251ac5b19aff353e64a4beb9af92d8e440c4d889a90ef6649c6b382b5056626bc369940927fa538c8f7540993560edc69a89a734ea26a494a859311ae180c8f385c517d25d0c5eb8b633236695c01d8db9135e33ec369922319ce317c98a952324062d3c9ef90d728125ec48108da5293a4432a35d9a3220626c4ba18a25056a26bca35898f131626cc1fd8f71076e0b044d5914524f605fccc74f71936226bca35898b131e5d0c7b8868d31f64b6a7b8c9af28d6263c4d8898b00761b4c98a9523241207f496d546ba2061dec36995a528d60edc4d58f7128d60edc4d58ce735f2317ccd19a7517d2440c4d89ac3169e632cd4f99292d8e33ecbeb8d33057e3444c719223186a539c8b189a92a566324bd9949d26924e449e28f271ace5a647e88d4516ca25a4ba182c1228a1b4cad28bd7056636e44d7860725d60fec28f954508ce6124a5493fd23ba1ea4a27947722165eac810935526e552a6ba189b10da6548ca548eeeaa8b26bc1db89ab0da6569430392eb13620fec8f8976527f13dc68998f712a894f164678815229951ae88189b10da65694d619743007628948b189af13521deca3586032eea5df4a95955f276a5bfc4d989ab2c3248240cd8ebb1dde4fdc84f80830112147c9ca8fa720a203cc07681c703864f1429d8f10a8d7440c4d89743144a0acca35868d2832425494c541993626b0cba1868d0076289415a82b328316a164d499490ef6233cd42914d123e247434e88b522254c96992930ab50b26a43bd86d3119e6a14c07914d0b161a6c45a967f1ed551ae6738cfb3346488c62f9a75220626c4d618b4f186a539cc6497b3293a2d945f498cb353e64a4beb9af92d8e1b4cad2974300762f5c51282b5056626bc3bd9acf2a46672c89995870c0e656ca3592eb20f226c41fd803b2412668c1ad904120a64fdcab2914527f256cc93d95991d5614ec7809a732add41e66999a69269241e42339418a0f32f5c5a789b1135e181c36992eb07f6567cac3957f2a9248249ec82b50566458c83c916d27c211940bf93f9327e147c8249b0f250e4e64b269880a0f3339c67d98cb353e64a4beb8d3334d2181c36992eb0ed2359c6dc89af13523694b3e935520f226c44d786d325d60fecaf0851f21a941e66a28f270a3e5a649b9881f34d64e64c40907932921ea4af49aaf111a42c4a82891d101e162c95a50798ed226b44b486090c0e296c369881f273269ac8b8988112da68543d49078a8d75d0c01d95872afe567c4d786d31356410482993f92d563ebcad98ea72b3251ac75d99952b223aacab2903323de69cc7748edb09e65e6c9415103935e440cb9851959a6668244d5919526ba3c9cc4d999ea20726a42c989b10ef61b4c30188d70076122488183b7274e57e47f489ad34f2649c8f39941131e262ca929a4d21d61a340bf81811d1d65061db89b1091200ec46b86030b261dec36999412f924ed4b7f91ef0fa24f7cbb996bf2965440e4d89a7533465d0c24489a90b261dec36989ab31da440c4d683e91d06263c4c5898513123f5caa393fb1366451435591a3359e509cbfb875f2c6e5e047ca85b5287e48d48dd97ce9d1f3a3ca744e83b1da180c3699ae733b1440e4d598ed2e8626a42c989b10ef61b4c4b49103131e262c4c289892a4a26cc34683fb359e3f5c3af91ff0d56468cbfb96372f023e548a285b5246a3a0a881d8ed0c061b4cbe4881d1df55cc64d889af09125cc4881898f2a4a262c4d983fb030205fccc75103935e269c7f489ab13625d0c01d89a90ef61b4c8999ac32b4a4ed4b7f86891dde3f3cad681f924113fa64d8848900763fa44c7898b2a4a69340c080bd22060fec4d9510393621224369974b22fe53a698a952320a53fa61db974300761dec3699ac3276a1d5cb7f8fe92de55cc6d3a99a32e862f5c67d8ce718be2fa45b29aff353e64a4beb9af92d8e269ca7389b11b7226bc4d486d3244630d4ac38a5b0bea2d3ca7e97b3293a5cc4d928d4529d20edc45c83bf1a66359cd3493491e4e5a647e8910307d2430c9aa9373103e48c4304860714b626c436992eb30925154ba59522a8ab296c30486070da64bac28f85f52b0e00ec4d8881f30924e64c40945524da651c3d497db09363bdcaf4523192be369cbfc997f264a667c99392313092372cba59947291e548c8a292bf2e9e09cc8f49821020655f2881cd670bea2d3c304860714b65d0c5eb89b11b7226bc4d4877b0da6317c4d68da512d24bacbfc83fb2d5e440c61a8ce732fe67247e4948f30425d3a881d325333e3c5c40f9849273269ac8b898812e9625b4d0a87a9359e672c81b9078a9d3668c4d789a72e62) (q (ReplayFast.packedGroup 6 0x671cabe582fab92693496899e7262e26cccce898b0076440cb6c86df13623bc4928906f2b224914ad6823d24123a2497a8ed720a24fe4c1755c9a5a226ccd2686df131626c424491032db226b4928906f2b22572415797272e51572688189b125a226ccb6c9a4d1316667436f89ad24a241bcac89245047a57244d495ad201e4ba48d98fad2005403ed2692d113661b7c4c589ad24a2440cb6c906f2b2226a4ad689b1333a491411e95c91de2122401d89a724123a24807900320a2119c84a500fa5a226cccce89a722065b644d68ef10076693436f898b24a241bcac889a92b5a491411e92091d1226c4cf3931709124bd476b905127f24252801d425283e3b4c801900f344d4bd64d896a51da65092ae4d5c906864ba4b7989a6b49b6934a9989acb49b693496889b3220626accce898b076e0cac19396d90dbe26c497a97131de24f6c98b88ef007612249fc9591248a08f4acc8ebb1dde691c244803b076e0cac044833d2002559482884611d023a9ca5d5a47b48e269c3bf92e920024f7c8949571135169364d59a4d2a6626b291dd10325a226ccb6c89b10dbe262c1959a4d135a11fcb09923b27a6269cbd483b7064e47349fc93bb254e49ec2809a47135e5edcbcd953cb49b4b444d9910306560c9cb6c89b11de226bc2449a4d27f2425482858599352339c4d78db9218661628d9c9b313164d8c9754ef193661b7c4c58ef12366181cade52d19362440c19a833325a20abc85d8a3b360a12744d750bba5a23d0c4d755c9867e5722a2cda0928b143d64d383cb066626bcd3f99c32c1e057c823929921e95166a4e945d31b25a646a49458b1b75174b4c8db931b65fe46e390baa5a326c488197430076122419a833327f24b44881904b065234ccba189b1274649bc4d496452d62263cb45833506664fe46b3853b0a721344244803b29ea3694d3a8be9169e632cba1803b17ae33ecd7c8ce718be269c5b294e7205e64a4b6397d734d23514877967d17ae33ec4d48ce71b723f244d8848931d64b8a968d4f5135960cec199050ad171b4cad2860331da3becd0e504ba2064e8c4d4898f2d62412c4d3968b06664c844d797431362440c19a833327f2233c51d926f091200ec3bd9645316a07e4971909525a2411c828924d252e6afc336913920e95f764d78db9218660629d1d7431362440c244833506664fe401d89af258a4e8c8284fc9a8ba5a64bfc96af20e2667c78b997f1b8e3f24bee98daa1775abc85d518593620cd419992c527f24612a2cd0ed28b1510ed569442b1b736e44d7945d2d325fe49ac9071333e3c5ccbf99c91b925264a47845531b55ac68818329135546169809050b34726c4204917eafdf5fbc793549fa93e26c2881d10313620abc36989af093a668c4d9898b2b4a4614cd189b3131626c488189af093a0abc244803b0ef61b4cb5899a31366262c4d7910313620abc3699b191fd265544d656b19356679cc3396b112be207c98b997d2c7a3c1c8fe94fb07960a4c7a395232bae3ae4bb5990f209e5ba48ae5185934e5dd48c2908b27b9668e4d89103135e12746dc82af34ea668cba1848900762f5c3bd86d3244630d4d7c8ce717d2317c7a183fb2ee6263c93785390a766124b1e818102fe45946b38b4f1e8e548c82189a716ca632c4d58d3329ce6a7ca7e99292f665b1cd04933f135e440c7a1898f0da61dec4d882af093a0fecb1e8f4724de1224bb981810076548c0bf9043135645944d389692d2a26bc8818f43131e1b4c3bd89b1055e12741fd963d1e8e49bc2449773030200eca91817f22ca269c29d85392f0626bc8819a751e86263c369877b13620abc24e83fb2c7a3d1c93784892ee6060401d952302fe410c8b289a7135620543ac8769339614ec29c9a7f07960a4cd5e960f2e7e656c8f4939132c64f14b8787e5301d5e0ed3d9a7f07960a4cbc1960f24c646448888fe5059601f4b565695ad2a0f2c28f9783284e447cc87904f2f9d4cfe4d68da7267e3e1c8619b05329a48847c6967d26aa41c4ccf8f1732fe5fe4b4c998d23be6084b4298b2b65330d4c6c9b0b36523cbc73954599fa25614a2c90baa207440c8b18db9135e33ec4d499a335f2339cd3a8be918be26c46b3974328d626b46d390c32812435ca3589ad220626c4ba1803b144a5e4434694f4af2351ac4d6910313625d0c01d8a252f22119ca7a5791a20626c44d7946b135a0fa415a9791131665babc8ccfb19ce317ccd19a7517d2440c4d89315169e632cd4f99292fae6be4b6397911a66539ca0489af28d626b48618da72e862f5c6b38a2522c636e44d49223186a54ac5b298c934d25ecca4e93492cfa4d548ca959f05826442acfcce7334633ec6dc91031362359c62f9a7517d24c545a798cb353e64a4a358da7135e26b48619791244630d4a73916313525024a9598c92f666be4b6397d72e862f5c6998b6534d252749a4967d26aa46543bd91332b0e1b4ca919acf07d200ec51282b32412567c8c0957f22da6c24083810909e213aca51927b27f23a1cc9190eaa1af269c5b192952a566bfc2e7898f13166a7c4d9992921ae43acb6397d71a666ae4a4e9a0926923c9cb3e969930334d54bfc90bba0e242eac91c6d334ea5d0ca9189af13521dec25c9285250e19bc7fa828b32464132bc8d409135e26c4a3589ad07d2668c88197430076) (ReplayFast.packedGroup 6 0xd44a679a4926de4b049fe88a1277e5714a9e9ad9309e056429d8ea4b26326ac89689aea3ab4fe480d5037a5a226bc81b898b310a475452d993125a21dec9029919206e263c4d788b3135a56243749b0f2d6e50c2ac4d205206e1dec52d9429135a263c96889af07f65624b22833506664fe481d96a4ab13262c4c789af07f6503a81bc6d30ef640dc4d7958927125f5419a833327f24c04a7b57d5a85e26ba81bd2d10ef64814c8c91330c1222cc4d690370db65f547e796b730e540dec4e89af310a40dc29c853b21ea1dec90289ad25a2646445997192c8a5adca185719aeca48143bd91330c124b44c42991923aa26bcac39589135a40dcb8c8fcf1f5e225c2fa8b4f313a2d949c48bd70a7614e4d6789690f5a359c3e4920d07f636e469988b30a464744a78932f052266fcb5b81fd235648ac1d483af2a0a3e9c400858b230d4cbe11e8b4f29ce69d45f48c5f1f464fe4017932f020660fa997d32f35fe40bcc94951519f636944d68d331a8a4084c84955936466244b6e967d26aa41c4ccf8f1732fe5fe4b4c945d31d61224acc51d1b4ea2fa499794e716ca6bfc8178c5f325254546d289ad0a4635149688d552b4e47449739a07078a42fc148828b2cfa1fec4008fa331a65564d91945d2d325fe49ac9071333e3c5ccbf8dc73156580cb078041048e3fba8d3d2611a925a64bfc935920e2667c78b997f234e672287ad0f52af55c66b8c89692b1e44ccac387c91166028c29198f52862607cba283892b4e4f64aa188832456411281bc77b359e08f496889ad135e4814c8c91330bea0fec45990372c8a0cd4199943127b258e4b525037935e56241fd940ea08b44eca82858b208956263bd91330c12181cac392d1310a4814c8c91d5135e0fec45980a30a461b7cc24881f12be5624d679719206e42b411e9a6b090252c436f9acf047a562440f9849226617d41fd88b30a4650c49ec91852c72404aa58d4b1066a0ccc26084db27f24504980927b25ba411c960802f3126413ad35c95f103e1b7c96887c9116626b43d6939934d65d1c8855919a5a21dec29199192b1e1da44d69acf0dd24562c8cc9af07f64b443bd9885240a64644d487c927ee0ca495b80a30a465ef44c7898b1312692498f99a509da0d3cd6795a730561d9c3af83c51f815ef64d792d1310a4814c8c89a90f924fdc19480a30a465ef4b8683fb0f920ca405185230dbe612440f97192e8a42b446a9a71238e0e6c1cb834f1f823c22bded7bd0dd21b6cd8e936eaf7b1dec899958725a26214c8c89a92e1a26bc84f83fb0f924fdc19492b70146148cd679389047a5ef4c41853b2bc6581c7d781d702fe3d14c0e97a6ac0f26bcc158fa3069a6584148960708c25cbac41c0a3309e6694c41834f06ba4d14c1555e3935e06040179381272a4134b07845902b24242d8ec34f34e23d12c8cd88506524adc05185230ef65bd479f83cb32326b148b593f930366c74af193c193164f02af1d133313a561caf15205935644b44d75885b10a26b49c1920513564b44d0589a8b10b148c90289ab25a220543d692c710e226bc1fd98852dea41cc24e937cb10b4b4490289ab341626a2b5bc6f30dfe6b3a9e0c98f2781481689689aea78369249e09205051a0d24b5b59699cae65a2cf7c53b094667bab86c7c92e1a17d4c4295cc9fb7182491b50b78f9222bc85b53e581464f927e0c18101463f047ed927b08f665e27e0d1ff092a126ccbc8fc107365e12a75c49d07f653ac95199469d4f67e4ce18ea72b61442e454910b1f3244ead26c23d359d4b464d8848925a226ccd26895f22065b6436f898b33ce619c4d7931732fa572476b82af35ea6c6490091fd093a627422189a70ef625d4a9183cb209a3d1cd67990f23d2644a76bd2d113661b7cae4898b1362122401d8ed70efe5074301940b29e93b5eae489b1091200ec76b919508ce5d0ca7a519593524b444d9898b349a440cb6c86df232a3a44744917d220646547448e911352269c76b8ef12b9245dcba18bd725a226ccd3a999d169e339c5b294e717d2317c6998cfb319640bcc9497d734d26be4b638da71ace69344d790c31b72262c11c95531fca6c944d381031dae5d0cae489b1091200ecc0a846329e96c9661a9b2524464f2cc3d517da48a56b48be519593525724ba19103349a4b444d986df131600ecb6c89b1232a26a44d38ed71de25724ba192d1136666744d789b12b0e08e4244803b0296671ca019335032d465692295ad047a500ca12587b9a8a5ecc877987b23293bc6ae492d1136666744c5803b349a440cb6c86df13623bc4928906f2b224914ad6823d24123a24d0184673065680e01d96f9284a4fe4d014ed7a2063b5c7488ce735f2317c96889b334ea66745a789a729ce2d945f498cb247626a4c17974317ae40bcc9496c72822359c8b18da71a665724d2689af131626c4244803b201e4e44160908f1a8a6164aac905d0472671cb88500f9dae4b444d9999d00764ef276bd743220650444d882b51dae12247d193f9212950464d389a9349a4b44cf393171366262c88196d9282202f4bd692f4a823339cd7c8c5f25a226ccd3a999d169e269ca738b6517d2632c4d4982f136248ecd2686df2e862f5c81799292d8e12244d795251ace679ca088da71a66572498b9867007625d4a918d4530b255645fd818923d6))) (q (ReplayFast.packedGroup 6 0xec0cc5b1b9ed64b449f389ab0da66c6c4c795a52fb246aca1b92d11ed61b4cd8d898f147614ec29c974327ce4c543bd89af34fe1274ca6960f04720abc753963d23823d1cce957d9934e699ed3397750f9a5f62d8dd1ab1e8626ba8d5da7522b25d0c5eb8be91ed64b449f39315169e5674d2e89ab244630d462f89a9135e0fec28f91ab2f666c6ca7398c9366a6b447b290d4a3574b444d48f6b135626bc28f83fb23563dac69992d11352483467d9a7522b25d0c5eb902918be4f9c98a8b4f34ba40949a094371a8a2fa4c659a9f32526c8c87789ab1b723694459877b0da630d4a73958f131e61247b295a51ace2d94b3e82391ea2469c763982132125c54cd3993523ba3ffaac7d4e71ed634cc96889a9241a33ecd3a91592e862f5c8148c5f27ce4c545a79a5d204a4d04a1b8d4517d2632cd4f9929364643bc4d589af0a3e0fec6dc87c91b4a25a43d6958f116630d4d6194371ed626ac96893e7135226bc28f83fb2e861b4c4c59171103e56948568fa51f625714aa197af2d4a4fe481d5ac3b586296c4c490d51ace5914d9a90072cfa50b45b288cb3502469a8d5c9a7366a6b447b290d49ea326ac4b487ad27ce22cc7a8942d0b6a20748d58f4f2ead4c5698a961f27f96b0ea73943734ea3dac4d592d122b226a44d7851f07f636e43e4920d19f625a43d6958f116634cc6a2974317ae40a43699223186a2fa462f9ac32772445c5a797f5204a2d94c649a9f268241a4d9190ef21aa359cb22967d285a4534ca491a711aa6a06763982128de522cd409a969ed73dac34699cb135e0fec24e901ab39726bc28f83fb0652672c4c7898b21a9672ece589a70c064b447b589a90ef6649c9fe88d70f924294d4387df217d672ed619a169ed726bc28f83fb06523dac4c7898b21a93dae98a989d342e269aa1bc9b1286e3dac4d7849d07f61a3480d4f6ba2b21b4c3bd9437359e1be4d5e8f6aa86f456496889a90f9250dc3bd99cb30d61a2c34491b92c3268d4d78972328a626144c488af123a1a74889586bb39626a446787c9286e1dec3699acf30d61d7c3b489891faa291c48e945f13523f5448e8a47119e1f24a1b86d31f8a50e483d977912de216c8544fc5905a26a446787c90da63f14b0c87fd0cda55d2a2fd723115e517c4df896f2ef258ac83d85cd2dee3f12abad575217d672e4d488cf0f921dec3698a5b0c0e18248dc99cb359e1da4c07891f123a3f1445787fd115242fcb0c885d10b644227e2c9a9286e1dec369945f137e3f144b787b72ef2574a7eac9a9119e1f24a1b86d328a63c9479697791faa25bc8509471217e16443db96baa37326a446787c90ef61b4c9fe87b7217e46e47b5869d0d364272c07c6090c0e296c4d488cf0f9250dc3699453301e5de42e3871f12de5d5c8509342a2b326c43699159206e269c301877f25a250a489688b320160fc42409969286a582c4c791332eea502c3ab8fe723ba44bc8a385af0e024afab05d037134e456480591cb361950d629191cb0efe180ca14848107e20ca427b94352c16692495191332eea3f9c8b291dd225e4694976834d261165a64d386031166234c40a82af20fe5d044d7500ba25a456481b89a725a226b4805996920913f9e7f397d8a0931dfc3019049135e670c0ac877f0c0612741499a7f0a4653ac194898f1eca6cbc8998fe72eea5f648ee91632c4d41269f39049131e44cca65d77523ba532a824c9af3386057c1fd974105764a8c8245969a5a244b44599037134e180c8ac88d3102a41fc1579741135d402e8969037134e61244c5900b103e4f4aa1ad435030265a28e5c3f10efe61248e592fca25b26ac89689aea2b34b444d49037134e4564d688f65361a3f0a88bc6031fce5dd488b51599f8626ac29181d122b13f0e7e183fb135d3f0e81b89a713524b44d9a8fc335a23d94a074fc39f8626ac36f90cc9f873f0c1fd89ae9f8726ac81b92d11f86263c85e4fc3934e1dfc30189ad2b1e26a47e1859311ae1f249db955f214a42dc7a49a671eee3df484c90bf24ce6a6c8335037a5a240dc34495d90dba44bc345874d0e9e64c44598fcf114164c6aec86df219a26aaaecd0370cfe1a34aec9931310a40dcb7a86890d164b444d693c111663f3cbdc943127b20f2c4d799c302be4f929e0d9312dea0f2c051852313564adc194916b2782621429190370cfe64c49fb96f5256e45ac19495c107360e5c3469ac51e7e3c2cc0d906b006a1decd6094830c064ed4cb080f133de57c409e81a0abb308e4c1657b9b58a148c95b83292f7245acae098492bb1520e01a80470796028ca4198a3049a091cc0595f122d25662c98d931135e4c044c7898b21b14c0681b868d326219fc4d79301348226a4344868b25a264047d8976529ed6906c988523135607448ac53b9b4ae4ee45b25931a5a264c481b86890d163f3c4d6867f0d1a26bc1fd9a41131e6432d20d931310a028c29192d1135240dc344868b1f9e42b44d789ad0f5a69049639137116650c49ec9ab707f61f2433f868d2b4e14e429d88a12b0e08e4bb297052a9a00bc94f904f2c1e0564c9b8ebaab4f40dc34492d10d1626b4c988fcf135e0fec33f868d321b40ecba55a41935e0fec9689885206e1a243458fcf215a25a43d688b30f9219fc051852306524fdcd2097a3321a427cad391c7306a550c1cf834f069a) (q (ReplayFast.packedGroup 6 0x24dc49c8975135e29bccbe89a72eca26c4c2495cb04725374ad7982d1f8e4fe2ad7cda52c2a4b446108b651efe4d4c5eb901d291226bc4d489a718be3d54c94803b0472539c6b38ce719f635146dc9243169e685cbef95af1a666c8c8778f272cfa5a64bfc9359322a561cbd69209299a078cb7f98b4a99b4dbc0fb96ff31696456673961525a22d945eb97df18be269ca738b4f2b5e5274d0b8d331b4a08e4c5089af07f65d946108d451b725c54c8a81d103a630d482894cd17d21decba59b290ea23524aa9877b091200ec11c93d903c6568cc5a819727f23ec414895a0aaa7554cc679549239e65c4a478dcb23c64c92c8ad61504725c54d0b8489007662844d783fb2eca4dbcc8a98cf27b207dcc5a98ef2b62065c34693f920a23ec4148877b2dfe5684ad154dd891208e44d593cf27920edca7192a927f20ad4a6e55a1ab224b9c44295a0b19f1224b0a803b135e554c7f2929d2f36513cc67972f1d760a449fc55cb935e26c41fd98492c2a269cbb2962926f226a44998929126e24e44b9896d14de65f43bd95a52d42592c33f9407047a181cae591071f6250ac1fd906503a64fe4b4e542ba8561dbc33f877b32921ea4b9e90c52bba4b544829543227a55caa15c9ab011a6994a7155cb87f65d944d68fc720ca074c9fc969ca48b62347e38fa2ac530ccc19a962927f226c2b14d3792c2a63cc9688c21127224cc4d4955f16ca3dfc9a989752c522d3c4d394e723ae317ca448f5532524914ae583291356652469984d709a20cd46b38ce719f624a46a28db912e625b4537942b09a247d44d7542b97d226c4d169847293a6c8c79390ef2d323f44a1598b5047200ec2448145027a669cc9d904720a24b04a60985129ba509c7d3944f2f3e0384c49542b8ef6317cc57964b0cfe1d843b7973d2856431448e98d91fea5b146a4870b0e0e43b461a8c4b2b0a61fc9b69377a6b262549bb934aa48b24ccb0a84d709a20cd453789b10ef64914b7f94070ea208f4777974b027a4142ae5c93926f226a449983332c2a561caaf89a7253258544998a6f13621decb7f9407047204f477758f3b1e64de44d48933126e24e44ba8a6f32fa26c44d783fb2b0e5854ae5955f2a326c6cbd689a7135602fc9fb94e3279e0234d1f8f9307360e5cd74906ab1e724cc49b893912ea58544d78a6f32fa08e4c798329279e0234cef89b107f64fdcbb4868d030263e4d8d9305134e68fc1cd839735d25734cb059dfac2a63cc046893314de24e449b93cf047226bc4d883fb27ee6c6ccef839b072e6ba4ae69960b3bf677cb0a8937126626c4c79997d135e25d41949379135229bc49c93cf04724e6c95e89a7213e68fca71802f091257349ca5961a0d665844d394151ced6ba6b0a8239135e0514cee81ff1d6e088cd7458f3ac2a677c11c98f326f226a44948939135e26acc0f959335a2269cbb290ad1ea65324488890f136261241fd93a114de24ccad2877b12ea58544d7997d2dfe1a340bf818127f2181cd6790472a9a4f947d8829125ce43c443d8f6f2ead4e869d092789ea724e49bc89a913566b444d396152eca24a4c7993e3303e3d4c3d699df047224cc49b8a6f2f8e00ec4d88489275e06640cb96ff0d1a4fe43bd85f51f62671cac895a1a42a58b2cefd8f333be26ac494893927c6607c537893336423d4c459926526f226a448a95a1127225cc4b69519329257343038609200a16fc9af936133225854ac985832c2a00f49bc89a9126624dc4ba896d14de1dec33f910735c242e49345991b3221ffc40090f71f42419cb9e97f30eea1b347dd59df935e63cc49989b107f66124b0a8a6f011a586cd9089a70ef6592cb50970b280e08f4ac88fb134ca63e2c79d61531e654cc4d658f3b1e60ca44d69615135e65f404689b12ed207540e999df0ef624cc4d889af135a0facb0a8a6f2e5a501acefd9df29ed68c627c9a30b1e726bc4d69379135224cc4948937127225d4b0a8a6f31e65734ba289a721b65fb4be689b109b65854d8d8933127226b449b8a6f2fda573c4d689392c2a24a479b938aaf9b26c44d682391e6e5f349c597ab2aa668aa9bcd379055e26c29bcd379135d39c673f8e70a6f326c4c249740b5c36b3ca03823d2b553afe75f9ae0aa9f459cb8d954f134d42264d785291dbe51d4844534ba69667249bc9324a98b0b2ca624f2b9e563cb4c3e5819a1b6431aa4cc9ad1b4a5264c0c57e39b4a33ecd91945d2d325274c6c8d4921da5f8cb57907129aa667ad8dc9b13636269c9688f6b366a1b4c4d598ed29963d0c4d754cb931e532cc4e5b35b636269c7b589ab25a226a47b29ad1366a26bc96d81ed21d5500e11c9402b6376c6cba189ad07e208e4bc79765280700eca015b1bb6363dac96893e713561b4c8ac89a7286e472c8a1898f2b4a699a8a1c48107e2450c72b8181208e26bcd3f840d25b550de8ac89a71ed64b444d589a91eca6b44d9a89af21d607b496d5159a2b250dcd8d83f1135e69fc20791c1293d456696891591ed61b4cd10898f2b4a3d44c249743363612044d4814b262a1a34c5a5315b4ea5d0c0a5823913564b449f389af0da6263cad2931511661decc9a96b7286259147e79ac90cda07ac7fa8fe50076040cbff4f2fb12a3cbc8ed5a21ae866c6c24083f11ed626ac96888b30ef626bc11c84f902966884a1896b70d1a) (ReplayFast.packedGroup 6 0x25d44d792fd27b66c444c5962926ae26b4b6689ab14de359c69a9251136245c4c9c89a724462f5cc8d90fd1a8a308462f8f7f26a6695c998948932523b54d0395a52eea422c301969719fa26a4b0a8db92cb25e8c86d9595114a339c31292252fae2d3c9a39b00af4725d4d88898b2c524d5c4d696cd13560e74cbe8a6f25fa4f6c3bd89b1135e0ffcc9c89a70c065a5cca89615011a26a414997a3347a5dac7468e9530125ea47f986192d056016c0289ab011a262c86d9595114a6864bfe86252a123a44d6b5805a072498a8c5d9dd028a4a2475b81feaebb65f4537897525fa4f6c4c59357135a6c44b1496cd135626c4c9c89a7240626bc4d4849d2c7964e64d789a9093a0a4c1e599392eba462cb8d97e72d565cbcc029286a6af262c9ed92fd14de65f44d8877b135e26a4149849d26ae0fa4d2193050eb21d444d3823d334e64ba8f3d1e72056491a9a0cce7244a57dc9a05087a1b6421ca8394e52fce5ea4bbb517193520a4c5b28b63079667a407a97a2a7b74bf44d482af13614946d88962914de49449ed91712b4a20dc7d2575d87965d72ca8c23d2d2d6c46d8889b09d2f3a5cca85b11a5fa26a41579b1132fa4bf498b8935126229bc4d49a43135e1274149877b357e561c4d4921d0bea40e416c82db05ae4c1cd26957eb6234bf44d482af262e26bc24e893114de6afcd888f7b25fa26a4157997d262e690c4d7849d1cce24d449882932c2a29bc79c959111de3d844d6847f3242561c3bd8759047a669c7d39039335200dc8b38f03134d6c46b0a997d25fa26a498b9a43135e1274733893512620a4c5379b1125fa26a41579317135e12744988a6f11de23b4ac89abeb62326b4a999b112f964dfc346877b2e3a669ad88d2fd13520abc98b89af093a24c45379abeaf9726a41578fa72f965f9c45c9b10b57f5bfcd5f4e67926a24c498b89af25fa26a4149997d1cc2399c73294d7060e26c424e82af34f6623caa79167134e26b49cc8601113d535e7328e671cc224d44989317135e4bf44d4829332fa458c7bd94d7136212748fe988f1dd2589c4d6971b11de5382a6bd2fd135226bca6b849d1361535e97e89a9060e458c98b89af05265854cbe92871dca47e424489b09d1b25d44d7997d2f463a34a6b4f69935e127c1ff8f68b4232d8c4d38c2131a25eccaae9b2b342151a64d394690b92537a73cc7d31fa5526e610906929366c0a9c5c17d35653e4e84a9050a447262cd905031a0624cdc9118c2126a539f611c80351cfa545aac9c67f0d1a62d2a24c4890076065ab78c9830ede592a966c08702064b32a5dd71524314bf6b14961514de262cad292fd0cfe1a3411c94bb13565bc430392eb305a26b2b78ca6f1316569497e867f0d1a52ec4d596f10d12422c4d8961528923974ac992431ffe3e4c45980813565564e537898b2b4a4bf4344908b27223ffaa24ca6f1316569497e8689211651249c88ffea89329bc4c595a525fa19fc34694bb13565bc4b0a82390d12422c4d889af2892021c0409ab32b2626b4d1583e9029612048cb938b1cf15126a5d89ab2c2a4bf411c8a6f13165694344908b248600ec904538ba84e4e2ad59c2390076122484a8ebb35664b8ab78d6150472262c3bd962914de649c97596f0a977585497e8a6f13165694344908b297617d4a2486251ffd52eeb0a92fd0cfe08e4537898b2b4a1a24845868d136252ec30191f3314e180c3bd9615047200ecd0b93df2ae1629ec53898b0c06235c845923eb14f00ec24492e9314e4b8aa5dda17134d62ee4d6850d34554de69bc9b23079662ea97ec77b14de4bf44d3898b0eb21d44303962f2b4a26c4b1489af32fa52ec3499711342e26ac97589ad07d244fab88ca6f0ef6262c3a8962f0eb208f497e89a7334e685c4d88a6f13165694b14877b0ea2181c4d592eb135a12040a589af103e1d64a5d869325fa269c11e95872c5e58544b9896d32fa5c447db98af2c463e9ab88d711090226bc1f489ab103e262c3ac86950d261d8497e89a70ea2561c8ff8a47123a5cf482d8f8f235e4f6491594b4ae235c444d68481029626bc1f489a70ef61d6411e87510c0e561cb1795a52c2a041491580352a2e0204b1186ab1fea44e4337866d1fde3e941da83bf29823c547d8984d1f46126c9fc81e92bfa57c421f94789e2b12044d783e92c2a51d484893f92a2649ec0e18f14ae2368acb8894b5232e142428194272f3600ecbcf513f935e0a2c89f84412ae552d64d783e9297e3ceca5a54bba9761dec53792fd134e262cb1787510c0e5694b149399346e685c4d554bb8ef629bc97e89a713161d6411e87510c0e561cb1795a513625854cbe89ad0296669ca5d8e61245600d4aa5919d347602047fa93f90cda50f2a5dc9ad090258544d79a2b2e2214344d5881f29764e448da54bb935a26bcd1584812e22509c2818509232e052c1f4823d2c2a547401d91eb1fca065c7d3979b1d6a52ea8dac03b277a500a9bcc2af364558065eb9600ac5358a48b19379135224cc49b9615135e29bc3e987d1136261241fd91b5351e63ccba5877b134e4dacd6797651f5e19b4939823d1fea0534cd38691316a06049fc803b0912411cb7d819725f664aac79d74b2cd546d6b1489b1135e0fecc2491b4addf26f4b77848d25c558a69bc89a9126624e4aaf96292c2a63cc9bc89331252))))) (q (q (q (ReplayFast.packedGroup 6 0x4164d0b89aaa74b41644d598492c2a1b9c816817d0bea262c0469765065213f49cf83b7274a6a548b58fa324664aa4b6892b1212a13a4bc6904d244656d41b8837b008a494a82cc9a920b240b4c249765248a0cccccc91f5135d416682c89a4a48b40b4bb2881f0dce26a4d8898491316416492289ad319a2564b4f89af2632147c24f946111de56449cf98a1294247d4d668fa320a2594ca3196fb278e0a44a3a93cd2c1e0b3480b82e12e5e06bc0d2808735c549168169765273e49144d7502da05a26b4b0a8239231e40b4b0a89ad2a66207c1f8898b0dce61249e989a72eca11fc4d78fc71ece586c3739849205a6c6cb0a89ad2a66207c1f8898b27a6269cbb2877b135e3f1cd6e96f129ce317c5f4962f169e68b45b2984718423f74d2b91d3325211fc11c955f334e6cb427c95872ede0edc6999379006e56ac9ec939126625b240828fb3186a6bf4bb18db9359e4e1c6b38da7362252dcacb8f8d2cfa3fec495979f28fa3dd438b866d2c213fee3b089ad08fe1dec3738ffb31123ebcba690512a8d622667d898b2c2a26b4a999b110dce4c644aa847f2ec61deca5b95970472669cbda86072b0e359cac897f7342a6224ab0913b2c0a35149fa936d1dea1fa4b4c96e719ce5d3a7b3c9a91ece0abcce18eaf29fd463e346867f30596b764d684f92c2a500cd6e50f18ef61c544d790f1231d40b6b0a902d135e0fec373877b13164e1cd88984909124c74244898b30925c5cb939525056a0acca71531d9356207cc66931d1f5a181cb938f9331e540b681689ab2ada5c2c373867f011a5a844c59223135e557c11c89a72b223ec4d3294e2ae0f26a4ac399a72e0d55b6b5089a4a05b19fcb85902d127a23b4ac8955ea05b1b9c4ac9b1113164c62b0dd61b135d5a6ea03940b356555c64d3877f2ae145ee1db823922f5453e0e8830d060e453a88ed0392239557e37390b58ef61d42b0dd61b30923d0ad8ddb1b2c29586eb0a83fb30920744b0d89ab1352262c40f90b52abe269cbb2969b2e0a4142b4dc6e707f661244c5961503a2586c4d589a9103e42d4aaf89a72eca5a6c7d892c4ad370fecc2481d12c3626ac4c5974b0ef61d4430393872c223ebcb4d9b1126395a6e0e889ad09f25a6c0c0902ca16b0fecc2481d12c3626a43e987d1216a55b48b1974b135642d44c5877b0ea2181cd88931cae9f34cc67d974f2b0a4ddaab6d84913520fec8b187c924da5d2cb0a9b1b3142262c0e889ad09f255b486e969b0936060476695b71f460204b8f82049d9b3b34cc1501785ba405aab0c98b24864f149c8976ea6df0fec4d6847f36595c1e157849d34f666bcb839190aedf5c54bb750dd87f66124159833321ba55b4215936ea3e347fc8f856679e8257f43379374a95b52b44d74f6b9cc6397c4d6826d24314e9619993a4a37b26ac43591bcb49f42d44d955b7839a56daadcc1052b714c764ac931ca51b26a44d79a7f33864a3428f8293349d5dbe4d68f332ede3daad73c6ef35cd453e8aa8239229e599aa77cfb12cd55f060cb97c12c114a364d4849d251945ee79a917aaa6b456c45b979eb19b23b4c665749890e5d22907c0db0c8e4a72b7ec98b0efe4e1cb7e5179847205f48bc920eae4b39747318e652ccd6a4ed4989b2b5b726b4240814b35b651e27cfd1971f3d4e2e9c5803b2e4940064d38b6529ce475abc6d78d135546a604683b72fd159e64d5903f2cf1598eb3189acb38313d427799c0b31700eccc58bfd17f6072c82a91a92bda40040438219013a54d4a775a2ba32e68aa9ccd399215d3b8e7719560a92320ac4d955f3935613f419492aab1770abc4d4508b91661f244544f6b88fe44d2ce0c3c3338142ae3748f1ea887263c4c58e551cb226cc8b58e5b331e26baa56c67f1f5252b42c594431fe950ce4679432b0d361a48ef560197d22f5cc8d9a5718424dc488c96009cfb021c01d84ef03ee26f424681971cfa06fc7808fa704ce0bc2cf5c9a70b9e67ac8c990aab3d7269c2e7919333d53b1608398ad295e4dbaa4dd85d29354a2e4d68ebf02924a2a7aad4891ea949664d986e73622207c4c598c2a12b122484a5105a20a496498b89b113161b9cd8895a51d8a4e64abb8fad135e58547b5995f2482422cba04ec5828a26b4b0a850d011a08e41058ec528f1441692c89b113161dec3738e631cbe441434687512b4a181c9cc98bb135d44168459259262e26c44c586e7362226bc24e9105337a5694abb95f2a1176c44373898b24b226c4c2495a52aee398c72f98bb135d55de9cc883731854966b0a9259011a262cd8886e725965694abb868904720514b6d99dd2d9a422ca48925caaef1b9c4c595a524b20234d8892cb0ef66b3c11e957733ba5b34a489a1b211619b4c43814d03fe5c04d6f525993161b9cd889b1b24b2569492f8835106e422c38293fd25595b3675b8eb303fd524626c84c9292169d6d3a9614a6af3b048a55629847a1d5ad88db11131658a49ab89ad2d9a26ac9ed89af12ea4bf44d482932c2a29bccbe95a50ef6494404689b1093a64e44d399512d2e480c301977521164f3c8c5975d300a0ffc34f908723ce48fc4528619272200ec9ef98fcb00b25d4d88898b2c524d5c4d696cd13564bf4cbe89af27b629bc4d895a53272269cbba908b279e180c911969732a226a424e82932c2a5d74c028be932fa) (q (ReplayFast.packedGroup 6 0x52746d289ad1dda3facd918cfb2fde5a646d28d4521de59f44d68eed2932469c6e38dc91e4a3ed422a91512f6a5f8ac0ccefb35b162a6cce89a9131e490c4d2976529ce43346998d4518422d3c99593531b4a26b44d78c5f0a7214ec51d8d672e0a08e4c549a5d1eaa5224c9498191f621f4477d87a91f464a646dc8b65005e671cc239b2321de59f4a228e6130ee5524a2e93552d325ad2c0cc98f147607444d785211352490c4d297651cf208e4b8298190d1a1a24345905120c560663bd999d1352263c9218a3b03a226bc29089a52eca39e411c9705014614e429d98192b0e5644336944f22c6224c01d94c12efe411c7d191972df64ecca13951d33725e7aa27c9a924862694b8297652982269411c970501465d940e8954d2efe3e8c1e2944f007641449049517020e277c73e5819931e59ac7d587d330325532a22c9a52e0a3e8c01782392532671c0e885390a76263ca228e5f02b2051410b917534a24f648cb84bb2a6a3b14b079280a88b51147d35735934a08e472a8181017e5794b9a58a9814614840e881613152673c124975529da08547d3828b2eda48bc77583c51f2d53060c0848920a25304bb9913935d539e64d49243134a39e424f8161354e09240258edf29da67ea73cd64b2b2219fcb28966b0d2a39e2b25c67f0dc61decb255ad9aa561f4cd905445934e41347d19299005a5114d6c527ba19a34ca93bc9a90912585401d88cf102a49dc93d916320a2561ca1988b927793bb66a28cfb36465fbc8778eecb33b6c6ccce89ab20b2619a9a7d699269e47eacced99d36363a8485789a925a21f24bbe9a17134d42be857999d25a226a43e49b1b323a3a84b0a8f1b1e323c74304868b0b224d8ca11996b134e00f40469208a15f0edcb0a5971b23a3a84cb890592aee42ba8fdcda7135a26bc6dc90c323f543f669a89ab21fa3e327f5cfeb31b1529ea5386e92169516e4d5995f207e516c7d159e5b3ca51ecb77524b98be5ecad8ac1d1362944764d482af223947c6d7789a69ceb00ec244915d1cea3e9aad8c239027a56c28e1c3b7011a08e401d995f028a470cd775acf8efa59c4d6759c58efa6712d30c9af0a3e0fec86a56eb936226b4be996eb03a66982d9bc9af366e26c41fd9615091208e401d92c527f241448f89666b66f6cdc4d850d1b6363eb44d8860311ae08e49b28fcf21a2492cb0e8fe5117256b492680bf35a63b8e8b58ee2a6cb00ec11c89ab2cf202341db995f26c96c86b2e9b209dc7510cb52578fa8065e3aa2dc1d528b602f404284fd1dc64e72776d67d1dd947ee9aa96b49ddb4d5477656b5ad6a41c2d76c23902fa00ec2449aec9ddb3bb483857078bea296cb8356799caa396cb3c5867b6363a84c33599db63666744d95327a64e47ec9945b31a64e6cc4afa5071a64e41c49ae527ba4f6263cc5c9276a21f458c4505173a53245cab33c17f2ccd3b160848ec4aa6b54d44d5502d87f640b488759258206649289ad1352c2968467b19a10a20f19fc883586f894a61ba9ccd059273226ca7c9ca251f256c16d8289b0a5174a2cb0a4f2b9e4a3caaadcd5b913496b9ed7389b2adfb5bf44d95825b04a585280dd01b1361555eaab98469f3b3e74c8e50afa0b242baba4c5392e9167be12699eeb133074481698989da33b4476356f985665be2966d2cd272208e4b7989ab341600ec2449517277a57f4b40867f35e20fec7d882b31f4a69543bd965d2c955a060a281070212122401d98a104720fec9fc968103463d0476181c1037e41447d194af29b244e43bd9aad250957f6826941f056641449fc8f4102ba57f4337877b0d7619fc7fa564b8cda592c3498ff4a59b0fec9c88239259a5bcc4d59a0b314200ec24495b92a2e4ef4084810735664fe415982e9284a507c7678ed31f4e0514a248eb51d863c04a5790d508c610eab79c239011a5bcaa4dcc2129354cc69988ed4b1c345d4c70584797d25574c235327a64e667a968d2d12c294c9e993902d1e2d6c46d8889b2a20b44144d95577aaee26caaafd55f13654166d8889b2a93340b4a4c58dba05a636a8d3d02d234d5f7681697dcafc740b4bf15459a05a5162911d22313655ae681696b8a01b40b480651fba05a47ea838d02d20e16cc68169b30aa5340b4a9456d5adaa26ca967d02d259d530e81694c2a19b40b486652dba05a4b6a756d02d1d596c368169b0cadd740b4b755ac9a05a6b22a17d02d285d6bce8169af2b5a36b444d9590bb21626ca874d02d21d15406a8089b2ae135c244d9524fa05a493abe9d02d2fa5406680c89b2aefb5df44d952ab8dce26ca932d265136567b681699ecb37f40b4cdf59a1a05a6682bbfd02d2efd663e816998ea1f340b487c5839b07226ca999d02d26655a9e81696a6ab17562c4d95569a05a55a2a07d02d281d417e816905ea1ab40b486a52dfa05a4b7a8fac83513654bde97b89b2b09320dc4d9530fa05a4c3ab65c81f136565c64ad89b2a0c340b483053ed88124fb281ad9f531dd4236d2e9a57169e2d94864908caa274fe4a8958bba2c654acc5d57c1890200d4be0954b051a4fe2816d02d136143b66a490ed206a65c28b9cfa333fe45cad77d29935dd4e96c259894a32366bc72e8e61232144d60818105226940b681693a5134e5b2cc2491f5135d3b8e77192aaa74b4e949d6902cb3bb677421d53a5a74a) (ReplayFast.packedGroup 6 0x5884bb291e10292050c20884151de65914b3d8333208e4a649f89051006247e490d9039336626a2779c6030efe529cd0984f9334226baa05d5332c29529e3019b1b2c2a5d944d884f90472052c24094a72c2a5d94301877f2f12180c4d888b3214a26a415789b12c2a6c6c0a597651166180c852823913520f2cbe096f50efe0fc427c940b1362074c823928ca8175f94c5a93f928163ec41998f3f35e63bcccbe9807357a1b9437187110c6a6a22a53c9ab011a657ca53832903fe53dc3468ea904de552c75e8e9d1f4d5e264d884813636052cb0a823907e213e4a01982d289256c4c8393f90302502c82890472f121ba48fc8e811d7d62d6b0a814b31694786d8d89ad2c2a4784d1889b107e25e3a8f0c9b123c26c6c4d684f92c2a0fc4c50847f2dd614ec85589a72116561c2fa99a7283626bc9b7976f028656dc1da821534ed506e6b389ad18be6c6c610941b17d23f7433f96eb131e4234a44992934a634ccc1290ab16ca58544d394e7211617d45a79847364668b467d8c3533ae339cd7e92612d32369c4d58f552ec259f4bee59d7935a506cc1289a9186a369c6b39a531356317cd8d8c210cfe5bac4c7908d17d23f747aa8d33291264a48558b652c2a269ca73908b0bea2d3cc239b232ec259f4d168cfb241a682c6a28ef52d325f72845d82513525bac4c7867f34a626ac8458ce7116648da845cd67135a317cd8d8c2128362fa47ee867f2dd6263c84694893252694c699982521562d94b0a89a729ce422c74f8b4f308e6c8c4d589a90ef61d4437286e333ae3514c5783f109f2684c945959728ba5a646d38f55301a59f4d168c3519f66bf46a492cea46f48dcaf9508ba156269cc1289a92dd6263c4d683f134a626ac27c96152986422cb1995ad337d42aec1289a90cfe5bac4c79a5313564c14b38952ab04b26b49c189ad283660944d390ab169e2fa4b0a9b1b2dd6263c3019a5313564fc4673867f211a317c6108fdd260a1b8ccfb99d9266233f49129489325248f46998da71ace30d4a209a111cd25d84b3e949d31b24984b4c97dca7e31dfc9f89238b04b26b4c5e82af08fe6c6cb0a83f123c213e4bb29825079641f4c7c9a832b8e4a2c81c82731f4e011c88a89aeadd726b4be981d52dd60cccd30541bac2a506c4d39b1b23c24e7c9885a8ba6423ccaa0dda53135626b4cfa89a90c06235ca0d898f280a1f44d6c541bafa6506c0ea81d320a1422e4d69b0d131e074484589aea1571db44d885eb2156437cbe95239931e48e4d455a53935a26c41f89615011a13e423f83b734a609dc9e182af2d0e5fa29e1c9ad13620fc49e1814304ee11fc94784f934a658541db93a9011a47844d499ed3472395415a80312c260bc47b28ee923e168e64d893a9135a0fc49e1814304ee11fc94784f934a658541db808d23c240fcd1c8eeb235239640ea917320bd46a6b0a83b7011a26b44d883f12786050c9d499ed131e09dc27c9a5308fe478482891a9006e5fac73f9899254167b64d689b107e24f0c0a182772c2a0edc04699ed135a26c472881812bd567b681f99ed2ad268e41ba92c2a75326b419493a92c29478611c9614a4c349848f089aaa0bf417c4c79332a43b47e4d05921ca66726c41f89332b13326a4c4c97e124856bf66109afd2aae5274b448ed0a50f4a1cb979ac7b58e498aab8d5d133f13b8676c8ee13445558e0a59592ac4b5d94b0a5311935a0fc485993112c4957ce7ff881d2cd5484672c82b31caa48444d75981a46600c44d5808d076e0754b3c8a0f0dd266044d592330c0600c404683b7141e57ccab18329073a55c490781d503a641444d592330c061dec01886e9131e6a2cb1496ff30a26652907d529135d55c63bd89a9141e1ba4ab889af241e4b6c4c79628b3031dec4d3998104724a74b399af732660414a869562b30317d411c929cb3a748cc01889ab011a0edc0ea81d320a259e411c929d2c2e4b144d7511b89fa446a9abc239028a4d5c0cb5973810e65caccec1ff141e0822c11c3cb23b161e66a2987928b93ace7598eb5032d3afe75f9822acb721c4b2d9038a4fb00d4082927cb207099c7d356db89fa5b6ad2dd51f2fa2696cc74814532055d8687797611f196496ac385f52a2d59ce04683b701b5687e9c888b724115c56b8a9a1f2ce55b0e0a296c2acaf669cb3d50c9a04e43245a7563b935a4ec4b0a52e5a5ca22848a695872c7542ceb0a90b31359422e4d489ad07d63ab44d59ac92c8a422c46b96570bea561cc9289ad07d6667427c928ab24b58544d389ad324a674ccc04f3dab22675a9b7c9ad09f20fc40e897652efe41444d7818130a24dbacdfd99d135a13e41f898a103a266fc999967b066614ec4d7936f2b724a64adb8f3d08ce660ac4cc6070dca1deca03505f9352269ca9587d135b1503ea0783332eca466296fd70503a2148496f84f520be6264936833520a149b601d84890472651c936927909365e6c0c58fe52a2e07cc93895ecb06b26a49218603306a54accd9916300764bd474893bcb0bf33eca4e8da51352617cd8593492d3259f4bfc935920e265fcce49549291e6c9cc4a986524f65b82d85d26124f66c2a866d99d184226a44c79243169e4cac9a989a5135e317c51d8d67219a34ccc5489a716c63d9477d952b19ce458cd2a9a5d1eaa5224c948db91fd66b64b004feb99f6))) (q (ReplayFast.packedGroup 6 0x3724cb2950b31be565ac1ec48927de05f4828983cb26b26a44d789b12c2a08e4c9a868d0d161a249fb99531f9e59747d88efb30f2269c7ff99b32eca6aca9fbc68d2c2a08e44d584fd011a0ca4a9493f70a763ff4244803b073a066c75d95bb2f1964d64d889af07f61decc9a9b1b18422f5c81493532c2a08e462f8cfb135226bc28f89b107f6530c6d28d451ace3f2c2fa8603169e5f7c4d38b65204e539cbb294891eaa3ca4c9498792b223ebc82899a7342e1224c288d3306660a44b7d9b2325ce55f48bc976117d259f4aad8ec731be36e48f08d67234e5a34c6d4fcb9e32585411c89a90ef626c43a886e333b2269cbb28fcb1e3a3ec440e95f332a64fe4cd99ab29f976c6cb0a89a91e321dec3a886e333b2269cbb294e72ce23f2c86d8b65136226bc1fd851f0dd243e46998c5f18422f5c8149353237e5224c948f552ca236e467d94c31b4a35146b3966b1f563f4c3118b4f2fbe3ca4d9197612cfa56c482884891f46411caa696fb238e026c61a957d22f24c8cbf78be92f7e5a6476397f921da5abca4799c9264d64d64d584fd1d5a54a437499352c5e454ac3ccfb130a36c6cb0a8603134e5d944d893f918be30845eb902926a617d45a79027291264a4bef8b6529ce3ca47aa9587047236e4a618da51ace56c482899a7342e122401d8fa31a663aecc289b232a9261e4bb096992cfa5fe4aed997f36616ace4599ab32b62579278ccf191e42181cb355179a75645e28cfc17d2c2a26ac046803b233e4f54bad565dacba08e43bd89b11f9e3e94ac88fad324e5bfc7c99062afdf317c67d89a91a8a6c6cd9197ef28ba49846738ec70f926c1ca959abb2fbe5974c789956ad7b483477a527d808e49f2acbd59731b55e263f287eb1f953d7e3f387ed1f9546fe80e902716ca2d3c3bf90c9116e46fc7af9952b16f695cc5b901ca987530c4d3877f0c065e24d0996bd20be5854d8d94c3134e1dfc3019789342619fcafd97e513621204be985390a76478485289b129865af4bc489a70c061dfcd0993f12fa54296157803b2fa20bac2079a7eaf1326c4a6189a70c061dfcb0a9b1b34625e24b5e88b3214a26a4c5e9b1b2c2a68c4ad894f6ad7b54ccb0a54c393626c6c27c96152eca530c4d496bd298626a4c5e8f3f13626c6cb0a81492eca13e48a594c3136226a4b0a976503a667e28a5d14b1d82544ab5ec9ab011a5af4ab857c1935e147cd214f3fa98626a41e596152eca26c479f97c11e7e530c4d489b1357a1dec33f99f523fd5f0611c97c0a3ff26a40238e5d2c2a4474a7991ff26e95f064d4961502965f0279fcf3f298626a41e594a736365854bb284f91362478492086e903a608e47ab810301365a4cc6398f92d5a411ccbe828d082a4e148784f579362530c4d49241337a074c1e596152eca3e9c7ab804d31ad4906a6189a913626af41e596152eca0fc427c9241363665ccb0a52419f4e0a1c9208e5b02863b8489c805121464fe4c5a50a38ef626a44d890a323fe67ca770cee134463ba42408422a48326a41e596152eca49047ab804d31ad3d5eb5682691f455a4e05f96929e7f530c4d8961513523cfcbb29b1b03a208e4b7a8f572fc9530eb0a97651362530cb0a89b135920ad405f9765135e1dec72a54c3ab6253dc7e389ae9e8b09cc2208422b5936b243e49b1b2c2a54cc45989b131420fc427c8f4503a2530cd8696c12efe14ec45081432b6e561c10c8215135e55440af8463212252fca2383b52b713d16b0a97651e8a26c4b0a9b1b2ac611fc1f884f9011a0ca41db827706d61decbaf81d3028647948a584230eaa5754c144f459a666b243e49533116626c4ab184f9186a5d7c7d781d302863d148eb87610ede675491b93d911aa232c8f0891511661eb4304889722c254747cd88f32fe2428486292d2a3af6c6cb0a95331362317ca7394a716ca475cc948f7f18424d4c99b933907e25d940e99635169e4facb64956335921f247d78f4535326c8cbb08cfb11aa232c3bd847f23c2664c6a28d67349636e44d7988d315e61fca4a96b91da24db411c803b2cce247490f51d793626c6cab18c211efe4d4ca44908d23ae1dec9d89621169d6b26b0a976513626b24828847f07e21decc839ac92c2a5d943bd975f2c2a26c405f97653592414472a89aeb20f5e24a0194f70472052c8fc990706663d6ccd38ecb2891395672a93f92a266aa4a6c86bb22726ab2bafc9b11f463f1c4d75ac999ce5854afb89b118be6c6c61094a716ca3dfc9a995b12c6a2d3c800948932525b1c27c81d30286452c72d95332eca539c1f899931a8a359c4d78db91d5a147cc469ac91a662fa4c579847345a6824bb0975f1b72664cd8d84f92c2a35146b398b104324e0cbda959728155d7e61a975f28b261a4b5c53eb8286396cc2393eb034e544ad4cc77b136267d4d5e9a98aebf26bc6aa95972ebe0db475b9010a8b3359ca2c8cfb093a4752a05ccfb28b1529e301877f294e501cd09940b3342396c9b389b12fa65854bb289a9136267d43bf860307e26af49fc901b23fe64b2cd0c4f90c061dfca539a1333426c6c27c86030efe529cd0996151de6452ca0589b12fa614e429d94072eca411c82893671cd96686cd089aea90b52144d45367ace254aa736d61513520134be88e6d26cd3bcea0589b13636180c3bf94a734265f4cb0a867f2bf6) (q (ReplayFast.packedGroup 6 0x6a8ca3b97c72b26082481a97211f7e125ccd8927f119e4f143f398710fca1aac35691ed1eb22614d0a59a39362269cba481d12be25bd415791553082668ccbb930eaf8f5f1c98b9afaae9367bc1579b1b117222cc45b938f2e925fec4d283070616453cbe8803b047213bcc569a1f2a3e021c12399851f4d45feb0a99351362269ccf78489055e62848bf8a3b2be26104be8915531d264d440a91e1303e1f64429914cb1d347e476c8ee535f545fe4d889a72dea45fcbb2916aa2ff26c4157917f1362269cb7a81d1261d6106d8d81d1102a269ca8e953b055e1224c2095f1147608e401d98a133de4784c74999d097604f4cba99f932da509c1339aa31f4e21c4a39596db2da4e5c9ac8fa6a72f269c15791f9272e4b0c1239988aa3b0abc2449841047200ecc5099ef23c24f64043951d27c6509cd0091f9272e55bc81c99db330d6106d8d81d123c213bc10d914f31d24f64a8e93e3308157c6cf78489055e2054d8d81d123c257c4277821b31d24f64a8e93e3318957c6a7981c703860c347308e5f1cba628440a91e12be239d4af683c7303e21c47de5977adea6c6c11c803b33de122415781d122d60204cba84bf229e6944cbb820505d247e410d82152bda3b9424b960d346566ee4d89b1b07e268c4cdd5a1da7fa59aac4fc9a711a6180cc4f8f31105220b4d0e5359a8e621c4c0f5585ab0a4d64b1f9070a05b13f44d8902d131e54a2c37c9b1055e41fcba059bb9362510ccdd551baa3659aa756d7651dc56316a1398c4b26b64d44d74ef99842510492598d11892312c82e948b1df13b8e157898f2dea3b8ac9ad935131e585428f8ead134e5d94c3789b107f643541999150b543263cd50586fb26a263c28f89b107f6585475689a72eca435433f83330ef66cda756c51f326a263c4d883fb21aa0ccc19a961522a264d44c7877f0cfe6cda8a8c9b12b624662c9ac9b1326a0abc4d7993522a226c41fd97c11d5a585430189a72dea0f2c11c849d05266af428f877b2b62669cc3790392c7a411c979927d2e7d3ab67568d33135626c44d783fb326a5f046dc9b1b184245445eb902926a612741499abd0ef6530c6d2961523c2359caca8ce731424894157963d18be1d44b2886e90dc6666cb0a803b09120abcd8d8239117218949c7941f22ba0c2c043961d28f659947518e953382433accdd99b2c8a3f3c40e9b0f36266a7429d90db07960f0c99e9193134e2d8ca349aed1ef217148648cfd26622fa4c2a948932365a44c9495272019666ec9a89b1135e0abc1fd97c134fe5854d8d8239093a0a4c28f88a51ffe436cccd9ac72cae594aacad595337a3ab44d588b3136226bc1fd99352f8269fcb0a915104720a4cd5e851f0ef61b8c898933d114259147e79b0f23b2521cab5868b1dd600d4d4e846708b645e40cd8e6f1ebe5822acacead135622cc4d889af07f664d4be09a7f093a0a4c28f877b363656943a886892ca63f3caca910f2fce3ffcd63967b2ad56a76b0a89af0a3e26c41fd99352f820a4cd3f956b006a521c77591d91d5a26ac24e9abd0ef66a7473898311ebd66f675689ab116626c44d783fb326a5f04d3f849d0526147c3bd86e903aa074ccde87512dfe3dcc8ee84cf2b2a3ffcd4e4ead9d5a561c84f4ead936226bc1fd99351d5a66f4374849d0ef658f43a85653855e5d028a8d1e1136264d4d5e867f135e6c6c8a8902d135667d4b2983cb134e485c86d849d0ef63d7c15783fb2f823d2ca938db918422fa47ee8b63316e522467e8d332c2a4894a618da51ace6514a5e9139223a59649f85945a3c226c4c9a9abd0cfe26bcd8d9151205a26accfa96530796269c90b90db093a1dec7af82af07f65f047a595271b7230845f48fdd16c662dca448cfd1a66585491294c31b4a359cca293f19e863a7c9f88c5f169e339c9a099292aba4032b29c77b326a26c4d5e867f22a226bcd8d902d135667d47af96152ca6684c157849d0526147c1fd94c323c25cfc35b86b334fe4a34943967b1f6a021c74b9149323e3ea4a96925a9ebf3d7cbc486a6a2a358548a88239334d454633f99350c06269c1e589b10ef60abcd5e89af0526561c84f89ab33ea5cfc35b86b322a2351469985f5169e4cacd8d8c2126a64cdcb0a9001291248f45f49a2d29364ce4c118ce72d8e681c35d94f331aa4784c55985d2eca489424e851f07f636e4979833324965162c11c603134e585433f83cb13621dec1579abd052667d4b9f86bb29e6608c2fa9587093a147c1fd9a992e360b6c16b951702064a1ad4cc67f35325d12c11c3cb1362127428f83fb1046608c97957e7916626c41578fff2b2a5f9a84fd9350c06269c1e585f5135e26c424e82930a3e0fecb0a9b1b09fa02341948ead213e66f411c96cd209a5e5473d9380ad9b5b34cee5935936226bc1fd9615326a3c8c4d5902d1d5a561ccc04f23935264d433f8f191e4658544d499351eaa00ec11c867f1e321dec04399a7280e594437196710d2a67647e989a7343e57ca7aadb1b184258d45a7932b26a619fc6dc8c5f19f626c44d783fb298636946b389a716ca4004a739765342e52247aa8d33325260f45f4964b315e611cd168feb3646339cbb088b3241a59f477a8fdb2be630d47e79587219a4b7a791c60333b23c8cd6c4ef59a6636e46a291e13636359c77a96992ff25abc838997f1b8e) (ReplayFast.packedGroup 6 0x26c4d16817d091258d47ce89aea7df685c4d599f5135e0fec24f93ef1f3a49dad99db33134968b6d698b6534ae1dec7868be9136248f44d399352c2a539cd1695f1169e263c52d99330dd21b943718f3113624c0c4d74f319356429c75689a8b5a7180cb0a993511a61dfcd6981d11e6245ec79890e92c2945ee4d4917b135620547a189ae9e636b4cb0a8f31249226a4c9a823922a626acb8a89af0a4664d440a8fd71362122401d88d307f61274c37829327225cbc8ae52498efe64d446989b10b2608e401d9153135620542e789af24925c147f29517010256b482892c4b52b26ac046832935296b4eb0a993511a626c47eb9b1b35a62d3c87489a9055e6af4a978815105220b442f89ab2cf267acaf391c2aa5f43a44d499350efe234c7a189aeb5a7585401d8239326a173c3bf8f3111a626c4d699615326a54bc2e7877f11a626c494a8c5f13626c6c9d69371308e58847568b62a52b26a42c99295224226bcb0b97650c32186c1fd851f1f266714d589aceb5a75c548a989ab102a6b4cc9a88d3102a30d462f89b1363630841579a5d275a51045f493712f6648f4b699a1120724e3c75688a4b5a726a42c989af24923f94d69929aa387470cb6d4f4393620abc1fd849d1e8658f4811862520fd6b4e04093912b5a6b4c96250e9b26a173c3bf88d313626c6c2c99295224226bcb0b92490c32186c1fd9365102a6b3a798cf3121d25852798cf312c2a64d440a89ab2c8a0234d4a9ab9205a26ba798c9a91e623a14b0a50e9b26a43a4a1d80df136226bc1fd90e50f0a317cd8d80bd017e5a9cc9a943b3636431c40a9364a18f26c4c9a9617169e263ca1d88d31fae6c6c8638efb33661f4cd90823927164dc2b53cf932d4e6874a368b4f29424dc4d9b8fb128866b62d0ec9b1135e26ac9199302a94326c44d783fb2942663ab53c9b1326a591440a89ab246613f4b5350e9b26a234c4d881d1135e173ca1d852101be6ac4b0a80bd21d2263c8638efb0fa659c4d0e977521a143a6b0a9935136207444d7852135620fec8749061135660d44d8970520a160d64d883fb1e864b14c1a4f938cfe1a347c9974ab59f6b4cd6788a6a8db186430d946d34be6b3eba59aceb52b26c4d4a99349d0b3a140ea80bd13623f5cc9a88d336364eb49f49601169e186c83f8f43135d58065b19a5717d2122401d823918be3084c23960116f2596491e80c922ba6384d085a9593566a5427e837d35e53cc64d48f3101de26c44d482af33d226bad2ed3ad34b93cc64d882af326a234c4d783fb093a58f479892c529de6c128bdc9b11fae0abcd8d84fd22f53f5e4d79b1b1fae26ac27e89b107f66a84c4f898f249e58541978331011a57448cc589f9fae26acc9a989f1fae26acb8b89b107f664d4abc9ae51352458c3e787cd093a58f4b35589fb42e627ad50cfd713565c5c4d883fb326a1ba40ea81d320a26a84d0b92c5357e55e4c2b5aa19fae26acb8b9935313e50ecd5089a8a58b263ca2192c49faf64d47eb88d3134e66ecd0589a9342e600cd72898f1e8626bac01cfd7113264d4cdd88d3134e600cd0b4fd7b26a22cccdd9a0b135264d440a89af2e2e61bacddd935337626c42449a0b13520abc4d783fb093a3f5cb1e91c8b37726bc3bd9935341626a430189a70bea269411c99a714b666ec4d882af116620541fd849d2c7a406c8a685f5134a08e4cd38603134e296ccdd993523c267c44d89a0b13520abc86d959b028a0704a2489152ca945368a691310eb21a4c97d8145031253cccd752fb9352127424482af25f651240e099aeacab5954b9c59bb935e64d4cdd9a0b135226c4bb988d3203e17d44d289a7007608e444d8489102a0fec24e9707028a3acca248ec33089407ec9a9a0b135226c424482af203e1a348e4898f28ae26ba8e4c8b3102a47243e6951aa03f26c4157901f135d5dcec9a8815116645343e69a0b13525dcc344959130de26babb9d935341626a440a93ad116645343e697730c0656444d3877b0cda1ac489c9935341626a44d882af33d226babb9d935102a22ccd0589a930de26bacddd935135e5854cdd88d3326a682c4d489b1134e5bd424e8489055e5dcc0bf94852eca0b44b5659bbb26a682c4d489b1135e585411c849d07f6122415788b3102a61bcbb98603334e062c4d394f32f8266bab2ad1e10ede5952b3ad6751362269c24482af326a2054d8d84f907e266ecd18914f135e1274a1797052eb26102b3ac9b1134e3ab44d89675134e5d944d889a72e9264d440a96f5135e5c14c8b8ec91f3e5dfab3ac9a72e9264d440a9b1b047207448f08307061a453cb3a9197237a5474c0f953b2cb53b26d8d81d12a7626c4b7a916b2e9200ec24482af102a08e424e97052eb26c14764921d334e56acc815841b60a3b4c90e55f197d2317cd8d8c21308e63445a7991b2c6a2f5abbfc1d12eca45acbbf51bd9362269cba49935237a5854af8915530823d0c4d751bdb26a26c44d39749237a45fccce830713621224157961523f23b6410a821b060e39842fa89b12e9267bc24482af326a2054a0f95ed092e66c47649a0532ee3f5acced615060e5d2424482af102a6c6c11c951d23f26674a138ed91dca5f1a8dec9b1134e5d248bf9935102a47848de9b1b33de122415781d1134a628401d82392a3a48241da99a3060e47e4a138ed91dca)))) (q (q (ReplayFast.packedGroup 6 0x26c44d783fb29ce5894157849d328e26c47eb849d055e00ecd8d8239091256c41fd9935102a180c469898f20fe39e48b29391343e457437480811d664d5cbac84b725b158967eb803b047226c4ad89935102a539c301877f11a626a4b129279131e41fca028e792b5a687c04096712d3549e64d884892b6226bc1fd92790302663ab12c9b12c4a4142a73cc5f29ce6c9c82e8fb3329e5cccd8d8fd7342e26ac6999ad319ce30845f48fdd16ca695ca449929341257dcb63993524423e3411c89b123c2359c4d78db9293a26c41fd8e5f1cba64d440a8fd70076122446782af093a5d0481c915d260e49f4926877b2c59527667d949d31b24984b4c8fd12b0a5b84c4a976530962f5c3bd867f27263124625947f239e089ca93935520e265fcbfc8da51f8e6cdca89898f0a76071c78c95ed3515539eca7973336363f5cd0b89ab1a666b4c6738c2117d23f745b29a57291264a4d0495f72d8e64d49108f8d102a00ec4d88489119e539cc50923d365651fca9b96d322325b94c369909186a26bc3bd98d51f7233ec15797412072457429d938f076a4934c1b93c50cda4bc43f298429f7326c41fd8db91f726b4c7eb8ce7363630845f48fdd16ca695ca44992934126ccc5a78d6735fa4984b4c8fd10a3e0a2cac294ad2dc22f5c9d2523db29e5cccd8d8fd7342e26ac6999ad319ce30845f48fdd16ca695ca449929341257dcb63993524423e3440a803b047226c44678b4f29ce359c91e8bd72b6261fcd8d8fd7136248f4ad88bd7329e5cccd0b89ab35a6339c6108be91fba2d94d2b9489325257dcb639935102a00ec11c8489119e3fb4c508d672cea26bc1fd8521281e6c6c11c84f902963d14d8a540f9b725d94a079051131e14ec73c985f309655f4cc595d709de086c2269082b0ff30d4c3f936d23be4984b4c8fd11b725614b708f2f19f65bd47568d6724c25a647e88e792a924d54838976532fe5fe483e8da49cf3021ccd39a1f114948f69c989af2e666c6c7eb9a171a666b4c6738c2117d23f745b29a57291264a4d0495f72d8e64d44d592211f1a359c8ef92612d323f444d8867f247a653cd9983fb1cf230d43bd98af31ca36e4bb2975119f60abc24e8ead360a3c64b258fb11e795d4628f89b107f66b4c7eb8ce723be6284c9a91e11ace5614b7098952ea254e49aa8e6320e265fcbfc8da509f23f1ca89916d366e3ad40de8ec10a764044b248379210539e6b999a171356653cb3a8e78a7276c6c91e9733342e30845f489ab329e6ccc9b698e5186a59d473cc9b103a264d44d797050a42685c4d5881507f619fc4679765281e263c78c964b1cf24e4cbfb9a151e3a561c966594fb29e2f5c91e8fd717d25ccc6739ad3363630847ee8b6534ae5224c948fed1352489467e949d1d3657dcb639349342e359c69998d924c25a647e8990530c626ac4d88489055e6ccc5a798a12cea30d4c72958326da5b4c8e79a7b30da53cc0c58e750a7649d2d3dda7b135d653e7eb8be92e66339cd699b1b18423f745b29a57291264a47f689a9244a33f4a4e8e9b2bee5b1c9a49a171ace34ccc6c92612d323f44c82986313562d3ca73984b329e522cb3a8c3531aa6372c82cd3335a63f5c6738cfd293a26a491299051ace5b7c6dc9584a6934d2487e573393625ccc9b289a92dea516cbb289b12e664d944d496f522d6426cd8d85f5007608e42449935116e26bc24e8ee32e825d9cd82903d2dfe3a7cacd86e926ae3acc25b94f8a8b76c6c4d5967928b54d9684d993526ca2054921976513624b144d7536593623f5cc9a9b1b13564d9427e808d076e27b4a0f99d32739426ed8d89b1326a458c15782b3056a26a484d89ab28b70edca2d5733b63626c42fa993502064d94b999163055e61844d45733b636040c9b288b7326a20544d885f52e664544d8d810326ca26c4c9a85f50eda5bb4b1a8f1f0dc6429c75689a8a2a34544a219243135226bc147983b093a5c6cb3d94c4a2a326c4ad891513636040c9b289b10bea64d4d02967b13525bd4cff5151935e26c41fd976522a15cce4d8803b04725ccc05f80bd22d65a947eb89b1284a509c01d9b1b04725ccc05f848905d2657c0819365116e64d440a85f531423ec47699443248626a43bd96ed27fa3ac43aa89af0c3e60ecd89915b0a76465cd2d56a5a5325a94ad8898f2c69657ed8d80871cca398c7eb803b047226c41db995f35de0accd225ad3b26a4784d8d8c2135a6269c5b29a2d17ae6ae480e911b1356205477c911918be5eccc8d961513626b4c4d38ef927da48449cf96251f45646e5f4991b31a24154a45946f242608e4a288b4f116e3cacb6b9909232e5c92909c9a5169a484cc234ef9a23626acd698b65345a2f5c80e9b1b1362269c7eb8489326a308461a944118be3be4bd996152fbe646ca9b803b17d245e40be92e3035a66c4d0294db135d66c64d482af3361446ed698b65345a2f5c80e9b1b22362fa4c8d93ef35a62d94d168bd722362fa4c8d89a736363f5cd0b84fd203a6ae44d88c211e6a317cc68905528de55f49098271308e2d34caf92b71ed94fbe61a8c5f1df1446ed169ad3363626c40be89a7342e1224d5c99352c2a26bc11c83b732be4e7c88d93ef1f3a40fc40a9211248669ec8b953efb5a6269c4d89b1b076e4e7cb3c945ab45b6b4c4d389b1326a1224d16817d27de) (q (ReplayFast.packedGroup 6 0x66b47d6991d2a665b2c8a0860335ce57bacd6c9a724b2585404083e9029608e424091eb335a5d8c8cb92aab35b585405e99aca5574aac82c9256a28326bc4d889a9055e58544d883e9090254cc92c96cb210a647482c9257232e4504c339adb28ce51e4cf0877b1352127467e8d6717d230847ee9aab2ee242347a3912518be4c14a448b4f366664a499889a716ca4134aab948d252234cc7349761269e49849c1829307963b4461a9583358d619ea99905930cd54cea999614b3c35854c8e89b120b24214cf089ad318649648af9acb30925e1c4d5808d076e26bc9e498ef33c226b4911991d210a4164c6191f530924fcc92c89ab2cda685c4d358efb1de56c49ea919f091200ec11c817d2a4205140f7919725961414285917925c659848359aef27324c5c0dc89a71f56659c7d189a9012e235c2c792ef25c23c4ca065223a10a488acf0c9af33c264d44d8925921665854d3a8c211dbe30d4c8e9491326a5b2c4d893b133ea26a49218b4f25d24004a20932b26a6522492c96b3210a41648cd9317135e495c8cb847f134e44d48b190c31cc236e48188d671b4e61b47d3906901364ce487d92e51fc222cc673924b1dd943be6dc8da719f626a46a28d331cd23bb48778ce72d7a4d3aa48d6151362421482c991d292254c49a69015339a458cb6a82af25ee269c4d495870bea3da44d7939104725dbace6d9e1135d3b7e8429615323a26c476f89af339a561c2fa86030c12181c4d3939f2b1650ec0e791832d564accb0a89b1339a180c4d3939f135e562ca1d93c923054ace4d592eb135a3dac23f826d209a4accc528fe4a56707740ef92b2ab17585430189a713626b2cb65958b32ea26ac7d79b16a8776474a1d96152e5226bc0b099cd0c06269c12494ed13623b7c1f48603134e561c4d88f3b290201147f7543b935a50ecc6159cdac2a08e4b0a99cd135226bc4d8991d261a26acd6a93c923064e7c4d388d735265bf491f5ad5ac2a4c344d583b7011a6b544d69729339a26a44d781611dbe647484b9059318661248fa91552c2a26c4c8e803727aa488c8935155a2aa4f441095097935e64744d890972c2a64744d882492e124f5c4d3868d047a1d24532848900764b8c0d496cf2a0258ec73296d125d248fca09563bac2a5c24c8e93d70e9209244d389b114ca1224d3a868d00764b8c0d496cf2a0258ec11e96c331de092cd2893ab03ee6c44c619813359626acac6850b33ca4cb2986dad524b226b2d6ad615339a26a44d8991d08fe4ec4d6a930d2f5a5b2cad69793006e585472f96cb323a26c4ad49243203262ec90d5793ac2a5eb4c8e99cd13525b2cad6930d34ea26bc4d883e91dbe3ffc4599793323a5b2cce689a91362490c4d79a93134e416492c92292edd5e4ea1d97932453465c92b57adaa665852986d615323a69d44d799cd13523b7c9869615076e5eb4b6589aaa61b4c340188037019648a4a9989b107d226c4c8e89a92d963ffc4599a93134e058424f9088a61b5854c8e93b113624c34ce689a92a665b2c7ff88b32df24a64c0c89a6ae5314a44d759cdac2a26bc76f89b1339a63bc9ea81451f4e5ca4294990aae53585476f9a7513626734ad889af2c760abc244817d2e5226ac1db98ef028a4f547d38087047200eccd39a5507fa6bbc4d39129323a4f3cd2891833526013cb67923eb39b585491199cca24f269c89392089dbf26bcbc389b1093e058473096150a523b7ccf19317076e68dc4d55787ac2a5b2cbc396d0b3c75854c8e8edf33c64c5cd1b9255232e60e49578eeb1dba4a22730ce651cc226b41399218ada36b2cb6596d0a12f6b549ea4f699ed2425acb8cf6932e16c467b49b10a20b3da488252599ed24962abbcf692aed4e667b49398b5cf3da4d73555f9ed2557ab7ecf692df941667b49058a4473da491156d59ed25b52c61cf69318550ee7b49058ae533da4b945ad19ed26b42d1bcf69346d642e7b4990ab5273da4d4955019ed25402b84cf692e11457e7b4915ea5d73da497550199ed24062a98cf692a614aae7b492aaa4cb3da493258399ed260e2c09cf693025562e7b4958ab5973da4d65519b9ed2466a7e6cf691f99693e7b49a4ea3eb3da48fa52f79ed24bdaa48cf69292161267b49848a10b3da484256cb9ed25b2ac8ecf693239495e7b49256a4ab3da492a5935aa6658527b4cf69134e64d4301943b13625854c509641135e0fecbe08293093a3da44d38603055e64d446999b727d244e4d1e8fe3223a0f241b983852fa2021c08f92e0ac8326a47b489a70b2664d446996409ed33da428f89ae9ed33da4b3c8e9f246626c4a7399352c2a19fc9cf976522d620541c08387070643544c789af30323c64145829133564c8495899589ed3539c4d896151ed24844cd552339d3e59e4a7389b133ea26a274fd679136226ac27e83291d3e539c91989b09d3f269474f92db135d48ce9cf9233352959e6b0a94e713624e7cbb295b124223e8aa73d61529ce59e44d489b12dea516ab3cd4e7352a59e44d8993503a64a64ce954e7a9ce1dfc4d896250cfe651cbb29a6106666cdaca3d94729ce5894c9a88151352263cc0c5947ac4a19fc4d889af07f664d4a73877f055e1274ca3898f21be57ecd3f86031ebe19bc8c65a7f8a3e0a4cd3f9a43079667a4d6380ef2e29651e4d789b1093a0abc1fd9946ac4b) (ReplayFast.packedGroup 4 0x4bac0a5848107d247ac11c99a72afa6174d8193392e2e66b4ac3950f2186359c72a95912c2a62eca9992652d9664744d8914111663ffcb8b99ad047267848c786090c0e4bacba288d535a2269c4d78faf1f463dacd489a1f232e5fb49ec953f1f0a3d74b378ff4ab2356447d893f91f46505cb8290fb186a317c78690eeb05b60b4a01944927f245bca5d81c91f625fb47fa8f5d2b2162eeb0a89b1135e0fa48a082392a665b2cc8e918f007666b4c5d991d2a665b2c8a09243169e67845f49b332b3a180c3bf952b1df62f5c3e99a4f280d62eec5d89af2a665b2cc8e89b12abe397c7319059210a4964d159256b177269c301877f0b2662eca958efb1ffe66cc3e99a4f2e765be43ae9403360a1a4cd56555fac2a08e48c7991d2abe5854ad58da719ce57dcc338c2133c22fa47ee991d2a665b2c4d8914124862d3c7b19489343e021c730957d30ba6c0cb63904d342e34cccd6803b135e430c6dc8d670c0e64949c890511f5e394cad8817f2fee3da4bb38f0d1dd941464d895332d9664748a092431cc21824ad599ad20a25cd47d18fb13522693c8cb905924ad56ae92c95329cc326bca9989b124b23982d0fd615007626c44d783e9323a54ccb6591410472687c7ff95ab334e45b47d392592cc566b64d7991d2a665b2c4d891412486))) (q (ReplayFast.packedGroup 3 0x647482c9259318626acc2491f527fa4b2c842991d2b494b2eabb92cb1f9965c68429533135a6474cb852cbac2a416493992cb2e055b2e8429533135a6474b6586890d163f3482c98c2ad975b2c4d39085323a4c12b65c9a9136226bc24e82af2d964214a9989ad323a41648af910531866b2c1e597bb232165c6ad29970ad9754cc4d69259135554ce8429615136208e4c8e95332d96450492189af31766b444d388b31ffe561c304860725d666b416282c71e6652eacd6d9e1029666b48c7877b305a5854cf08be930ce3084cae8fdd323a54ccb6589b12282490c5a78f63291262ecd689b33135e22cc7ff86090c0e) (q (ReplayFast.packedGroup 1 0x647492c905931866124cf091f527fa65c411c877b2d9626c49cc95771f9a465c88392730cda053438b8f4d1fea4e1490a9448a4b365c48429533135a) (ReplayFast.packedGroup 0 0xc8e90852b4a5854a9989ad210a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44008000000088080000000000000000000048020000420200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44008000000088080000000000000000000048020000420200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44008000000088080000000000000000000048020000420200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 58, 77, 87, 90, 175, 183, 187, 219, 230, 234] 0x44008000000088080000000000000000000048020000420200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
