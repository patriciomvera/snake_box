import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x149e8c288)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x1aa15429815) (leaf 0x2023fc6f8bf))) (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1be3646b897)) (.fork (leaf 0x18624c41803) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2b7)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xda1ac3182b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2744681d) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x14c868)) (leaf 0x1ee2e45b897)) (.fork (leaf 0xfa1742a81d) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1da334658c5)) (.fork (leaf 0x102175) (leaf 0xce595242))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1576a7290)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xf21642b855) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1be3746d8d3)) (.fork (leaf 0x13e2444788b) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfe1bc3384f) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da3946686d)) (.fork (leaf 0x1c22844f89d) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x176ee62a2)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1c61cc35863) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61cc3583b) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17a2b45288d) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 43 7 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [41, 10, 106] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩⟩,⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(start h 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 47 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14f69752c)) (leaf 0x1822c457831)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x5d03a))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1962ac45883) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xe21b43582d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1d239c64869)) (.fork (leaf 0x1be27c4b88f) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x14e86c)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x117197) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba3344684d)) (.fork (leaf 0x1ee1dc33857) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22c454889) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x15deb4566)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1b61742d84b) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a22c448889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ae31c61847)) (.fork (leaf 0x1e61dc39863) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f63d479873)) (.fork (leaf 0x14e29451883) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x15587a)) (leaf 0x1822f45d89d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e636c69893)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1622bc5382f) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 45 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(filled h 28 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 49 5 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14ce9228a)) (leaf 0x1822c4578ad)) (.fork (leaf 0x1aa1d42c855) (leaf 0x85))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be35c63857)) (.fork (leaf 0x11e23445883) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x165ec4586)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xbe16c2b84f) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1da374688cd)) (.fork (leaf 0xfe1dc39837) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x15aeae292)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b21642b819) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1be36c698cb)) (.fork (leaf 0x14224447889) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ca334648c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1822844f821) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x153876)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x17627c4d893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e6354698c3)) (.fork (leaf 0x102a03) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1181f7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 44 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 42 [44, 58, 106] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(prev h 51 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 48 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 58 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x15369f28e)) (leaf 0x1622b448831)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744888d) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x19631461883)) (.fork (leaf 0xe21bc3384f) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1d239464869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x16fed829e)) (leaf 0x1722d454839)) (.fork (leaf 0xe61ac33863) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722844c889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762b45588b) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x160eba296)) (leaf 0x3d05e0b51642904a034)) (.fork (leaf 0xfa1742d855) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x13a2644a893) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b234464889)) (.fork (leaf 0x1e61cc31853) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x188f0a2ac)) (leaf 0x1822f45a89d)) (.fork (leaf 0x1d21a433829) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239c53867)) (.fork (leaf 0x17a2844e895) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2022043e841) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(inc h 46 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 54 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 50 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(inc h 61 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14be9028a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xea1642a845) (leaf 0x2023fc70881))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3646b897)) (.fork (leaf 0x19224444809) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2bf)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xf61bc3584b) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x164ec2582)) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc217c2d81f) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ba36c6685d)) (.fork (leaf 0x13e2644b893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1da3346584d)) (.fork (leaf 0xf21dc33857) (leaf 0x122894))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13f8ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1596ab292)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b21842c857) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15e27c4780f) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021c437831) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e23bc738af)) (.fork (leaf 0x14227c4c821) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x152874)) (leaf 0x1f62ec5983b)) (.fork (leaf 0xee1a433863) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1d2394718a5)) (.fork (leaf 0x1b62744d88b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61ac2d83b) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x140e7a284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 44 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 42 [44, 34, 58] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(start h 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 51 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 48 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x14785e)) (leaf 0x1822c4568a9)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x73066))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1b235c6a859)) (.fork (leaf 0x15a2744688b) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x2023045e8b1)) (.fork (leaf 0xfa1b42682d) (leaf 0xb8569236))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23a472869)) (.fork (leaf 0x1be27c4781f) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x16ced229c)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1021842f859) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b22644b889) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021e434839) (leaf 0x124898))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x15eeb656a)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f636c4d85b)) (.fork (leaf 0x16625449883) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1d232463889)) (.fork (leaf 0xf61cc29833) (leaf 0xc8589310))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1c62ac51883) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x185703604)) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xf21a433849) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1ba2744d895) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea3646a895)) (.fork (leaf 0x2022043f861) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1de2c45782f) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 50 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 49 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 60 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x14685c)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1aa1742a815) (leaf 0x4f01e))) (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ee35c63857)) (.fork (leaf 0x13623c45883) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xb4561234))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x168eca29a)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xbe16c2781f) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba3346284d)) (.fork (leaf 0xfe1dc33857) (leaf 0x123896))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622a452889) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15ceb2294)) (leaf 0x1722d459895)) (.fork (leaf 0xf21642a849) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f636c698cb)) (.fork (leaf 0x16224446889) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e61d439833) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1422744c821) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x154878)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b635c69893)) (.fork (leaf 0x1021f43a86d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1de2c4578ab) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(filled h 14 (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 52 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 49 3 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 59 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1488e0)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235464859)) (.fork (leaf 0x19a2744680d) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c631c61883)) (.fork (leaf 0xfe1bc3584f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x172ede2a0)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xe619c31843) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ce39471863)) (.fork (leaf 0x13e2744d893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1c234466851)) (.fork (leaf 0xfe1ec3983b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc5582b) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x161ebc296)) (leaf 0x2f05c0b51642904a034)) (.fork (leaf 0x1ba1742d81d) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2744a893) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21d439855) (leaf 0x121812))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x18c7112ae)) (leaf 0x17a2d45683d)) (.fork (leaf 0xf61bc3686b) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee39c63867)) (.fork (leaf 0x17a2844e81d) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x12622c41803) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2bc5388f) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 55 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 50 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 62 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x14585a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0xea1742c855) (leaf 0x2023fc7e881))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b235c63897)) (.fork (leaf 0x13224444809) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2bb)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xf61b43582b) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x10813f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1646c1580)) (leaf 0x16e29c4b837)) (.fork (leaf 0xfa1742681d) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16a2744a815) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x19a32c6284d)) (.fork (leaf 0xf21dc39857) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16e2bc548a7) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x149862)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b21642b855) (leaf 0x19222424809))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba36c698cb)) (.fork (leaf 0x15e27c4888f) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1aa324628c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844f899) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1776e72a2)) (leaf 0x1762cc5583b)) (.fork (leaf 0x101163) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1b62744d893) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61cc2d83b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 44 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 46, 58] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(start h 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 51 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x15069928c)) (leaf 0x1622bc48831)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x6a054))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15a2444688b) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xfa1b43582d) (leaf 0x11b806))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23a4728c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x16bed029c)) (leaf 0x1822e45b899)) (.fork (leaf 0xfe17c2781f) (leaf 0x20238440861))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1181df)) (.fork (leaf 0x1422644b889) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021e43a859) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x15e6b5568)) (leaf 0x1722d452895)) (.fork (leaf 0x1b61ec2d853) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1f636c6585b)) (.fork (leaf 0x12e25449883) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1a232463889)) (.fork (leaf 0x1e61dc39833) (leaf 0xc758730c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63dc798e3)) (.fork (leaf 0x16629451883) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x184f022aa)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe21a433829) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1422744d895) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1aa34c62895)) (.fork (leaf 0x2022043f87d) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1de2c45788f) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 45 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(prev h 49 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x14d69328a)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1aa1742a845) (leaf 0x87))) (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee37c6b857)) (.fork (leaf 0x15623445883) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1be2844f897) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1686c929a)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xbe16c2b81f) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3746689d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1da3446684d)) (.fork (leaf 0xee1cc33837) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x14a864)) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21642a819) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1be36c6585b)) (.fork (leaf 0x1a224447889) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca354668c5)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844e899) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x17def42a6)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d2394628a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b635c698c3)) (.fork (leaf 0x10c17b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x2023e47b8d9)) (.fork (leaf 0x17e2c4578ab) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 44 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 42 [46, 34, 106] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(inc h 52 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 58 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1546a128e)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x19631c61883)) (.fork (leaf 0xde1ac3384f) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x150870)) (leaf 0x1722d44c839)) (.fork (leaf 0xd619c31823) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b22e44c889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1a233464851)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12581a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762bc558a3) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1616bb296)) (leaf 0x3d05e0b816a2c84a034)) (.fork (leaf 0xba16c2681d) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1aa2644a893) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d236464889)) (.fork (leaf 0x1e61cc29833) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1578fe)) (leaf 0x17a2d45689d)) (.fork (leaf 0x102169) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1422744a81d) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x20220438841) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x110a1f)) (.fork (leaf 0x1de2bc5582f) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 46 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 50 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x14c69128a)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1aa1642a845) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x19226444809) (leaf 0x129822)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf61ac3184b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1656c3584)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xc217c2b81f) (leaf 0x20230440841))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1c23746689d)) (.fork (leaf 0x16e27c4c897) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe1dc39867) (leaf 0xd159b244))) (.fork (.fork (leaf 0xda14426845) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x159eac556)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xf21642b819) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x107131) (leaf 0x1f63746d89b)) (.fork (leaf 0x11018f) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ca354628c3)) (.fork (leaf 0x1021c434851) (leaf 0x11e88c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de39c5786f)) (.fork (leaf 0x1c22844f891) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x17a6ed2a4)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xd219c23827) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1762744d81b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b635469893)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12689c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 44 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 51 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 48 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 57 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x15269d28e)) (leaf 0x1822c456891)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44688b) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21bc3584f) (leaf 0xb956b236))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x14f8ee)) (leaf 0x1822e45a839)) (.fork (leaf 0x1021842c821) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x2023846f8a1)) (.fork (leaf 0x1722644a889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15e2b45582b) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14b8e6)) (leaf 0x1ea2f45a8a5)) (.fork (leaf 0xc21742d855) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1a625c49883) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b232462889)) (.fork (leaf 0x1e61ec39833) (leaf 0x120890))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1568fc)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d21e434867) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3a473867)) (.fork (leaf 0x17a2744d81d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ba3544a855)) (.fork (leaf 0x2022043e879) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2ac5388f) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 46 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14ee9628c)) (leaf 0x1622bc54831)) (.fork (leaf 0x1aa15422815) (leaf 0x5a034))) (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ee35c4b857)) (.fork (leaf 0x15626c45883) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb5563234))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1696cb29a)) (leaf 0x1722dc5a899)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1da3746688d)) (.fork (leaf 0xfe1dc2b837) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x15d6b3564)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1b617c2e85b) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1b634c6585b)) (.fork (leaf 0x16228448889) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1c22844e891) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1816fb2a8)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e635c69893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17e2c4578a7) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 45 3 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(filled h 25 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(inc h 52 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(prev h 49 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 59 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1566a5290)) (leaf 0x1762d4598a3)) (.fork (leaf 0xc21642b855) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23646a859)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1c632c61883)) (.fork (leaf 0xde1ac2782f) (leaf 0x11d80a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14227c4e891) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x173ee02a0)) (leaf 0x17a2ec5583b)) (.fork (leaf 0xe61ac31843) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e6394718a3)) (.fork (leaf 0x17627c4e89b) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e234466851)) (.fork (leaf 0xfe1ec3583b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x15a2ac4682d) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1626bd296)) (leaf 0x1722dc53897)) (.fork (leaf 0xfa1742a84d) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c23746d89d)) (.fork (leaf 0x16a2744c895) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1a2334658c5)) (.fork (leaf 0x1ea1d439855) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x2b3)) (leaf 0x17a2d44e83d)) (.fork (leaf 0xf61b435863) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17a2744a81d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x18622c41803) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x2023fc7d8df)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 47 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 50 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(start h 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x149e8c516)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0xba1642a845) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1be3646b857)) (.fork (leaf 0x18628c41803) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2b9)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf61b43584b) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x14c8e8)) (leaf 0x1ee2e45b837)) (.fork (leaf 0x1ba1742a81d) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21dc39867) (leaf 0xced96242))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x157ea8290)) (leaf 0x1762d459833)) (.fork (leaf 0xb215c2a819) (leaf 0x15222414809))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1f637c6e8db)) (.fork (leaf 0x15e2444788b) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x19a324628c3)) (.fork (leaf 0xde19c2782f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c4e821) (leaf 0x125e44486))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x176ee65ca)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e639c718a3)) (.fork (leaf 0x1762744d893) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ae354698c3)) (.fork (leaf 0x1f61ec3986b) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1da2b44682d) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 43 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 46, 34] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(start h 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 47 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14fe9828c)) (leaf 0x1e22c457891)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x6704e))) (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xfa1b43584d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c54869)) (.fork (leaf 0x13e25c4781f) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x14e8ec)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x13225c4a889) (leaf 0x132834)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1da3344684d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1d22e454889) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x15e6b5294)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f636c6589b)) (.fork (leaf 0x340580a012223846010) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x19231c62889)) (.fork (leaf 0x1e61dc39853) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15629451883) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1558fa)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe21a433849) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e636c69853)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12789e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17e2c45782f) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 45 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 49 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14ce92522)) (leaf 0x1622bc56891)) (.fork (leaf 0x1aa1642a815) (leaf 0x7))) (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ee37c6b897)) (.fork (leaf 0x13623445883) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4d897) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x14d8ea)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xfe17c2d857) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ba3546685d)) (.fork (leaf 0x16e27c4b893) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1da3446688d)) (.fork (leaf 0xee1cc33857) (leaf 0xd259d338))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16e2bc53827) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x15b6af292)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21642a849) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x16224447889) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ca354648c5)) (.fork (leaf 0x1e61dc3a873) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1c22844f821) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1538f6)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1ce19c31827) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1b627c4d893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e635469893)) (.fork (leaf 0x104a07) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1622bc558a7) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 44 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 52 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 48 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x153ea028e)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19a2b44888d) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1a631461883)) (.fork (leaf 0xfe1bc35867) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x102145) (leaf 0x1d239454869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1706d929e)) (leaf 0x1f22e45a899)) (.fork (leaf 0xd619c31843) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b22844c889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1ec3585b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762b45582b) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x160eba572)) (leaf 0x3d05c0b51642904a034)) (.fork (leaf 0xba16c2a81d) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x16a2644a893) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d234464889)) (.fork (leaf 0x1e61cc31833) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x15787e)) (leaf 0x1822f45689d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1ba2844e895) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x2022043c841) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f636c5d87b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x147e88288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 46 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(inc h 54 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 50 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(pinD h 62 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14be9051e)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xb215422815) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3646b857)) (.fork (leaf 0x15226444809) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x63e)) (leaf 0x1822fc5789f)) (.fork (leaf 0xf61bc3582b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1656c3298)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc217c2b84f) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16e2644b893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x19a32c4684d)) (.fork (leaf 0xf21dc2b837) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x159eac292)) (leaf 0x1762dc59893)) (.fork (leaf 0x1b21642b849) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x104131) (leaf 0x1ba36c6585b)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021c436869) (leaf 0x11e80c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1822844f891) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1528f4)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xee1a433827) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12681c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 44 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(finish h)⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 51 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 48 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1478de)) (leaf 0x1622b454831)) (.fork (leaf 0xbe15c23817) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2744688b) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x2023045e8a1)) (.fork (leaf 0xe21bc35867) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x14f86e)) (leaf 0x1822e45a899)) (.fork (leaf 0x1021842e851) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023846f8d1)) (.fork (leaf 0x1422644a889) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021e42c839) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3945a875)) (.fork (leaf 0x15e2b45588b) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14b866)) (leaf 0x17a2d452895)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1a625449883) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1a232462889)) (.fork (leaf 0x1e61ec39853) (leaf 0x120810))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x15687c)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xf21a433829) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x17a2744d88d) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1b23544a855)) (.fork (leaf 0x2022043f841) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e2bc558a7) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 43 [47, 35, 11] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1468dc)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1aa1d42a845) (leaf 0x5602c))) (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15623c45883) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x17e2dc5789f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1be2844f81f) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x168eca592)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xfe17c2d81f) (leaf 0xf61ac2d84b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16e27c4b817) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x19a3144684d)) (.fork (leaf 0xfe1dc33837) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722a452889) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x15d6b3294)) (leaf 0x17a2d4598a5)) (.fork (leaf 0x1b21642a849) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1b634c6589b)) (.fork (leaf 0x1a224446889) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ce324638c3)) (.fork (leaf 0xf61dc39833) (leaf 0x11f80e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1822844e891) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1548f8)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x398370680ce18823026) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17627c4d81b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021f43685d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xae15429843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1622bc5582f) (leaf 0x1438d6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 42 [34, 58, 106] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(prev h 52 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 49 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 59 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x155ea4290)) (leaf 0x16e2d459833)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23646a899)) (.fork (leaf 0x19a2b44680d) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1a632c61883)) (.fork (leaf 0xfe1bc3582f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14227c4e899) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1736df2a0)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xe619c31823) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e6394718c3)) (.fork (leaf 0x13e2744d88b) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e234466891)) (.fork (leaf 0xfe1ec3585b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17a2b45588d) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x161ebc576)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xc21742a81d) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1d439855) (leaf 0x121892))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x18ff1862e)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xde1b43584b) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee39c53867)) (.fork (leaf 0x13a2544681d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x14622c41803) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x15e29c4782f) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 47 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 50 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 63 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x14b68f28a)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0xba1642a815) (leaf 0x2023fc78881))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1b235c63857)) (.fork (leaf 0x15224444809) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x2bd)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xde1ac3182b) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x117e2844e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x164ec2298)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xc217c2d857) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1da3346588d)) (.fork (leaf 0xf21dc39837) (leaf 0x122814))) (.fork (.fork (leaf 0x10114b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1498e2)) (leaf 0x1e62d459893)) (.fork (leaf 0xc21642b819) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f63746d8d3)) (.fork (leaf 0x15e27c4788b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ca324628c3)) (.fork (leaf 0x108a0f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844f899) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1776e75cc)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x103163) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1d2394718c5)) (.fork (leaf 0x1762744d88b) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ae35469893)) (.fork (leaf 0x1f61ec3983b) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 44 3 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(up h 42 [44, 46, 10] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(start h 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 51 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x150e9a28c)) (leaf 0x1e22c457831)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x72064))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1b235c6a899)) (.fork (leaf 0x19a2444688b) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x118a2f)) (.fork (leaf 0xda1ac2682d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x16c6d129c)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x10aa13) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1722644b889) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021e434859) (leaf 0x124818))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x15eeb6294)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0x1b616c2981b) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b632c4d85b)) (.fork (leaf 0x13625449883) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b232463889)) (.fork (leaf 0x1e61ec39863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1c629451883) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1857032aa)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1d21c434867) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x17a2744d895) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1b235462895)) (.fork (leaf 0x2022043f879) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622bc4782f) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 45 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 49 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x14d693524)) (leaf 0x1622bc56831)) (.fork (leaf 0x1aa1d42e855) (leaf 0x4e01c))) (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be35c4b857)) (.fork (leaf 0x19623445883) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11a804))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1be2844f88f) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1686c9590)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xfe17c2d84f) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba3346288d)) (.fork (leaf 0xee1cc2b837) (leaf 0x123816))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1d22a453889) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x14a8e4)) (leaf 0x1722d4598a5)) (.fork (leaf 0x1b21842c855) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14224446889) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ca33462845)) (.fork (leaf 0x1e61d439863) (leaf 0xc4581300))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e899) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x17e6f52a6)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x17a1041e82d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b627c4d88b) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1021f43d875) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1622bc5588f) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 44 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 42 [46, 58, 106] (by decide)),(filled h 13 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 52 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 58 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 94] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x148860)) (leaf 0x16e2d459893)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11620c05803))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1c23646a859)) (.fork (leaf 0x15a2744680d) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1a631c61883)) (.fork (leaf 0xde1ac3382f) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23b4728ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1508f0)) (leaf 0x1f22e45a839)) (.fork (leaf 0x1c61ac33863) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ce394718a3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c234466891)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12589a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762bc5588b) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1616bb574)) (leaf 0x3d05e0b816a2c852034)) (.fork (leaf 0xfa1742d81d) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16a2744a893) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x18bf102ae)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xde1b435863) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee39c638a7)) (.fork (leaf 0x17a2844e88d) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x20220430841) (leaf 0x128820))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17e2bc5382f) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 50 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 62 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x14c691520)) (leaf 0x1622bc568a9)) (.fork (leaf 0xea1642a815) (leaf 0x5))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c63897)) (.fork (leaf 0x1922a444809) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf61ac2582b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1d239c728c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x165ec4298)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xc217c2781f) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a23346284d)) (.fork (leaf 0xfe1dc39857) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x15a6ad292)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b21e42c857) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63746d85b)) (.fork (leaf 0x12223c46889) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1aa334648c5)) (.fork (leaf 0x1021c434831) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c48821) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x17aeee2a4)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1b62744d81b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1b635469853)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 44 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 42 [44, 58, 10] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 51 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 48 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 57 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x152e9e28e)) (leaf 0x1e22c456891)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1f23646b899)) (.fork (leaf 0x15a2744888d) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x18e31461883)) (.fork (leaf 0xe21bc3582f) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1f23a472869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x16f6d729e)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x2023846c8d1)) (.fork (leaf 0x1b22644a889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1ec3986b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1606b9296)) (leaf 0x3d05e0b816a2904a034)) (.fork (leaf 0xba16c2a84d) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1d232462889)) (.fork (leaf 0xe618c29833) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1887092ac)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x1d21a433849) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1d239c638a7)) (.fork (leaf 0x1422744a88d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1aa3144a855)) (.fork (leaf 0x2022043e861) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2ac5382f) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 46 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 50 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 61 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14f69728c)) (leaf 0x1822c457891)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x5b036))) (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19626c45883) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x17e2dc5783f)) (.fork (leaf 0xe21b43584d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23a473869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1696cb594)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe15c2781f) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1be36c6b89f)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1da3746684d)) (.fork (leaf 0xee19c2b837) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1722c454889) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x15deb4294)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1b61742d853) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1f636c6985b)) (.fork (leaf 0x1a228448889) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ce35c638c3)) (.fork (leaf 0xee1cc31833) (leaf 0xc658523e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227448821) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x181efc2a8)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021fc3d86f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xae15429813) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622bc5388f) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 45 4 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 52 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 49 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x156ea6290)) (leaf 0x1762d459893)) (.fork (leaf 0xb215c2a849) (leaf 0x12222408809))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1b23544c859)) (.fork (leaf 0x10f18d) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1c634c61883)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da394668ad)) (.fork (leaf 0x1822844f89d) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x151872)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xe61ac31823) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e639471863)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1a233448851)) (.fork (leaf 0xf61cc3585b) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1da2f4588ad) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1626bd578)) (leaf 0x1ee2e45b8a7)) (.fork (leaf 0xba1542681d) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1da344668cb)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1e638c59873)) (.fork (leaf 0x1ca2d452825) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2b5)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xda1ac3184b) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2744681d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x14624c41803) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 47 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(prev h 50 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(start h 2 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x331c39742a5977630d2151cc2104a60a32150cc1f112a33b4446429d81ca03cc098429b98361f1c66f87c485173b3c1458ed085332cfc613429792aa2e6456c4291857e3082082c10518490a3615d8c208513278442886c50cdd0a1e26d8c9309b90a16611828319220eda141c3bb18450a061628c2084ff0db41b38126813302643438c2484b30dcc12c427d983e2f044454275827621143b8876a84df0b1464382be84d7110c21f812c84d323bc47b8c3484cf340c5c342659842170412d81e90575098e3858c1684c3288c1304105820a27dc130ca270261097e3878c1684b30dbc093424d82a60554096424b87ea0fcc0934105984a27cc08289f684930fac1f48126848f0f041e3812c848343ec88541b383663cd211dc1b31e6508e60d98f30846f06cc797423583663cb20b9c1731c8908ce0b98e42846305cc720422d82e638fa114c1731c7906060c08e36843f060471a421b830238ca10cc1811c61084e0c08e2e830f061c70c4211830e385a101c1871c2907f60c38e1283eb061c70841f1801638220f7c1991b6107b60cc8dae83cf06646d641d5833236aa0e7c0a51b1d06360c68d7e839306346be418f831e35c20d4c18f1add05ee6b081a902f6354a0e2c1a91a9d069660981a48313303c0c441c3973a1a0c43d4145893e05120e0c36b0a3506fe1f88126837b308c29a834b076506ee40787770f9906e63a5874d186906de0a48c18836b3d247a5834d184506ce79480011e5506c644c889b113a227c09881af936e26ec61a402998320514014814a8347024c04641a19b0e36240c9c685183902c634d80b1183d061e706813b1c1d06067158e2d02fb1e4c60f81a1185105e670d8c6d1c3905de7238e4902eb07543d68c1a82e738e40a08e3a81d71b340758c20823b37e46fb8dcb18d23732053cde1023a378a005c00b1be637846f1812f001605fc0cc8df3014e36846d88dc3001606640528df3014e37d46ec8ddb1b9637346df8daf035e367a097cdb518ca36da053cde31bc2365c62c8d98801706c405381991b6605fc6d281931b2a06346c2812f02ea05dc0bc817d02e6002c88491071a29002e0058d2282e705cc698417d830234ea0bcc17d1a9105de0bc8d5882eb05d46b4412f830e35da053c19902fe02940c6818f1b8e37246da8db71b6236846d18d971b3236446bf8d71025e05ec0bb8d511aa635346a080a71a7d04be6b08d5b1aba04bc0d141b1833205fc0528ddd1bbe372c6e681ad1b8636c46d181af9b1e361c6298d88835b37346e58db518c236da0d4c1a91a7a04cc69f41a982ee35020d1c71d183106666d3813d1b5105fe05281931b2502960cc81a302fe05ec0bb8d631aca35746a88d531a9a35040528d3e8347063c6b94199831a36020c9c193031e061c6ba4193831a360a0c7cd6b000635b20c6cd79026e35ea0c3c17502fe359a0bac17902ea355a0bcc17d02f2351a0bec18102fa34e20c0c181030e441c8828d12830f002c690418182e634ba0bfc17502f635520bac17902ea35120bcc17d02f234da0bec17d02fe44148818d1082ff002c68f417d82e634b20bdc17502ee350a0bac17902ea34d20bcc17902f6440c8808d0e82f7002c68e417982e634aa0bbc1751a6605dc0bc90ff21fa342a0bcc00b1a3105de0b98d2682eb05d40bb910121fe34320bbc00b1a3505d6694817398263492005cc0f1a2d00260048cb1001505ae0048caf0015059e0048cad001505760048cab0015050e0048ca50015001e0048c8d001500160028c45000d05060028c43000d04f60028c41000d000e0028c3f000d00060008c3d000504ee0008c3b000504de0008c39000504ce0008c37000504c660a8c11186104b66098c0f185d04a66088c151859049e6078c13185504965ef800a82472d54005411f955e002a08cc975000d04364b98006821325c4003410792de001a082c96d000d040e4b58006820325a400340ff92c6001a07ec939000503ee3d1800681f31e8400340f78f3a001a079c79b000d03c63cb800681cb1ac400340e18d5e001a06ec6ad000d0366355800681a71a9c00340c98d4a001a063c6a3000d031633280028187198400340c18cbe001a05fc65d000d02f632d80068177196400340b98cae001a05bc655000d02d632880068167193c00340a78c26000a052c61100050276003860f0009026e003860d00090256003860b0009024600386090009023e00386070009022e00386050009022600186030001021e00186010001021600185ff0001020e00185fd0001020600185fb000101fe00185f9000101ee00485eb001501e600485e9001501de00485e7001501d600485e5001501ce2f0800880e31694004406f8a960022036c363000901ae1ae800480d30c8c0004067863e0002032c30f0011016e186800880ab06fc002405183760012027c1b5000901260c08000808f05ec0004043818e001201ec0bf000900ee05d80048073022c000403781060002019c077000900c603a8004805f01c4002402d80de0012015c06d000900a60358004804f00b4000402580560002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x104e614859304f904060008100860704dc15641bb8376306a15ac1ad0605080e083810d04060ad2208c81d047a37e46fb87490e860d840b48c16808710d46498436807700ec0218432881f307443c8cbf10ed02c6058814c819704f4065440d89aa30a2205c893183d10264478c1e880f21d460e440590e63072201c891183d10064468c1e87ff1f3c60d43fd884230920aec15d16ad0fee56d8c2682d705ac2ee41138226305a1fcc707182d0fde3828c1687e71c2460b43f1827a1ada1f7c9f9184906960be81a4864f000419341838276060a1f6c143095d0fae2138c2487cf05043d243e5826e023208bc117182d043e0878c168223044460b4115822a305a1f1c13300690f3e26b8c288797137c61443c989ba30a21e3c4db18510f060ae8550841f083c60d42098412306a03ec00300f9082e1058c1a841b083460d43bd82761daa1dac3b518450eee56e8c2687732b7c61343b78f96306a1d9c7c518350ec63e68c1a875f1f1c60d43ab95c2309a1d4c3bd18450e9e1d98c22874b21c460e43a395ae309a0a3c14718310b061608c2085870b0c610426f84de30821d0c73318310e6e09b866e87331cdc60c43978e5a30621cac7311831002600485e28707138c2748c32864b307c44d82a0840733e44d5418f984e2cfc192830c809b013431d8c1a825f080c0978e011c0637e46fb811d070604bc700811d1bee37e470187431832378c6f38dd1031e36d40758db68707305c0ad8c191bc2379c6e8818f03cf36d436e8db6825f0e0c0f38de31bc204bc0f38de1072e0e0c1ca818f1ba636e40ea834d034207240d4835b038a352c6258d4c872f079c6f08383182e37346e88395031d04be6e58dd1025e063a1cacdb501aa36da012cfef004a3fc2103c20718350e4e1bb837d024d0e3e614859f1852067c08d438b9cf6205c73e4297852e309a1c4c0090b7a178a0a5c14b18310e1e28c8c9b0a2d0d6e1ad8d5e83cf079c6f5435186a2433a1c2c35121990e0e0f38dec834306846c5434d869a366a13dcc1f015a0be413d4381984a255454989f286ff307444e887486f715042988c3286eb3e741e48f9e86d304f43408a3f0d6d0d9676788a11da10d8e7f78a291fe10d86412824502620d7e002812c86bb3c3c0d68f0c86633b7476f8ecf1da23b0c6448eba85ef222c60f42ef80020f6c08042bd8a7e308a13ec34b09bd07c628c8c970a21076660f869904f9073e31689a6835b245c61082ef05ee307c4908c188333308416682e2830f308416682bd0303097412d812682ff1a6439640b9817203044d241798c9205ce1dc8c228237150c19840f58266188a024c04900d2049a053c441087a30ca052cf9d07ae3e7a005c17906ba05cc0c0818d1c52061c0ec81cf001602940bf81991c1237dc7058db5035a029c6db8db51bf237dc6c38d8901ea1b9460b40a79b1e368c0538db71b6a37e46fb8d971b32046c3898c18814f36c46cf8daf1b8a37640538dee839f073c6df81f1023a37520ecc1f1023a07646ec8df10016382a1aec1771ca505e67338e6506ba39540bc8e5686bb0634712821f046608460bb8e50831b08441ae81e71be206340ec8dda86bb381c0f38deb1bc2378c7028df918d637da0f3c18d1bae37540d6818f82f636ea0c6c17b039e37020bdc1e706ba0d7c0c6818f06b605ea1afc1a11b190d761a68d9c86b70d6c60c8d5d0c92356a1adcd5b00c63572003cf1b000e3c721accf57000a3d621abcf6506223d9a1aad029056e40aa1a9cc2721462d048504351984e432c19290c883df43ac0b590ec83db43cc00490f483b3073c6e281ef069a05fc6d041cf83da07640d081ce83b30d346cf41a19b0e30746c481a10132305a0bbce4703b2391c0bb8c210f6639220eccc1b03b2392213dc27b183d0d3e60e8b9b0efa21c21a6cd97015e36621a3cdf71bf21d7c3ac8130868725ec543862b134d04061a18377064d03fe613810101fe2b5a19fcc1d0efa30745cd88f910ed0cf633e887a867721dc60e43398efa21da19bd08109ce420a19ac9f118490cce4378c1c837f0fb40df41c18a6a0702198c34b09a90cbe3e48c1a865b308c24f832980ba0eca0bac1750f663082192cbab18390c8e60c873101921cf409843218a3e148c619431f8e1a305a18ec0d701b6049a18dc4bf097a049a18cc5210a4a30ca18bcc23056e0ef218ac9b5137e04c2189cc2512aa29fc4e58b99061d0c461bf8c228193306439880c90e590c3e4f98c24861b2b64613430b947228fc09843098a323264289430198420bc40e3826e80c7018c61142959d9e0a5476842af905e20b461a428592f204a2018c535060100965188a2d0261008e01182af004a00c41428c28860f3a0474b430186960efa0a6c14d18310bfe61482fd89620bee29a851085cf27ec61242e58a6e1442152cbb105490a26338828885c70af461042af806200940118c23191e0abc61442d7a16a057485b42d599060af2167cfef088a3fc20a7c14f183106de098894f13f5052648d891f036d02c660c8c55029102be05780b118310b167e08fd6857f40dc0a190388573435415c42bb912a307a154c2a921bd0ae615490dc856f128461142b385661cca15ac107021a2692159ccb90e690ac64ab8c26855f308c29a83b8855b1ae433741ab8a8e06aa154d0d902ce436a153cc190e5a)) (q (ReplayFast.packedGroup 6 0x158e61082cd03a60a422b0c2f11831157e40787851015141e28389ae8abb0f3409643ff8b2a15da0ddcc1b101e1ddc0dd8cb707fd13a661082e909d1156e40781308ab3307444e86810351103e60e88ef1132103a2abcfe31ff106a660e840519a6101a0bdc69305ed04760bd811d035114161668505183915560f7804d0341154e7bd8f90838739ec4158e7c80771ddc47a81c2805f044c087803b005e04b22a8d0811666420a117ce7b045e39f2228cfef08a23fc22a7d05f20e9153673d88251cf9152e7528eac8a8f151c60f454985e20a420aec15d18690c2e7f7830b1fe1038617380e1061d151e3c283248a7f093c12881268a770b841484539984e25545a080bc8a63308416681c7052114a660e889b02d9147673d881d1cf9143e79b82b11e71120e80c8483203514363bd82968a170b441658c328a131db41de44fb913213ea283ccb7135914163be8c1a86730b3460d82d3067230720b6cc1d05a60b3419d8777183505a66fc8df702d205b40964503877a04a2280c0f7067513f60ba8c1a89f7227c61a44f99fce3ff227bc379095513d661082f109d3078414644e38a6a146a151c2eb054502ee1d780bb07610c0661082cd0601138644e813089bf0bcc61944dd85d6306226dc7a70f5604a226ccead1d85135e4d48cf11355135633d839a89a714dc25644d1913a100a267c68113f9000600081808183305c31889a90952030465d831e899b19dc1cd44cb861a03dc1d544c998420a3463a82c081eb189c07a44c7983e1e1444d840a81e303ec078840a898b0e646618394836f255405ec9a7017a26ba082cc25020a098434081b6898718c439e831e8983306439d868f074112de612895517520c3a257c69507350fe660b8a910c6a305c34188f507f112b60f085108957078429e8510831f309c4aa877d031d09ee60f859f033e09ea238cc250d0211c2254c0c1017a0fca06ec3a501ba0cea253cc170e7619f413144a1984e149c60d877d16860ee21c0cc2517520e02172c77b16660e8a0dfc1cb05c905c60f481eb037d05be0b8816f1865126e31680f48933066c0c14497984a19ec5d48471984a25542384495982e19fc39d82628927309c1d583b912a21dec09841078772041c186448f8ef610120c9c193182d12262898c7b0a35121e1958326844f089c115826a890b12ec25c81268907120c5498c2488fb2aec55e812888f320e460e44779ffa3ffc1678fe31f8a3f3a238cc2514fe0c3a237cc17022e3144088446d9852167c0ce840c88d33e8c7dc44259eee3e321abcf771f2508d611a835688473b5477544219daa3bc220fc34d1d7d0d867548ebe86b73aa4762422984523a5a0bbc1771ce5086672d8e72839305dc73641b59cb639b2003c1b5039208640038f3e836b06d47bc41c986b607242128f0286b70d4c2118eec86a70d442108ed686a30d3420f8ec0869b0d341ad8eaa869b08a41a98e988453084c1148e82842705dc1098e6e834704dc0098249034505de0fa81771cb900d6007800d0266017413f8034811b04dc06b809304a20232156c81d047a0d82144c9dd0cee04dc42386950559090609b868b0511087e2e884f4831717440c5417b82f6087a0d4c17b1bce06a41a68dfe83eb05ec0fa82411bd10b5e16b835086ab0d541a84467a0fa4242232d07f211d118e83e908e88bf414c834445da0a6419a22cd0150471115e7f5900288a73fb4800444f9fd64002226cfc11fb111267cd8fb0888f08c47c141b39dee06ca215cef9036510a67668ee0884f3b2c77043859d9a3b8a005c00b1d1d08ce0058e8c843f379c0fa417b843e05ec6de421f9b72374a0f6d0e103d9084687090e6825f04bc73b41c5825e39d2005c12f001639e20c6c1c51cbd04be1c282110466087c097818d1c4d0e160e28e6286bb071473041eda1ca07b2154d0d705510d46862835086b343041c242d7a13e0b5a1aad09d05ad08ee84c823a8473409c11c4237a04a08da15fd023057e0d5481842bf857e40fa118cf47046108b67a2822c84373d0410d43579e7a08620dac00706ae0d6479d81b51e990d661ac8f5a86af0d5c7b441b39e1606ca0fecf0903f9075678281d4846b3c040e44007884a08d40038eff06ba3c42003c0071e3d109677484239da6108675e841f9d4e0d6e74a83539cfe08a6735821382ee39620facdfd035105de1a681770452084c70f8dfb03e905de0bb8e4a869b3794120cdb91b9d06866a681a083df352c0d041ed848207b40f790f083db07b487c424184820d340f790ee869b07b487b42d785ae42cc1a990a885af0b5c85e423b847642c41a990a684770b5c85d423984720d5481a4239857e410a11bc23706aa40ca11bc2bf208108c61188237036a3d5211bc3591ec508c61ab8f70845b08b411881b51ea508c61ac8f60845b0d5c7b7421b843608b40da8f50845b0d647af421b86ae3db210cc219043606d47a7421b86b23d7210cc3571ed506ce0d9821906ba3c6210cc0071e4d07f611d81fd06ba3c5a0fec0071e49075611c81d506ba3c520eac0071e45072611b81c906ba3c4a0e4c0071e4107160e28231025e388c10d41c582ee393a0d4c1a9045a08640fe8e20835305dc72641a183aa0d340d081c9035207141ad441d8efe307220dc4b71851106685582bd2159105e61081d30331105609b86750cdd) (ReplayFast.packedGroup 6 0x3082079c0f302611906053843680c719240318c188c7f0f844e58c2481db12cc25a80ec89ef30841718c63058510a62e484f6870b10a41c28ecf1da23b1c75d8c891d7118f66138b9b061917de60e8b9b01b90a0661081e10501117e60c8de103ce047222ecf9d137a3e7a11cc23908bd086e11c845c83ab075410d41c5838a3a22287c12f1d15117e2fb845e846317dc832422d845a143c1188f848c5f08b47c04237845a3dfa077d013046d03b607680ee8b2303543608c188adb035436e8c1885b715b460e88fd05b6305a2b6cc1b11f23072193c015064d08ce1198c2688e7270433d84728aab2a4431745058a4e155224dc7ab09350c8e0478322875f033c2c842d3859a0b4c28283ae8acf15b460e448791ca308447e88f50ace0a420d1c00d03450d9e25c836686df0dbc25984868c1b27642394337a102420c19b860c8c27184c61041dd896a077231dc8370ce61a2c1cd421983de086217bc2f7183d051e60c814d18c6051a31bc4b3096a049a317c6830c5325545d489fc8c4f12c46144623896630a21a7cc1d0d0623d41a7461da02208da0efc1df07c7017c1f14327890a0c9a077c0ef024d14263c085088667307419983a480a7307447c877d0666014a075c0e301ce049a06ac0d501d6305a15fc2bf08b90f5630e83d5186517e61098229060e08bc734414f9832052c626814e846b3fe42fc900d0469188659490828ab7204c2ad461f8a6e30a207cc0f90261057e00f801d1bf237dc0b4815f182e179c60c43d59f3a0f547cf461d9f3e3e741e88c2287ab0f54611428592f60a122e3c5c717e6308230dc40319b210221f4cc1905d6052a0e8c6c50cee20dc1f441cd839a074409345e98bd2305a199cce50665186660f8eb906ca177e7618ed88907306c31a85de879330a429b83c719260f2214acc171b9a120a145c295051630ca30bcc270ef20c321f4c9d90d2e0e6a1b3c3e906560d9c1934615982e0344095846e86e707ac00683730082183a1c1c15702b20e0c12643319dbe0cc475c8ec28c270b0c62f828c85670acc60c461181ce0f8a307c127063a0f8a306c4ed1865182e60b8a870c6a0fca1f2c0e307c9090e76785ed1da1082660d82cd041108fe11f824318650f9605483e48c0f17dc83144ef985214dc20643c9985214dc1e4449989de30a20eec1dd093110d621a8c8f0865050e0a18c348327181c61340b180ae02c204cc099032518262d880030259181e1fd8cd507551816001844b0259180e0cd840c8b4b309c094847d0b4918060d6840a8417082c20ec41d184d035606a86dd183117464d780bd0213042409844738da612ba12ac5d104aa307a122c3d901be1244239423d9cf639f411e8245025917fe24f80ad085d17f60ab81591865121e1ed8349090d17ee036812c8aab306c613877d16860eba241c11d03ea16a46f04459828204c21aecc2117dd0afe2418458846b120c15f41ef83de0d720d0c50f0469001e0f7850f0342001c7c9421b8a1e086a1a9c1ef03420d4c778422d8a1e08b2223c50f088d07160f781c4831b07bc0c64177834207bc0bb412f83de04ba20fc1ef0342107a1a8c1ef03420d420e4c1a103de072220cc1a103de0d4c775422983de0684114421383de068410941f583de06840fa411d83de068408e434d83de06841a68ec486ab10641aa42d788320b5a11dc4190475117e2aa845e88bb155422e4237890608da11cc483202e08e22fcc555209d17de2aa90508beb06740c141db83b6077c09345f382ea074c60d45f183d207ac09345ef86623a8c75643239832024432283228bdb22d445881308bd70adc54f8c23069610ba103cc1b059a074c10345e9822a311c08941e58a7a07942884099813230722f3cdf90e8637da119c47d046604a22f2cc2103c2178e17482c28bc3306c31485df91ea0eba2eed0810b62420a2edcc2105d6034416045d9834207bc109838b060d175e29381d3078b144c653851487870f0c1e28c3285030ba414045d586ea3e442e9cf731ef510067d38fa906ea3dcc21242f78802339417b45d1907630722e7c4f11851172e24883d9085d171636e86bf08dd16fe15b83a68467309c5cc894d0619002e0f782330b8a39a42e185bf001517160e2800a8b8708bc72a4555a08a106c82341ef9c36309c20e8e1c834306842aa8c170c7207ba241d01b2032120c54b8c168b7f063409745bb8da61a4c1cd453198420344178853089371b5c323849a8b730e2c72b45b798520d2c2d9c5350819014e16985050749008e029802307c5046e08d8c288b632ccc59881308b5b11ec2408c3287333064369869307310c0661080d1060116ae057869908650b961728c268b5337e40ad8df688e711cc23545a7984e1dec2d2c94b0619168e1a584910871166e36986d70251164602e858b807e0f8a2c3ca8908e629ca1d0c3a1016a0e5a2c2cc270262124c4a8810d135d16065e085a1087115fe60b873d0c62130c2beccbb07e5134660f868d09a115d639f87411869130e2618c168ae3306439d868d073115b62b68cbb091d15be60c873b0d1a0e8219dcc27183a023c04a877b092603ec19d43038d260c0a247cc1d1136123a2b6cc1d11361dec19d456b9682309a2b4cc1b167e1df414d41039352040c4d3456783a2306a079c3a501e6101a193c345064d15963a387451869))) (q (q (ReplayFast.packedGroup 6 0x107a35bc6a91fa91ab63548fd2838b0714356412f825e1ab20fecef503f91aae74386aa8b431684614430f861e309235ac6b71835192e35d8c24858f094c163414f829e30a2321c41b0b9a1462193c9cd064d0c0e33b8302819f033c35a44b7896e309212fc25f182d14263d38508850f0a1c6144189883a06220d0c701034102c660c8155016103d632180f482d337e46fb86f302d1135634b84d4869b0d340d043538dfa192a0eac35303a91c1e36286c902511c161308554860f0c1c1ad470398420bac12984c88e033a8c1a646ff8d2a0aca2abc55701dd192632486aa8d5f3ea435740fb983a1dec1d180fb08091bf637b8ed884f7095441c827a8dbb093c2fa445f88be079c2988dca8d270c1c0028693047905866fc81611bed059624f86dc82c737dc0b181648df3050405246f786ca3aea37ac20f1752309a379c00509c5083e107841d06191bc6610861304de036c0c046ef9d763b6430486ef048508c611890788ddf153418346ed98420c740cc46eb9f221a2a21cc3d9014e10e2374cef303f912668408499210509fe74286aa849709fc12546e789e20c2c11a46dd87ea1b72372c2ad1cf90c9e33d86de8497092c19381268d173e9c35742098096082220ac68b08291b6e76c86da8dc706d418346e1809a012c4d346df906e16ea36ec0a9085d1b6e7c88eef03aa3dea36cc3071d5d1b56183836088973fbc7f8845108951b467be8f90889728fc22546cf9fc61b367d386af1f9d0f367ce83cd1f3d100620086ae861f2e6418746a39cf639f411e813d0d451b1e7f182348d873bbc0ea45fb860e3abc761403d887200f42fd46c19b96305c60c8de10bce10620b2c16518651af631889a88d7725545cc80e08d73420435290828d6f203c3bc83b68203040409346b5808200d21f0c42507c11ace41a883702510a4e76782931da103a617580e905190ef63c583bc86671df41994669984e2ea44a986b30cd1181673481c90c0912de34184b68d6704641d54605860e16e423444019f12308c7be8f9108010c2e7f78ff108a21814185430f92aa0c3a358c2db05851a8e40e8825026102fe7678ed8816b02d405f88048bf304f4098453b8a7630822eccc2105920b74161453b85920b7c1614303906e0c0a287cc2105920b7c148435998420b2429d41018496040215cc35905710a5635f8a9f14e5035606a829488d31a8c06a85f8889b1a8c06a85d887c30f8423440078d460354287800686a703543518352883f0f8422642c587c20b120bbc0d502ed106606a86a3083d0d4606a86a306a1072606a81c8869b03543518418845303543518228823b035408e43078d460c1a198c6a301aa0d32005c6a300163a7c75b42a986620aa215cc33105711abe1f08fbc8d5b1a8c74e46ab8d463a6a354c3e11f7d12de54884b689c3226c27046a785b60b52352c499027a16c2337c17d0b6d140624c83ce829f167c0a744218eea18f2203c42103a9064624e800880a30154028820e830b25543374183832206140c14331985243442d090d2853b3b2419842638cfa0a7412fc263196a097a1d2c0fb0a010a4e4508293183d0a761d2829d080d1a8e74882551d25122629384888bdf307c75d8ec70bdd1a867ce89b51f3d16762ce80088d3f181c83c460b8aea23cc305442388460682046c0ab07be023234ecc2105d603ac264469b886e316c21c428f9d9e0a3c768469385263a8c7688ead0bbd1a1e61082eb01d21322163c2eb03a60b3406885c1058d1a1612a8cef184217342f2467f9bf237dc3a98751186919e62b5851484270c442558c2283eb035460c8de10bce084a0f3c0d503ea0a5206acdb51b6e079c06a8c188c973abc761860884ab09543258c208ceb08dc7ca4335984a2a4434183348ce3170430141f583ea04742f38de28cdf309453f82e6893725ec24d460383a61216293851488b330a4242834b0c05112e2258a3908b1199660b81550cc917fe1a5859f0bfd19b605684308cd7075476c8eee87b70f6c0934431885e32742184669950619a2079c37f01e519a634189fc83ab143c0ea41a18a1e06820fec50f03f910ae287842a8367143c0d9445988b204b2333c0990736211c60e42e998420ba4146416b8af605aa1f4cc19015a0fa2332cc17008a11ba331c3fb020e03ec098403d887200f421746619a0629ca300cb9d138a2e1a1b1c3631fb5152e76e833106ca152a2e7c29105aa180224cc4990b9e04b22f6c5ed1839179661085e518be13a232fce7b106239f2304cedb1d460d8207cc5cf0c1102ee05d80f90761197654f8658814b3e747cf80a50ab9196e1d78c7705f919662cd812912f629ca304c4990c11195e61485030a6a195602783ca8c4b034460c45b3902618941db45038b6630a2042c081010a1e9c3b9878b0a05053e614819f09dd0286050814e82e7308c1d48c4d02e5194e4228847025119467ce83151f3d0f9e3bb889b101e0f9a327cc230a8601841d344dd89ba1322287cefd05b63bea097c50f025e1934738412f825e3a22326ce7b1cfa320473443e19f6a3ecc1f089cf1849140e23e850289c71d243a7813080db1a641d0406b80da01ac1f543af8962138a0ebc1d7075d0fee61383fb19e60ee2325c843183906a660e8b9d107206a2324ce570432306c7428e87045e39a40da42d598420b5414842a38546) (ReplayFast.packedGroup 6 0x1b0a1d5ce7104fd0e061d58c2681cb094c1c040d381a6039415942dd85ba0bb461947418b92175a39fcc290d7a14d4611400f9852150c007473d92361a6417b47399d8e3b72396cb27165a30d233bc90b124630d21f3c78507cd05fe60c891b02fd180e61184b50c6e0e4c01381bc8a4f122c21e869a8387197c0e144e981da0eea242c67709d10efe29e836b0909091e12383be84570dac301405980b208ac112410d821a149a2fcc9510a4d0eee29a83790a2107e672a81f91cad0eae1d58cd70775163e3be87d0898b131460c44eb851e0d7c1214483967e1df424144af93ba12ba272c6770c190e0e1c184e509d617f2156ce7d1cf63b3c7688293116a0ab227ec65509fa14421dec4db077904b621182930259145e61485350962104a1fcc3110a2e14d461143f7982e0fe447a8683198e0fda2aec62d0ab912ae60d86350ad104b61b28243183e000c147812c887f0e4c255437b87261442020c0db008200420e1c1c30bf208f203dc1810aed01e603d807906f6163a1a0c341087e10ca0c9c3ab032615ac3968c1a8e6f06b448682908e6b15ac1844689967e1a22251c4a307111cae4d4871599e626b2327cc23093e0d2c327471186f2196a089cc170226045402682d28d131c5461346738696127c21d41e586fa0792324c537096214622c5c4b50a210be617c80610449149e29389ae80bf017c2c5439b8ce61a241cd460598520d2c236446983ce1812226c44d08d2306a2fac09b012a16a42718c1887c712c4614434985b6239417141c5838a39ec097818d1cae395463f8e7c84c3098460d41d583aa3072082c105184908a61148348802300441f145d18452174207dc0fb184d0ee61dc8c2682d712040b544d5938e13520c2c1851849095e25d82570be9186e30d8c1e8197025c06544e993c21caa0ebc37d03ad133638886488753308412985d88037006c00b823c80d32784266406780ce01a4206410f809a043a1d3cc210a7e13a21d2cc1d184e1dec329847d074a0fea016c3a9005a0e9a32ac51118ee146a2cec59d014d181630286548a270c44289438d871a0ea235ecc29079631cc1e345679976101205dc733017507ce60e8b9b0acd076e0ed81f307c50dfe1bf8c1c8a4f32d44d5437f8cfa0dfa1f2c131062a1af21cbc09307c9056e1cb815b0e71082660d852704111cce613877d1736041a398cb9b170d0ee63be8b9b0771076e09381db00be0892397cbf318411cb60e585148a2715ac28946e383a61ee4610465d897a12fc2b986ec8cab39a460d8e5507161b8a041c39305f9020632a840c80ff020c03f80810cb91cae42885ba891b305c543857e829730640ac848d029517461a486c2849b309453f8c2717322cfc0c2864b0ba1015602a824c8e2b1df431e46f787261c522a5c41d0efa083206ec0dd074a04c20d8c6f7136206c20e6cc21063a132412e81cc87c7076c1f143539d5a17bc764854a839b308416681cc8667307447a83328197110c05181530195018e03181bc8693079c0f78e7104fe3abc19883531839053e61483490966053a394c56b052d1c9660d87a90375083e60d822b008a083a297c1cb0a5e1c8e29085148e4314bc28a41bf837e30a224bc4b3037d07561a881d4869b3aec1a644799832378c2d481c88507308c1da8c9905050f4e61289cd092d0f061e983c0847b08f41c58c1a85d309541748479183d101660e8b9b08091bde27d89b30361157659f86f687ef305c548863507ed0f5e1eb855c8e3f015402782248e3b2c9c2ba4719858a113a38bcb3f04651c560eb812689bf0b7c26f461790260eda2e8c95517321bdc2e8862d08fa185a130ca2504c117862f0812889db2cfc3be829689cf309c59f8773157a0a5a157c4ed09ce30ca130ca2104c218cc15741cf92f6073a108c9c104210fbe14285d0820b041413083ee865f424c11d42af855e0cba310c62121011c4e61485930b6d163e2c78190890b072c24245df8bbe1b0a388c219071609fa007cc290b26003a050cc1902a60282387cb430a3511ae248846a8e1b3b640fe470b913a0cf21f9cc170c621cf41f946fd83ce1bf2201c69908050cd667d83348e133eac20f46c18d821c0621183651839106660e841906ca108a37ec21904fd08261048c1a8df315ac29386f792aa269a379c0d10ac51bbe610825d01c61322217c037085d1b96052813d0ca1010e054804285771a3415d46bb806e10d2203cc1f121a20cc26742e783f617d20b1c1631bf104462fe811083ab101c37b81d481c303842e882e681df3fe407746a98c5e3e5216cc6f90ca105ae16c816a899f307c3c2889b0d51040618d8100885702bc2184211944e133a07bc56b0a4e0eac18680f70ba105362b585270685033660c80cd029907b610881ec817f10ac05f46a98576331426346198c321b0a271cdf909c637da2f1c11d036911667d586ac870330840e385e282df37e40b78df6822f3dcc3044111822e0444237809907010536054814c879b39a472b8c1b0d16182435083cd08b11a4e7f48ffc8c130d5c3578f8908491166351835108450fbe65f83ee88573aec60f86ef0d261822137c6e51cf507360e6826e8113420407c9082801f004c0078458810b0224427808486e700440078372845b10ac11641b3836608b2223c42b088d0aa60d9844684230aa4108441f8d52)) (q (ReplayFast.packedGroup 6 0xe161b083848a67002c1c24355a17e0d5216bd0bf05ad0ae685f82b8879b0f3461145018ede309a1c4c5a10a0106ce47181b2866f14cc1c4430f866e309a15dc2bb183d01a6362806881d30c3c612407781d2308203ac07700e905ae2d7816a8d971dac60c439b8ed23062011c37d00450d161a28c2886b708641ad427f8dc61b2a020c8470735003600680408433079c10c417782ee09fa265c4cb0b09188616284528943025c157433792a62cc41d141438c421d6c0a18336817702ec250403d8ad61462001c003007a1dcc15b80af07411dde61289cb096d1c0660c8c23028a1c021c4c5990711054624f806102a1051605481448d431144350475180160e1475181c4837318843ad81b90eed03c63bd80f1074505a684090830aa213c40b4416b8a4a05aa195cdcd08310406195810088ef051460c445f9fb611dc1a38fe688033f6c22b844f1fce0b3c7e28752868f1d442ff40b79d72307c200868b068e106404a80b6830718843ad8c34814b12ec0c140219da2117c767401f8042007c05247798116023c328409d813602743284017802e006405243579ee6045c1ab85fe816f057c16c40b3816e02cc4d24777a102420c31085dd165e15923b9c3dd04d610d215dc89d0575072e29b81cb04491dc62b586488edf16c424940dd87f6041c06e470593821c12183c3070e991db62128fce8e9339c43a446fb9d761bea19ec4e106791c360fe83650e1907f636c81fc867b0cf409847678d1617fa350c0a50d150d1e34584010d420d1a0fecebb1d861db40fe401b8cd6006c3a647539ef61d4a37dc6d90ecd116e36c8306847b116c11e4347868e1062282c6fb0a091d4e2f687528edb3a8c36a448984b212222dcce690d6607242dc476b8d661da67348de1182e372c2f381c90821175622c85d50c5d1d9e761874c8b1b16342c18c328ecb07ac6108bee8653308c29a83288ec70a4c75283528ec314f432a458f9ef6163a277c19b09dd1c9660d88e30e491d7e59f85a48ebb3df41ab46b18d620dfa1edc3df07b5187e20d861f03e1152661080d10a911b8e0ba86e318350c3e548830e88231b6473e8e7b1832378420885b88eb742045979082814b029461147578ea2107a3aac1e70a56395a336c34b0b3e127c33646b39cd21aca3a9c62f0ea33e247c840ad8082049a014cc19015a00a2171c2db11c60b8a3a7c1ad12260a32011c1eb0045198635f8a870cc10a5654382948d571ba433a45b98db216e410c464d8efa309a0f3c1e704fe1aac32681528e9b3a8c60e866b08d60d9475d86d48e9730646f085e703911d2613f85c302390d1625983450a051af661485350d791c0661183930c9d05962c9834b02c91bf653f81b686530d2c24f8c2307260ca409344ab91ea12aa0a2c06102891bce4aa8a7f135d1b0e60e868317520cca35bc635150e26a22efc6d90bbd047608e827f0d5619342f146b389d639c4355852b1cae178a19ac33518491ab660d8e5507161bf219ac95517520cd425b465f86c20ef41c282930cbd1a261b083bd070a17bc32f417789d605da317cfad0d5917fe7d686b6883f3eb420f44498c5e11222f6c62f1f2d08de11b84488b1f08dc7cb41fd9db607f2235cedb0d8507160e28eb0889b0714759400b838a002a097c12f1d610ef60978eb286c304bc005435b889a0d6a114c44d06c108662268eae83cf079c10c41ef83ce07ba08ec11d043105c62e4817108d501e635983bc80eb01d403c41d584520752122c37904890e6e369839a81cb039461044a385ea128a1b6c689184d01061b68040872f0f7c1cb44d58de6308218fc31f182d133641b84d488bf023c2f643319832378c2d4833083671ea42ad858e81ab0d742e68c2301aa378408e81b306d6175c61441b397de06ca1afc2cd0bfd06ce77381ef025e3954266874b1d6606cc3748ea306a503561af8c270b9a2fbc39c845f01a2078417885310522395416d84cd0956035222fc52b0b9a2fbc22f8ee701a2063472a82cd03a61d2416a81b30dd21c04149473988be3b9c3a58eb303661ba475183528cbf1ba40d9435f9cae06340978bef1dce0d7c5f782eb18361bcc2e6435f86be06cc37482931d463ac2275c11d03dd0a4e60f8eb906ca1ce200dc2930036197c275474b80163acc1c2474980160e14380cea31d610d7e75c8c1f0016109c1c283651d4a3ac21a6c3510e020d320b0c15f02c20d7c1a340a19832034417580a08163306406880b08e7b1cf460f46cb883607c2357ce7b1cfa006c41286b88aef16842c98b868a8315b4365828c877b04a43b883bc894b171c2588576884b1abc7c48424801312942a080088e8f07ac17e47458cb630a23a1cc1f12361e2c0ec443398322a7c0bf409f813e10ca22fc12f038a06340f78e6908be395237fc6ff18311c4e0be86278c4e1c4a3a0cc290afb18dc2db42458b92091218fc57d063d1c8e16d88e3058118fe0f685cc86e30dc43a045ed813a17b2296c52d0e45004618e8127072600fc00844039782100a0dfc41b037d17fe0e982d48a5739a41c583aa892b14ac2998c32873727841cd446988d20d821f9cc17184e2a444aa849507e6132c09844218842309a23dc9d70c7e17fa22ac3dd024e06041cb444988923e247ca41b58a7a0dea0a9c1e70369025e612809708aa11ec1f5415182a6028c0a840bf817e) (q (ReplayFast.packedGroup 6 0x378c24a85910992306424f8c2906962e6c41c82670b4210c40908df70b7218647bd85ed0eae113c0518c2105ea0b84836905506923a8c1bf84690112108c304845f03c640143b441c780ea309c60f8c29069620e460b84950eee2a1c5cd90551dce30840e382dd21260a34105841b037e084c184873506ee03040ee8c1f107206b41788223043a064c60c85030cc2168415b84c7050604c44da85f883bb0b0c16d81fb1d4607cc1bf81dd0ca20b7c18d420b80ea309c5cd8c170eee307c61488391842071c24a82dd051a424c82a8ee704ce16845d88bbb067a305c61381c7150e06b41788217043a064c60c8263091a16c428083fb0ad62cec59f8b35041615d4244433d89920b0c16d8ea303e60dfc328831b01c6039c3a08637033610fa18dcf731d72372c0f78c1f06ca0d84154812f05261ba411b900520da3064201848d0c321774072cf891ef619d43ab80e485bb1afc2b0854080870f7c021428d8a760d2c61083bb09220de420d80ed0a5e0f14133828d0a4a1684179843883c70f642d18379088210f418c83c4838f078c0e3848284c730a41a58543079d06a619285a1085505d60d48c1680ef1a1c03b8c1b02ea120a12bcc1f107219f439d868d113a13441f884450b01064e60c8c1f05761fec2b8407580ea2fba074cc170116026c13140c38a7a064a03acc1d182e01d424a8c2680eb030c2e38c2103a62de403a825701d2308a12bcc2304ae305c61182950622196c614425798321c0c17586ef09ee039c18d830903f630a412b808281d3171c3888c2880eb308c60b8c2103a6171c0618c1d184e03a42ec8c2907ba165c0e984b1094a12fc1a583090af6149c290831905ba01d2061cc17183a030c25e8c1e8187305c60e8c270b8e030c24a83111846196c61440c39846309c60e8c17092a030c60b8c1d184e30845f48be30b8e2a1c60f8b6916f6074c27b82db0e260cf431884a10a8206b420581b10e550cf660f80c31842074c5b08c1716f6171c27b82db06fe30745ba810d0e6a12c461440c3983a2de460f8c1718320c0c25d8c1b0186307c5ba8c1d12f625e403c40c3983a12ec60d8c1f182e18d447a8b7516f62d84613836d167e1df44a883b3067a030c35b44bb983a2de460f8c1718320c0c5b48b7516f62d8461085c703a612ec2658c27150e1afc142857f0eea04c40838c290962144a265cc17183a171c5b08b7b16d2306461081d309762dd454386bf184615fc0868735096230a225dcc1f09a206b435841a98cfa06a2086cc27092604c44a8810c817b02f426542df89763082156c30707160ab472b82de86af306475c8c1f0c5e0d5c7e386c107ee395a2a2c5750c560c7a27acc270ace0372260cc1f0d22227430d44bf8af2160c25244bd907207cc61340e9984a1a0c07444bb81d60bc426444b99fb60b3c2ab40b78d1602746e58c17016e1a2c00f86a282bf37e46fb815f0eb209ba255cc17150e010439d8285063e1dd44c389830c7912862508c168953112c30e44a18c6203042548714892b12ac60d44838906306a244c639063d0f9618a85f907c9112e167869281d330944e580e88807305c60c85e71bc2372c75681770d95100660c8a9f09810fd62018c1e84cb099460f439f982e1afc3058c34870b1734397414598320bc40718144861b04bc1c2430188961872132c84f0e85097e6e5874b182d08ee384875706ea174a110c66b0ea5086e7ed845f08ae1da210ac1e90b15082618c84950a3106a639d825e833307bc3aa418f889a17ba08dc195071103be15c863e81cb1bac025cf7b0802117c3b4403f9fc61a4c077821b0eb500560d881a8802319d47ed85d51ef610047c882bf04761a7c30e84f90d42117a001c00317de308400a8c1b038e1704008803f031e308a008c4bd097e012a001cbef184217045f78c2104262fbc00a8c1b18420b340728c1f1072000c5ce8011038e099461486490ad6309c4aa8a7f017a2dd42658b690d1a227430d40119842306c0e3801080970c34610401180960824309821503e1003e1cf83ec80072fbc61085c11852164c5f78c21002a306c0e382211846003c1a5811b0a2e195c0be8c27002a306c5f78c21038e0d2c16680e5183e20e42c98c2507ba0c041328b9b0ee2000c5f78c21002a004460d40038c26066437681ad0ada0ddc0ec82bb000606fc280430d863a061a110c573097612e437641918a3e1c820c7c0db06fa077a036ca9f00d901ee2a28190802b2fbc6108c290b260884611800f03c2170425881b503ca00541fa807b16ea063a16fc35b0cd5088661484b10441064617981908443309c611838f183e20e46148593023605f42a1841317de30845cd8c2507ba122413281e10b82129459f86130af606b417982df05762dd43be830d07720ac4110448998522fbc6108c8704b609740f08083184509662e181e68023170412d825d087e12f40084221894203e20e6c6e108dd012e610825d04b617040f0848904b219c402584bd0c1e08840e6444b889613e2132cbef1832308417880d104ca170427a825d0ae610fc61145e183a217822e1c5c3075505de08e85c302ed1dae02683b28477119c11d4769857e18743adc4630d3e08ee1aa908b03da08ec15c460793da27bc28344658c0e11922d7cfe91ffd115e7f38456884f3f9c7ff436186c2109a005c00b084d) (ReplayFast.packedGroup 6 0x305c24a835d17362a1c60f81d10b9a2f0413384c108362af455d847d0e0e0a1405141078cda30a2081c5350b161444259832881db1da43a980be81d330a41a5849f086200dc05b85350b1614442598328816f0df405b40e580c2127c0de4069983a30a41a58535182e0d7424f849503a62fbc034858b037a14b41e2832d07b604d409f81390a4a0d6419b864080d3305c35f8c290696127c60e8b9b150e004412a831106fa198438d8727063e01a4315847d04ce16842188037016f03a41c9402d982e3074613849501ce0d7460c802d0b9a01fa016cc29070a3f6c61282cf1f8e039c60c8bef1dce3dcc6e581ef183a305c1ae8011184e12540e980b71d460c34154812f08060a743748237058a113c127825107260d2c29a86bf091a179c6f09055200a009c734825f055a1d4c05f909306f6106c83687690bba1ae4255802d056e1982013cc270a6a19e42cf834b183a305c35f848d173600440cf81bf029e098c3a080e50a02009c25585bf0cc102de1c28c25059e2fbc7739055184e018c60e8c1f20da305c8498c19123630941678fdb1f121afc24685e71bc240147e3801104aa3dcc6e581ef17de05dc0c98ee7077a197c2ee87630dd208dc33a82c5089e1da405f875308b218647ce8f9f08ba194410c89b9098e395c5dd8bb117c60e7a031cc1d184e307c8368c172126306448d86bf091a125482a801104aa02dc03185dd16ca134205fcfdb059e13e203fcc170d7e309c5438c1d002209544eb807f09ca11f405f40e7984e2fbc6128c29015730842e48ee7183a2e6c1bc801104aa305c29a80e7015612540e986550836099c2d080ed1842143c03d81e281db03b461081d30a6a17241ac84a303c503b607681c305920b52076cc1d182e306435f806281d3011c3a040e78a6a172460b8a87183a2e6c1bc801104aa02ac24a81d30caa19e420d862314d2299413380c11782307c641853f090e03a419d810c81cb30840cf82d504a2093c64181db0a7d02ae15580aa802300445f7403f889e00fa071c30b09f100460088c1c815717242744077985211dc380834b085a13ba03acdcb182e0ab40af8306802708647614011870a305c613849500ea30a420d80ab0022275c6118c2103a60eec29a851106220ddc1be8295183213dc34e8013020501d61c28c23182e309c24a8c2100ea074c055801101ca038c6148c17184e2e6c00880ab00ee30645328be917c60de424a8c2103a60a24072848d150e14d41dd867901da1d3c1a48401092604342d38b27165a15141d240e3817e306417584c901c6039c27b8c29020714d431b851905ce0dea05fc9d7182e2a1c6138b9b091a0a2414a807f17c62fa4188897909560a1432981d30eea099c1fd8baf185214d433c8421020e260c098871d063d02ae03a8011182e309c24a8a871736308460f81d1107217345e084c104ce106c55e847d050a1b2461180a3982e18ac61081d310721cd4060810303e604c2008c3851846305c61384950eee308405181d30022106c614866d0696167c29a83bb183211b4288837b06220f7c05585eb0cc100466148c1700ea028c6108c27092a03940e387770cda30642468011184e1ddc3368c190a6a0d2c24a8c2103a62e6c41c82671106222403481dd0a2202fc15b8661050a1dd433c8839184e2e6c27a40bf8b3e10c405582770c061322008cebb1f1214d42cf834b200a074c8498a87173641547738f731b9607bc83681fb056e12742458661062212ac29683c50cf21774292850105160f3c1b0819f032e0aa473481990736097c0c78ec30dd202fc11b86751ef608ec7c8804b00221a2c7e3850d0ca107ee3368c190a6a167c1a58c2103a6305c21880ab033a144430184c9069209cc25383cf0cf214020cec59f06fa0e4c0ce874083bb19b460c859f06960c441be8661056e10c405582790e81071e60b8c27092a028c61081d30bb21ddc61481c383a60de429683d909220d2c2cf8535078a1a6c0f1852505da1672072cc210b221afc26e40a3982e309c24a8c2103a601d46138c1f1852077429a90931dce3dcc75c8dcb03de0d941b082a9038e06641de82930dd208dc8368839182e1ddc1678495150e2e6c82a80a308360eec18487350a22401418880c102ea02dc27b82db1d4607cc1bf8ead0ca2186407240a380ea309c60f8c291842077429a90931dce3dcc75c8dcb03de0d941b082a9038e06641de82930dd208dc1a5906d1072305c24a87771736415413385a100c6127c27b84a308620b6c16480a303c63a8c1bf82d90112401475686191ef617b43ab804b0d163e247c840b7a00a372c0f78199077a0a4c3748e690736186405b4175984e2af484185dd15922b1c120814d0b49018e60f8c27173620e41338bbb0b42424c6e581ef03320ef414986e91cd241b46148c170eee0b3c24a905518320e6c246891b0c3205d460f8c19123614d41a58c270eee2a1c5cd849106f20f642e582570cf2018c05782a70a8e29542c24175a00a02dc2ee81750ade23c447d8a9b030502de7b98f7b1f123e447ed8eb91b9607bc60f836506c20aa411b85ed0eae113c6f0804b0ed21a2c05b84f9003e027472b81c306ad077660b8c27092a30840e98075184e307c60b86c90d8a11f48498fdb0eee0b3c7738f731d72372c0f7836506c20aa40e38199077a0a4c37482370d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ba411b819d0e32043a016c2f11852308c24f8337069603440a880610a6e078416882cb00ee0dac0258031032a1c7c0164077984630a433682cd1caa0634751812f05260c345f78ee70dd208b416d8c1f06ca09148028eb901a20bc40a8800304f60b3c7ed906d00ee3f1c7b982370e323a8c61390550efa17dc24a82bf0112373407786ad0c3a136411080be833b11647c48674832712cc1d385cc81fb2f044eb83850c3e020a079c67509b21b6c09a40dd984e1df42b48b3f0c66037203bc19301e61734614853700062e7406882f103c22fbc30982e90a920b6c61181970c02106c3218be317d212b421481e50ad60ddc29f8c1f0a5201dc60f8a7f13961cf454f847304ca1a6432c87ef01fa098450f40f3832630a429b8c1b00062e744e581e117de09ec2e6854905b603cc0f08bef05e2184c61485a118460d2c24f8431015202dc32740f3970e106c32184ad03e215ac1888a7f184601841a5866d093e0ed460f85290ab20c5430389af0a72253c079419780c22fbc0f0854905b60bc43098c290a6e306c2d08bc1183e093c128819f07260be41a28c270cf2183c40b877d0ed5064e5f785310b99063e0a782bf0d9a12a407741758fbe0ec209cc385077d03be34f846501dd04d61678fdb0ece02fc30e82390d9a04d2087c2bf08c602fc087861d02ea18fa09acfe3046a04fc1c240ef826a04e407741838d8e04fa0bbc61d1fc605da0bfc235027d05de11a8239027f08c4233810f03da0ae409f90550a9d05d60ba82b882cb308c24f816506960e3412541758d3e04d20b1c14d0a6505860e28532829b05342264145828a11320afc45b0e9904b67ed82cf18460dd4081407f80fe3062084c1070e321d4c7f78ff108a208f437d40ed8eba1db205dc0ed06c6042204ecc1b184e146c27e870f0175007e00f809d025904960928676829f0b3c076400783aa0d347be8006829b07bc12c8198828b1acc2758748827f42341974139a1160b5a09ad08b065d045e7be85ec821f424c1aa410d8e12115a084c41f08ad041e162845682071c2422740fb883e113a076c41f08a503ae36c829c81d310942ff40e7884a3f42072c10f182d03060ce8c2880db01b460c40ab866230646f185a9043100460088bee807720e444d803a8147194c284408390721cc203fc64702fd004660e8c17184e308424a8c23185200441b585d7070901d6128828080d305dc0cc403586d614d424f85f1042a1454075812700ba00d41c8803080c70dac2eb85cc8097127c030836b048d00fe84090830aa21b9a016c2630b120f0a008c0111845009e5cd847d04cd004660e8c1700221254613401197de009c60c8011184200fc128824f185204342e64027804e0044610803f04a6305c2e68c1d184e01fc19a80ab1851009e01f80271832307460b81070eee309a013cc1d004e305c3bb8c26804f3dcc7738dcb03de308401f8ea3025e00b460e83f71cae079c1a986e9182e018c7c48675061a0aa411b8ead020e37840fa80751ef608ec2e68011184200fc129824f04a20e4c01689cb04aa074c60e8b9d17d22f8c60b8a910d7e3e247c88c270aaa255482a8f731dce372c0f78ea3025e0fdc72b81e706a61ba433a90050d06012c2f39093185241b401383c50a6a15ac32a80fb083619a41f98243026223c41e68a3503060d1c10d40638022308401f8253184e02ac614403f9842074c008803f190e097412d8083185100fe01f80a3184d012e60b86bf098500fe6148c21002200fc643825d04b601260e98082807f30842e6906d182e004412a8c1d005a030429a8c2103a6272c5ce8c1f0d062a4461389550eee1554222803f182e30746138777059e4154610801104aa00b40e99093200a2e747738f731d72372c0f78c1f06ca0d84154868315220fdc48d86bf00d2395c7c48be317d2130c02481f500c6079c30c8ec3045e064c1de87631ef61c342ee85ed1f2208dc11d804b0d163e747cf845d0ca206c44dc877b098e21ec47882a4807f306401f85770836190c55d8abd0caa1cd40a6870706221bcc0db847d082a123c084403f893e010c01f8102807300e421740c1805a307460b8c27139602ac25b40598d9203d2024cdcb03ce305c0fa8410805b0d740168c27183a125460b402d805a0044643825b04ba0e4c0e982fd185100fe614834b016e00dc218402d982e30740088c2706ba1254016803f17de028c1278251185204341c2403f805a30940838385005a127c60b8c1d184e12541ae81d317363094008825518520d2c01f86c90d8a11f413385a1086200dc05b8102807f00fc5f78ee6807f305c60e8c27092a039c1ae81d3002209545cd8c25005a307c07485a104ce106c39a8a87185214d432a8311018216242cc8f731d72372c0f7836506c23f1c82a8fdb059e01a40768de3183a307c614834b0a6a41b475c8dcb03de0d941b0909303a62e6c60b8a87002209547b98bef05e201840a28ee705520394188837d0726012409d80471d4607cc39a8519050e016428181cb025e1c7c2d081f905260584133822906b61ba455d846b084608dc7bd8753022e0b147e7870701821ae401f40ed83320ef43b184471bc641b484990050dd208dc162844f0c86149429081630b7205d430c80ec821b0e4c0e98535078a0dec311863701d6017416a82010c21028e0088255183a) (ReplayFast.packedGroup 6 0x7841c384d30df2118407240038b9a000c614803d03c2000c6138005184a187c276403d9836018c61140038b9a001461383d3184a017c60d8955185214dc0f0806917de000c0028c2707a630944e58b9d00be306c2988de118320b3453f8955185214dc8028ea303c200fc06b80db0c6e308c01e81b501c2066c17283c880d30c441428679037e108201fcbe917c63dcc77387771b9a07bc18682a9025e0f4c02f8e5703ce0d4c3748237183641546128b9d139606142388a7f12aa41b4614883906ca3f1416a82911d7206b426c866b0ea601a420d804704ce02f47ed8bb1166a041c33f82bf0452108c0768fe3084e1874077803f027d01a66128955173a146401e80f701c22d94078405f984a272c27382850499014630e845102fd0016002824518450016002808d00a200646114051800a309c5cd8c231852306c0f08bef0b9a1a142f2824f04a206d420d84b3063a1a9c06e40199852167c0cf81e101821d0406d805e802b035c03a40138886027a002c0051845003675c84eb023a00341de87630d55003615f8459026a02fc2a9861d0cd603bc00990812106154459884e2800b30a400680051ee6018a002c00d059a00540018c27173630a41a58c1f107214dc0028c1903c22fbc0288069083612d42598267063a00647e38a7f064e255409c85cd018619e42b18421041e06b4142806f017900660018c1f184e30a45f78ee7000a378427580511cae04741de87630dd2005400c82cf06ca3ae48368ea3005d01be09e82bb02fa0e2200ec4eb06c20aa411b811d0bc6177c00e4069801a00543b085cc80c30f9418b40518006307c5f78c291072309c5cd8015003200342e6853703c2134c1e281bf042a14bc24b8525040a099c18e86ed03be1684287863707b601ec05386ba801b00342e6401d9fb61c64802858f00a6154437281351f12154a006cc2718361df400a81e118520a6472a8003183e00645cd88390a6e2fbc26983c5042a106c259831d04ce0db414b85a1056201ec0288f7308fe064400680ad0a460f6c04983fd07d601c421e850b003901467e38c2917de3b9c0028de109d604741de87630dd20b3c60f83651d7241b40018ea3005d007626f82908033275c02383850836134a00ac5cd06d63dcc60f8365000a37842758eb906c22fbc77382a9002a0e4c614807f1d4604bc14986e9046e0b340308fdb183204ec613800310722e6c1be8637033616dc2d08267157616242cc853706960f1c1889055059e401483681e10a3200f4037852502de00647e38a7f064e255403b86e102520b941a18e5700a23e243728dcd0cea040c0098229057e19ac211855307c21d9c07380bf0972060a00ccc2906fa005431b8393033616dc2c4807f0a4a166429b834b078e01bc0b7836b1ee6307c1b280051bc213ac75c836117de3b9c1548ea3025e0a4c374823700c216840018c2717364154167900520da30640178e570efa03cc00c801d0932014c33584d9019e01a2079c2cf1fb60dac7b98c1f06ca00146f084eb1d720d845f78ee7055204bc14986e9046e1c640b7906d0006309c3be8de109d604bc14986e91736307c41c83651d72306448d8055098e12143728dcd1f1201a407940cf9b9a121402a407f80c230a400a83930276307c1b280051bc213ac75c8bef1dce0dac7b9831100060b3c8368c191836395408e83bd0ec61ba403b8fc71d4600ba016cfdb09d60d8415482370e32004c335858f00a6154435786e5083200b203bcc270efa2cfc53f83270aba08ca030c005183200541c9813b184e000c60f8839173630a41be8637033616dc2d082671576166c60f8c190e7a1fec2194055984e2cfc042849b0b4900be2758361055208dc08e9055184e401426c866b00a900561ef809301ae04dc1888003184e2e6c614834b059e307c41c8537000a30640f08bef0b9a340c5f48015083613fc1338577008e01ec03b82cd082e143c01b8435068217ac22182270cc2152c1fd802f0032046a00ac0d717de17345f483df026e30a41a582cf0a6e078428c803d002a307c0028003026e309c41c8c1917822a7c01386d700fd00560308014805f10f4220834b04d600bc24085ad055e0f0203bcc2718362cfc00a4061882e158c28785250a4200dc17980a7086e10d42458589063100561b58f73183e0d940028de109d63ae41b08bef1dce0aa4751812f05261ba411b831120aa309c802906d1852000c60d8e55023a13643358061184e1df42738015046501867e3805580a64204841855109e21b947ed811d09b219ac2c784eb06c20aa411b8103200a04d47c4855280a73f6c38c8753021d0136150804b8b4219ba016c75d0269005653f8be30c5a073c26b89ef002900165f78005183614c42e6400583c20014614853717de000c068802d1846033c61380fd183e064c0f885cc800b000c01689d7184630a40688bef000a106c1b68c2712962e6c0238c1f032604cc0eb86530b9a065c5c34005984600b46138005183e0e3c61140479782020a002cb3f00062e6c3be8be300c230a429b80d105e207845f78bc110720e1430985490a62084c5f482db00a60cfc24a829b013206c402686330c5a1384013800512a204dc4d7843f1512011c08a822500aa0f22016c1e117de00b42a485cc80633dcc60f8365200a3ae41678fdb031a0d84154812f0526)) (q (ReplayFast.packedGroup 6 0x2fbc77380031cd20e14613801700a6006c5f18be900be01243a882a91d76204c319809120da41543288b9b167e1df41c590051caa12542b483b7031a373416d86e30f561e9c295814d02a60b542d285ef03fa1bec068856d108e08dc2c78c191bc22a7c271869508e60acc1d081a11f8e06e40d6875d01d20b0c129818e812f14d41bd4059967e1df427684e7046619ec5b984ae8093204c319809100b2320c127826d04e2025c1af84d50091025e59f877d0ad20edc16d86e305aa0c741a28c2280bf309c00b8b9b167e1df409889510e660e8c20d85b11852308c1a586bc80a70f4c02f401b8ca22fbc00b8c27070a40140468c2920da025c06580910c66204c00d863317362f8c6818b3f0efa29fc4aa84e7036e02cc1d180b9134a308c5298a63050a26ec4db866d072a033c0928c1880373f1c00d906d1852005c0468bef070a014c0e9835f01b6030a029c003184e0214409863301220b3c82a8bef1dce2e6c5f48be3002e2cfc3be838b070a3dcc8028e691caa12542b483b7031a373416d86e30f5614ac0a6816302a60b542d282a901d603443748c191bc208dc32284e3123617441cc81b900a5006e00d81d306be036c31b80ab1845006e7b98ee7000639a43a882a91d760b3c7ed8b3f0efa0e2c72a84950ad20edc0c68dcd05b61b8c295814d02a60b542f781fd0df6034411b801b0212163c6f084e3018d032e6138b9b002e2cfc3be813112a21ccc1d1841b0b6230a4611834b0e7d02ae0558c28818f04d40d0875c818718dc61180ab81820bea04bcc29002e02345f78c27167e0e145ba825307ba12c4399836d09da0ee41ff84bf0262156c158857b0c6602ac0e983a90c260bb4104809701f2145c61140ab98522cfc3be83b70dc6308c06082fc80373b9c0b182a9046e1c640a98c191bc602ac2d4801b1d461d4c1a684f901da05da056c6330c2d016659f81310ab618cc0d980ad01a201262b68c19123601b200bcc1f1072012400b8bc10981005e60f8d030006309c042801714c618ec14240179ee639a41b28eb900162fbc77382a90efa2e6c41c80f11b9a05340cc87630dd208dc44e833908e217d40458be9167e0e2c8029055002e2da430d80c70809005e83680f71832378c23c80d10bf619ac00b8fc714fe255437986810c520e8c091811f01e5005e2c782cf1fb6373438c80530d72005c33281351caa10643ae4049983e2fbc613808510722e6c5f48be31a062cfc32880e301ba2f04072905500b2309c59f8d031736307c04280e301ba0394409863317de1df41c28c290092307c5e080c28093306406880ad0092308a02cc0471852106c55d80590c66307c042883917361df402a8a9f12361a6403886450c1a1b4c1fa866700da056c43080d10ad20b340e985e908de161c10283f880b3308c6138b3f183e039c7e38f73000639a41b28eb900163b9c1548de3028a1acc3b186e9046e3064023841b20da0e2c02c81d10d2e373430d8479114217ec335858f0ea63b9c7b99005019602240c7875d08463a8c36a405981a2204c3198b3f0efa0e14142812909b6016407a82d30fa20edc52688ef03a613544d481af06120bd40b385250a42081408840f780820152079c87b147609a2078c8f50e15039e53f81b714c6133414240e5983e309c59f8d031736021407180dd178220e45f48be30efa04c44a880ff0746080c59281190c5a169434b861b143e2a6427d40e3984a0f4c0c28a7f12aa0fba06ec65117de3b9c6818c1f06ca3ae46138b3f000639a4614906d01ba18cc07188130c6630a45f78b3f0efa0e145b480c31832034405680491845038e0718c191bc61acc0a287630dd2039c7e38a7f12aa06dc4d28c23062226fc07240e79ee6000c6f186b30ca240147c480031cd2002c15482371fb60b3c38c8675026a154c3358ea309b1039629a834b02e5038e00182cf1fb63dcc7348c1f06ca3ae400582a917361df4802805506060c9c6e68fc7033205343b186e9046e1c647c48f730cea04d42a9866b1d461362061cc1f10722e6c3be805501861c4c61140dd984e41b41678f73000639a460f83651d72002c5f78ee7055202145cd8d03167e1df480281310bba254482a863d07462dd410181190c6a18b46e685a5033205343b186e9046e033c7e380530cd63a8c26c40cf94fe19ec4fe40c3983e246c0bd40ad967e1df420b8569076e1b8c17140498a6a12c412e825b06f6012437183b6813f2ea453f89550421026639280d105d6094c15187230dc606ea03fc0bb1fb601dc00a8017060101ee2548014803f1d9c00f80e880df066403786b280ef3f6c3b3810d002a187405f84271f8a1b3a01dcc1f06ca3ae4005818d07560ef43b184470dd208dc07d80150c3a13e43b380e90ca2106401d8dcc80eb226c29485ce80e30a54144828480df373414a8de280d307ac0f48454807b1acc7348c1b1caa0e2c2f185fa803306341d58ea309b10016010828f01c61872001cc23000600146128c2712aa173429e81e10c3e08ac1b68c1a802b0afc0774003800a309c1e9805f1836308c5f78003183e0b3400a80188007001461281e1184e000c2e4803d0c3e30a41b884ed183500f66148537000a309461389550006037c2e48b9d03c2272c3bb831314fe0f4c238809900be306c1668069007a106c05e867906f2308a01ec5370b92) (ReplayFast.packedGroup 6 0xb653f8955017900666138c1f004630a41a582cf0002306c1c290550a6a2fbc773906d10722e6c68181d306ca3ae472b8f73000639a439a8511062200b41c280011836074c6138c1f004630a429a851106220c2429285210e6a0b3c7ed90551ee6000c73483651d72002c5f78ee7055241b41668e57200a034427b835909aa127c17a8ea3014e07140218293016e1ba42c482370b5a17f461983d507da0f447c486f30cea3f1c08181350062154c35780190cd500b660c8de1005a309c0118b65070a000460d81d3183e30a429a851106221cd47b980031cd20d9475c800b17de3b9c154906d1072395c60c8de11236134435981450ca21d8c37482371d460b3c82a8f73200a1364017866b1f8e163c53f81b71f121774014402d92361acc0a285770ec602041e5840d0dd205f415d85010a9a007437e8fc68053154c03b40238046308a013cc1f183210cc132859a804b307c3c284c700ea246c3124023870a000460d81d317de19745b48b75183e20e46138b9b059a1cd401184c11852196c29a837d06ee0604378818709ee06b42b6806d0a02104a011c3850002306c0e98bef0cba2da40b58c1f059a0f743898c290cb60d2c2c9837d06ee060437886ed09ee12fc0d680a518320bdc05785ab08621dcc21e8073075a0e74022823f00fa0194104402188420a1200fca7f12aa039c38281cc802f3ae460f8e691caa125419540019846005c8368c2700a641545f78ee7173600042a88b3f0efa000c1c583851ee64014734801f002e41b46148c2700a641545cd8d0317de009c000855100422cfc001838b070a3dcc8028e690936008c24d8017184e014c5cd8001167e0e1420d847d026e0092011c4ed0b4e00b47e38137051237340cc8023008e017c72a835f0092036c31b401f9832378c2d480d100521acc0a2835f1d461ce472a849506a6178c6e686e902be0d441a682370b1e1d7400f80591f8e29fc4aa84e709da073c2d2841b026e009202fcee702c60aa40a685ef0dd208dc75d81530df6163c3a9805908463a8c36a40598eba03b40a7807a809314d40e9830906f607fc36e4025985214d42cf8605004900ee59f847d09b618b435a402d814604a2014c2c70131009e0008c27002e2cfc3be838517de2e6c0298c231852167c0468095011e19b429a80c11832085424d8025083618dc33185a701b61d94329816d05a90096614853500360dec17285f105620bba011cc290b3e2e6c04a808f167e2dd425885010036308a000c017184e2cfc1c28c1f11361e145f78b9b107214a40118bc1099e1cf420481ad18321a5c26a80d10b9e0b0437181eb0d6a18b423e80790002009a011cc271736307c00b8839010a2fa45f18d0307ce1df4012801717de309c5cd8d030efa0e148028023183e023c04a83e70b62145c6114023a0aa008c60c8de3184603442d48b9b183e20e42948ee7000641b461487850aa200840a080950696127c01481d300ea1cdc0d440299cd2051435987630dd20b3c7ed8eb9183e0e2c7b98e55092a00f46e6866b083200b42c7875d00763f1a012cc2507a6061453f8955050a141c08f840f0e59008e60f87851236015419280c50dbd006e614853504f9005e001838b184e0e147b990051cd2005c5f78d0317363b9c00d808b0bea11c402c809f004a3f1c836905500460344175835f00923a8c72a8495038a05840c68dcd055214ac0a9835302be1ba422487530c420afc0148b9b167e1df424d80410b4a11f442287a704ea17dc133817d05b61c8c2d082d504a217c41a28c228053378c1a680ed0896187407786b90052127c6114023984e005c00d805917362fbc59f877d070a306454f849b0d1e01042d2884500460d7c2b680d30566036420240239ee62fbc77380031bc21acc2758c270efa2e6c00d8c1901ee1a2473481450bde1ba411b8b3f093601042d287a708fa09d40be88451d7601643478a9f20aa005c8368c29013e3f1c04580250136090c68184710bea2fa45f1838b200a395424a803d1b9a19ac0d0875301da1884225861d0046309c00d877d1736306400b8b3f093601042d287a708fa09d40be8c29096216542db8c228047005413386b9037216841598c230ada008c046857c80b3340c6138b9b003611c400b8c2900b219b46114059802e30a42cf90551a06309c5cd801b08e202341678fdb0136022c12185f517de3b9c59f877d00060e2c1c28f73200a39a460c8de10936010407b84eb0d6605142d2847d1d7617bc34484e70f4e09d43748fc702fa08dc38c82bf00b20d7c06d87411845016683682cf1fb63dcc7348e55092a00f46e6866b03421d4c07680bf1fc6187411a813f0c4e308a024c77d070a2dec12987230bed006e5f78ee717d22f8c00b80030716309c1c28f73200a39a4328905500a6006c614906d00be02440248751055202ac16681d306be034406b856d01b630646f08637153e126c27186b3028a17bc374823700b2000c1c2835f01a230643228c2901ae036c31b81d317362cfc3be8b7504a616541b68613129606b426283a10d2a169426d813b04ea02d418e817d057a019c32a405980b23f1c05982890d2a1bfc6e683a1037207240d686fb0586163c3a9824f031e154c04b8f868167034460c849b17362cfc3be85a508fa04ec42287a704ea0c74133817d0b420d1461140ab9ee6))) (q (q (ReplayFast.packedGroup 6 0x5a400a401d811a0dbc2f8401b86de01a2006c3850002308c1b585d718510016000800518360e14611836b0bae30a2002c005184e309424d84e70019003e20d81c11851001e5ce8c1f064e1df4003836b010a246c6148063075e12c42b582330c8e157c00785b3183e20e40058130801f0c3c28b4007983e02143d58716800b0004611800f000a00046118c271852018c00387ab0f4e0032007cc1b004900363be8c25173a0f4c3af4007984a272c1e9800f09da2aec01d40058002308c01480231846306424f80d1184a3b9c613800d07d200142de85b51852167c1c1801b083613b2002cee7000639a46f181450d6630646118023184e003475183530dd2127c05880a1093203441f4838b1fb600041ba85a91f8a309406a900506be39542f1815f0892007475d8005069e042c12a85da800b37341a6811720da116482a810700ee005400280068053306c012c06318510076751838b184a1b0c8368dcd20aa0d3408b80771f121b42006c5cd000203540018e691bc6051414986e9183e0d9475c8c251852018c01e866b089239542f1905520da0e2c7ed8c1900420dd42d48fc5200a3a8c36186d51b9a108c00381170ece02ec366801d057e3f8c00685af00a1008e6118c19000230a42e0802106d614d41d7821502c9003e3be8c25167e29fc4aa800f0209008602e8372803f23d42828332803b01fc3bc8076801f02b460d400d893e03446148c1f10721264044815500ae22740a480cd028e18dc057804d0c35002e15d804b09a100060008c1b03a6002c1c28c2917de0d7c06b80db0185002e60f80011836309c1c281d3001a30945d4800b013e27040078c25175227041c2801d03a6307c1c2840710722da4012401d803e15ac61181d3070a0c242588c28801f2fbc02388391782106c55e802501c61cd4611400b984e00346128fc50002000c7348c1f06ca3ae40058e57031a3dcc802800f011e154428e83ab089a1d8c22380210002003c613800d184a25545d48c1b03a60e1400e8c2280432fbc3bb906d1dce37343748153046e17ec335858f0ea6415403f875d08463a8c36a401f984a255453f8ba901c20c443a28c22803b007439a84b1185100761728516801f003460f801d001e308a00ecc23184e30a441c8d0317de30945d480011836074c16683850a6a0d2c00e81d7093e13dc00c856b0e6a190c31b8577007100766138c290a6a000460d83851a062fbc0e982cd200a30646f0801d0e6a19e425a84b306220c74751803e803b309453f864b12aa2ea407080e3157a008200ccc2514fe192c4aa8ba901c62af4210400f984e0034612895514fe2ea40008c1b03a60e146818b750c960f8c39a842101c500366118c1f00462fbc6138c2910722e6c5f48be31a06000460d81d3059a0e1429a800d1782011c012841b15762af432187350a22148429283110032034427b835909aa0bd4007802317de3b9c0018e691a0600341c280011836074c6138c1f185214d4023841b0a220c44037844d0ec61ba47b983651d722f8c5f48b9b10722f040128abb157a1cd400c8ea309b219ac2c782cd01a21cdc26a82f506b2002c15482370c861494260865120aa41b472b900500e204ac1fa86151b9a007c44c81f702a63f1c0a18e7b033a1b5400e400f9852029c00780b707be00dc339400f814e127c21685890bfa16b4619800f028d007621180588033307c41c8bc109823064013891b153e1cf41fa859b0c8a1fe43ef817d1132227c0d88a7302620a1c53d8b3102b900360008c1b070a309c60f80231852415429a8bef1dce41b441c8b9b03a60d9475c8e57031a0b347b980031cd20b3c1a5800d028214743bd8785004a0eac2d08b65089a1d8c1fd86e91666006c1e784b50966069418e81a703561cdc148818b060a0c940578431093e01cc6f082b5003a016c7e3872903120832006cc27183e30a41a588391736340c0008c1b0032106c25a84b30aee003424f86f7015210c2006cc1f0046309c68180190836020c5d88bef0002306c0e98c2909660e1425a86ed173620e42bb82cf0a6a3b9c8368be917c60d9475c8e571ee6000c7348c191bc21acc0a287630dd2003444e868d00522cd433c856506fa0e4c1ed80371d4610d401783691f8d00a60118c190082000c60f80011836074c1c282cd184e30a425984b5063a1cdc41c82bb0f160a141a58b9b1a06106c2bb853502fa0f3c5f78ee71cd237840a286b30ec61ba4167906d06ca3ae472b8f73005204f40458c19083614d460d81d3059a29fc4aa86f3052e0e04370841d09e21a9437a820707ae00cc01584ff02f217142df80c880533f1c751802e801b3dcc0018e69183e0d9475c800b00462fbc77382a91bc2051435987630dd208dc60c80011836074c1c282cd184e30a400c84b3096a0c7439b841b059e3f6c82a853520da395c802865100520c445298a630cf23e2433a810300423f1c00684591b9a02fc191803080533dcc0018e69183e0d9475c800b00462fbc77382a91bc2051435987630dd208dc0008e570bc6306460d8c27185200641c284b5173620e4681841b0aee194460f8c2906960b3c7ed90550a6a41b45cd81d306ca3dcc8028f890cea040c016837d07260f6c0098ea3011209bc0af8028805b19e40168fc7001a373454380610cc100c630e85dd002900864aa83270041) (ReplayFast.packedGroup 4 0x3e611800d18360004002847f185214d46138b9b004a20e400a80d1070a003c0008c23002a00846148c27004a0014336847b008e106c011400f802e306c0008c29184e2e6c29a89d7008e106c007827f167e07c400e8001184e306c41c8b9b123607640be85231852309c59f80d10a6a11fc1b780350b6e0a1c00f80930b320e0c089401d8a3e148c29a836b042a00840688c2708fe127c1a5836f006a0f6c00f8093072e02a4089829f0296055c19b8321014e162421d4017893e0d2c1b78035012602a40218431088216842cc8267001e09fc59f85230a3e007c2fe8112802b009441c8365001a306c0008c231852309c3be8b9b20aa14d48368375000639a472a818d07160eac22680051dce03548028c191bc2178c07586e9002a00046118c29184e009441c8b9b0a6a0dac0028385042a005c20d84b304ce0c744418339003a0b5200bc0010a6a00740f840159d7200f43358449167e01547c4808713c216ec19386a91f8e11641c280151832246c41c8c1b0efa07641fa8047004e218413f8174802b04b409a80bf0da2187400a8016804b308c614853500020dac1c28215004a12cc18e841b183e003460d8c27000a0db44cd856905b6007416a4025870a307c0008c23185214d4002801d03e1008e614853506de02343028126802b)) (q (ReplayFast.packedGroup 3 0x308c00780090006003c2e0800118460dac002808d002a0bfa001cc1f10720f742e0800106d611fc0018c290c4e145c29a83af05fa0d9c25887470696164c0278c27042a147c00d80150302004c0d28c19012612fc0d380071236087c035800b01f213ca00ac1eb03d204042f84009801a306c0008005001e19342e08c2306d611fc6148535075e0bf41b384b10e8e309c10a856b0a46147c2f985f103022e6c124831d0126068c25f8017107202145e0808d09820054004811311ea178455d809c802f00140078c23183e1704000836b18520d9c17e808d0be100260ac8157024217f42c68008802b2f0460c87130e79) (q (ReplayFast.packedGroup 2 0x14001877b08361ca41e24007984600041228c2506f217244e58c290a6a309c002841b000619e40038c1b06e20062003cc271846000412284ed1849000e6138c230002091406f81d3000500166138c23000209142e483790a6a037c1dd86550007000c60d847500a5000e1bc817080032fbc002800d1836) (ReplayFast.packedGroup 0 0x17de308460e8011184600041228c25000e17241bc8c29184e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808044008006000000080000000000000000810008000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808044008006000000080000000000000000810008000000010000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808044008006000000080000000000000000810008000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 87, 100, 107, 175, 205, 206, 219, 230, 234, 243, 251] 0x808044008006000000080000000000000000810008000000010000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
