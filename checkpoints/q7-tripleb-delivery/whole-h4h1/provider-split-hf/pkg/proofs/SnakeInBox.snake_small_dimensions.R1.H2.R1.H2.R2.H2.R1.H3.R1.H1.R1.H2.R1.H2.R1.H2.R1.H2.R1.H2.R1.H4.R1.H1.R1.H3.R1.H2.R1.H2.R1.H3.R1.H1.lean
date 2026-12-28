import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1d61ec35863) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xa611421803) (leaf 0xf05d9256)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb8569236)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12363f272)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xde19c27847)) (.fork (leaf 0xfa1d432855) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x10a60d264)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x124898)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1418d2)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19222424809)) (.fork (leaf 0xf61d439833) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xd212423809) (leaf 0xfedf63ea)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xc8589310)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x132e5e27c)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17a2ec568ab)) (.fork (leaf 0x104a07) (leaf 0x63e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x114e2226a)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe3dc024e)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x148689288)) (leaf 0x1de33c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 25 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 22 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(prev h 6 7 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(conC h 1 (by decide)),(finish h)⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 28 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 14 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x6d05a)) (.fork (leaf 0xfe1bc35867) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xf8dea25a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc157b2f4)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13c848)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023c440871)) (.fork (leaf 0xee19c2b837) (leaf 0x15687c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x10fe18268)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xdd5b3364)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x14267d4f8)) (leaf 0x1e23b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xea1941a825)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x103e003fe)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x122894)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x137e6827e)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ea3cc728e3)) (leaf 0x15226444809)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11b62f26e)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1298a2)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x14d693524)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 27 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 12 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 23 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 38 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x87)) (.fork (leaf 0xe21b43282d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf45e1258)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xbd5732e4)) (leaf 0x11018f)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x126e46274)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xba16c2a853)) (.fork (leaf 0xf21dc33857) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10d613266)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xdb5af24a)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xd619431823) (leaf 0x142854)) (leaf 0x1de3b47586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e61ec39853) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x101dfc260)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x121812)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x134e624c2)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3946a8c5)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x11762744c)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe65c5388)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1458da)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 19 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 3 6 (by decide))⟩,(bitC h 6 1 1 (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 33 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 26 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(inc h 12 3 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 29 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 15 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xfbdf03de)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc4d82302)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x13d8ca)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x17a2d44e895)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x111e1c436)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xe0dba24c)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x145683504)) (leaf 0x1e23b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xee1cc1b833)) (.fork (leaf 0xfa1d439855) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x107607262)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x123896)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13a66d4d8)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xb4561234)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x11f637270)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0xecdd2254)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1478de)) (leaf 0x1f23dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 5 7 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 27 7 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 13 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 39 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 1 2 (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 31 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 17 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xda1ac3282d) (leaf 0x1498e2))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xf25dd256)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xba56d236)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x125643274)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ea1d432855) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1338b6)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xd95ab248)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13e675282)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xde13c1780f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xffdf83ee)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xca58d240)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x133e604be)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3cc5a8b3)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13683c)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x128820)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x14968b288)) (leaf 0x1e638c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 18 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 2 7 (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 33 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 11 6 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 7 4 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 43 6 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x610a212422843084)) (.fork (leaf 0xde1ac2782f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xce12423843) (leaf 0xfadee25c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc357f23c)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12ce52278)) (leaf 0x1be35c63857)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1021e43a869) (leaf 0x15787e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x110e1a432)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xdf5b736c)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x144681286)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1622b41882d)) (.fork (leaf 0xf21d439865) (leaf 0x150870))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x105e04262)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xd1d9c336)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x140850)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb255d2b8)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1388c0)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0xeadce252)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x14fe9828c)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 5 4 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 35 5 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 27 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(prev h 13 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 24 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 9 5 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 0 5 (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 16 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x5d03a)) (.fork (leaf 0x1da1b43284d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xca15424845) (leaf 0x12d82a)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xbf57723a)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x128e4a276)) (leaf 0x1be3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x20238440861)) (.fork (leaf 0xee1cc2b837) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc214427849) (leaf 0x10e615266)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xdc5b1360)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x14167b4f4)) (leaf 0x1de3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x14227c1081f)) (.fork (leaf 0x1e61cc29833) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x102dfe3fa)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xce595242)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x136e6627e)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b235c6a8d3)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x13783e)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe75c738c)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x14c691520)) (leaf 0x1f23d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 34 4 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 26 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 12 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 41 4 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 23 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 8 5 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 38 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 15 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 44 5 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x18620c21803)) (.fork (leaf 0x1021c437851) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12f82e)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xc6d8623e)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x130e5a27a)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x14227c4e89b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x2b9))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x113e2026a)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xe2dbe24e)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x146685508)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xba15426845)) (.fork (leaf 0x1ea1d439865) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10960b264)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xd5da4246)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x13b66f4dc)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb6565234)) (leaf 0x3183305609011a2284200c)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x12163b272)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xee5d53a8)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1546a128e)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 6 4 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 28 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 14 4 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 25 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 10 6 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 39 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 1 6 (by decide))⟩,(low h 70 [69, 72, 66, 86, 102, 6] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 46 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x110a1f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xf15db256)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb956b236)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13a8c4)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xa213c2684b)) (.fork (leaf 0xfa1d42a835) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x10ae0e264)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xd85a9248)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13de74282)) (leaf 0x1e23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e61d439863) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xb212422809) (leaf 0xff5f73ec)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x120890)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13365f4bc)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x17e2ec578ab)) (leaf 0x1021f43685d)) (.fork (.fork (leaf 0xe615429843) (leaf 0x11562326a)) (leaf 0x1de37c688cf))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe45c124e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x148e8a288)) (leaf 0x2023c4748b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(conC h 7 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 18 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 2 5 (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 25 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 11 4 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 22 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 62 [64, 54, 46] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 28 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 14 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 43 5 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x79072)) (.fork (leaf 0xde1ac3382f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x105145) (leaf 0x12e82c)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x11e88c)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12be50278)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x110619430)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdedb624c)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x142e7e4fa)) (leaf 0x1fa3b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xde19c17827)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1318b2)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xd159b244)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13866927e)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xb155b2b4)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11c63126e)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe9dcc252)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1468dc)) (leaf 0x1ea3cc72875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 35 3 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 27 4 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 13 3 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 24 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 9 4 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 38 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(prev h 0 3 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 16 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x5602c)) (.fork (leaf 0xfa1b43282d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf55e3258)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x11d80a)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13b8c6)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xbe16c2b853)) (.fork (leaf 0xee1cc33857) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x10de14266)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xdbdb035e)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xe619431823) (leaf 0x140e7a284)) (leaf 0x1da3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1e61cc31853) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1025fd3f8)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xcd593242)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13f8ce)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1a233c668cb)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11862926c)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe6dc638a)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x14be9051e)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 19 6 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 26 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(prev h 12 4 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 41 3 (by decide))⟩,(up h 117 [118, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 23 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 8 3 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 29 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 15 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 44 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x12620c09803)) (.fork (leaf 0x1021c43786d) (leaf 0x14c868))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xfcdf225c)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x11f88e)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x12fe5827a)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x17e2dc4f897)) (.fork (leaf 0xfa1ec3585b) (leaf 0x2b5))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1358ba)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x12789e)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x145e84506)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1722dc1c837)) (.fork (leaf 0xea1cc32855) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1328b4)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xd4da2246)) (leaf 0x1ba2f44e895)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x13ae6e4da)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xb5563234)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x139842)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xeddd4254)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x15369f28e)) (leaf 0x1fe3dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 21 7 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 78 [74, 94, 110] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 39 5 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x85)) (.fork (leaf 0xda1ac2682d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12c8a8)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbc5712e0)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x125e44274)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1a233c2884f)) (.fork (leaf 0xf21dc39867) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x10ce12266)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x12581a)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13f677282)) (leaf 0x3d03e0780e91cc32054068))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x7e0dc0f817)) (.fork (leaf 0xf61cc31833) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x130830)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xcb58f240)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1346614c0)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba354668c5)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x116e2626c)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xe5dc4250)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x149e8c288)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 3 4 (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 33 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 26 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 40 7 (by decide))⟩,(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 7 6 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 29 3 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 15 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 43 7 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x640a813024043084)) (.fork (leaf 0xde19c2782f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xfb5ef3dc)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xc3d802fe)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12de54278)) (leaf 0x1ee35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1021e434839) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11161b434)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xe05b924c)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x144e82502)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x720dc1a833)) (.fork (leaf 0xf21d439835) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x106605262)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xd2d9e33a)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x139e6c280)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xb355f2bc)) (leaf 0x19a2744688b)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x11e635270)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12a824)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x150e9a28c)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 5 5 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 35 7 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 27 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 13 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 24 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 9 7 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 39 3 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x6704e)) (.fork (leaf 0x1da1b42682d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xf7de825a)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xc05792f0)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x129e4c276)) (leaf 0x1ee3646b8c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xea1cc32863)) (.fork (leaf 0xfe1dc33837) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x134838)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xdcdb2362)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x141e7c4f6)) (leaf 0x1d632c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xda19416825)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1035ff3fc)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xcf597242)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x10615d) (leaf 0x13766727e)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee3cc6b8d3)) (leaf 0x15224444809)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11a62d26e)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xe7dc838e)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x14ce92522)) (leaf 0x1fa3d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 20 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 4 5 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 34 6 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 12 6 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 23 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 8 7 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 38 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 30 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 15 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1322240c809)) (.fork (leaf 0x1e61dc3a873) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xa212423809) (leaf 0xfe5f525e)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0xc758730c)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x13e84c)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1da394568a5)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x2bd))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11462126a)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe35bf24e)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x1448d8)) (leaf 0x1fe3bc758cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xea1942a845)) (.fork (leaf 0x1ea1d439835) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x109e0c264)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd65a5348)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x13be704de)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11b806)) (leaf 0x10f18d)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12263d272)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12b826)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1488e0)) (leaf 0x1101f7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 22 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(prev h 6 5 (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 28 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 25 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 10 7 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 39 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 2 0 (by decide))⟩,(bitC h 5 1 1 (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 47 1 (by decide))⟩,(bitC h 58 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x10ea1b)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc611421803) (leaf 0xf0dda256)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb8d6a236)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13a844)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xee19c2b847)) (.fork (leaf 0xfa1d432835) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x10a60d418)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xd7da8248)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13d673282)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xda1341680d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xa212422809) (leaf 0xff5f725e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x120810)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13365f27c)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3ac568ab)) (leaf 0x1021f43d83d)) (.fork (.fork (leaf 0xb615429813) (leaf 0x114e22442)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe3dc037e)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x148689510)) (leaf 0x2023c4778d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 25 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(inc h 11 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 40 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 22 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 62 [61, 64, 30] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 28 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 14 6 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 43 4 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x72064)) (.fork (leaf 0xde1ac3384f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xf95eb25a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x11e80c)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x13c8c8)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023e440879)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe214427811) (leaf 0x110619268)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12681c)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x142e7e284)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x7e0dc17827)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x131832)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xd0d9a244)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x137e684ce)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb0d5a2b2)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11be3026e)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xe95cb252)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x14685c)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 9 3 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 38 6 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 0 2 (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 16 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x4f01e)) (.fork (leaf 0xe21b42682d) (leaf 0x14a864))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xf4de2258)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xbdd742e6)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13b846)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xea1cc2a853)) (.fork (leaf 0xfe1dc39857) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x10d613424)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xdbdb024a)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0xe619431843) (leaf 0x1428d4)) (leaf 0x1da3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xee15c1b817)) (.fork (leaf 0x1e61ec39833) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1025fd260)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x121892)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x13f84e)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be35c678c7)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x117e2826c)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xe6dc6250)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x14be9028a)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(inc h 19 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 3 7 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 26 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 12 4 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 29 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 15 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 44 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x11620c05803)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xfc5f13e0)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x11f80e)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x12f65727a)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ba3544e895)) (.fork (leaf 0xfa1ec3985b) (leaf 0x2b3))) (.fork (.fork (leaf 0xe214426811) (leaf 0x13583a)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x12781e)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x145e84286)) (leaf 0x1fa3b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1722d41c835)) (.fork (leaf 0xfa1d439835) (leaf 0x151872))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10760740c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xd45a1246)) (leaf 0x17a2744a88d)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13ae6e280)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xb4d62234)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x11fe38270)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xed5d3254)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x152e9e28e)) (leaf 0x1f23dc798b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 24 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 10 3 (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 39 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 1 3 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 31 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 17 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x5)) (.fork (leaf 0xfa1b43582d) (leaf 0x159eac292))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12c828)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xbbd702de)) (leaf 0x19e2bc4780f)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x125643484)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ea1d432835) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10c611266)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xd9dac248)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13ee76282)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xea1541a815)) (.fork (leaf 0xf61cc31853) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1005f93f0)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xcad8e240)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13466127c)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee3cc5b8b3)) (leaf 0x1021fc3d86f)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1368bc)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1288a0)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x14968b514)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 71 [87, 103, 7] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 33 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 26 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(inc h 11 7 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 7 5 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 37 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 63 [64, 61, 55] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 43 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2402803004003004)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xfb5ef25c)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc357f2fc)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12d653278)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1021e434859) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11161b268)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xdfdb824c)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x144e82286)) (leaf 0x1fa3b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1622bc1882f)) (.fork (leaf 0xf21d439855) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x105e04406)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xd259d338)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1408d0)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xb2d5e2ba)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11de34270)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xeb5cf252)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x15069928c)) (leaf 0x1fa3d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 5 4 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 35 6 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 27 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 13 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 24 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 9 6 (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 0 6 (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 16 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x6604c)) (.fork (leaf 0xfa1b42682d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xca15426845) (leaf 0xf75e725a)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xbfd782ee)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12964b276)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xd219c32863)) (.fork (leaf 0xfe1dc33857) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe214427849) (leaf 0x10e615428)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xdcdb224a)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x141e7c284)) (leaf 0x1d638c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x7a0d416825)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1035ff260)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xced96242)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x136e664ca)) (leaf 0x1c237c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3cc6a8d3)) (leaf 0x13224444809)) (.fork (.fork (leaf 0xb215422815) (leaf 0x1378be)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xe7dc8250)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x14ce9228a)) (leaf 0x1fa3d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 20 3 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 4 4 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 34 5 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 26 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 12 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 8 6 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 38 4 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 15 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x12222408809)) (.fork (leaf 0x1021c436851) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12f8ae)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xc758723e)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13165b27a)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x17e2ec4f89b)) (.fork (leaf 0xf61cc3585b) (leaf 0x2bb))) (.fork (.fork (leaf 0xae15429843) (leaf 0x113e2043e)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xe2dbe37a)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x144858)) (leaf 0x1e23bc758cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xda19426845)) (.fork (leaf 0xea1cc2a835) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10960b414)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xd5da4346)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x13be70280)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb6d66234)) (leaf 0x10e18d)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x121e3c272)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xeedd63aa)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x148860)) (leaf 0x3ec3f87c0f71cc3585b076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(inc h 6 5 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 28 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 14 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 25 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 10 6 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 39 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 1 7 (by decide))⟩,(bitC h 5 1 0 (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xda1ac3284d) (leaf 0x149862))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf1ddc256)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb9d6c236)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x124e42274)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xba16c2684b)) (.fork (leaf 0xea1942a835) (leaf 0x153876))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x10ae0e41a)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xd8daa248)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13de744e6)) (leaf 0x1f23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e61d439833) (leaf 0x14d86a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xffdf825e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xc9d8c240)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x133e6027c)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1de3ac578ab)) (leaf 0x1021f43683d)) (.fork (.fork (leaf 0xe615429813) (leaf 0x115623444)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe45c1380)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x148e8a512)) (leaf 0x1ea3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 18 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 33 3 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 25 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 11 5 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 40 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 22 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 7 3 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 37 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 62 [64, 54, 30] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 28 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 14 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2102202402803004)) (.fork (leaf 0xfe1bc3582f) (leaf 0x160eba296))) (.fork (.fork (leaf 0xae12423843) (leaf 0x12e8ac)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc2d7e23c)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12c651278)) (leaf 0x1be35c69857)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023fc4087f)) (.fork (leaf 0x106a0b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x110e1a268)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xdf5b724c)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1438d6)) (leaf 0x1da3ac728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x620bc1682b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x105603262)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd1d9c244)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x1386694d0)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xb1d5c2b6)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x138840)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xea5cd252)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x14f69728c)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 5 3 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 35 4 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 27 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 13 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 24 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 9 5 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 38 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 0 4 (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 16 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x5702e)) (.fork (leaf 0xda1942682d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf5de4258)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x11d88a)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x128649276)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xf61cc2d853)) (.fork (leaf 0xee1cc33837) (leaf 0x15587a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10de14426)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xdc5b124a)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x14167b284)) (leaf 0x1de3ac658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e61cc31833) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb613425843) (leaf 0x102dfe260)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xcdd94242)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x13666527e)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1da3ac668cb)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x118e2a26c)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe75c7250)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x14c69128a)) (leaf 0x1f23d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 19 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 34 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 26 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(inc h 12 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 41 4 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 8 4 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 38 3 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 29 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 15 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14620c11803)) (.fork (leaf 0x1021c437869) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xfcdf23e2)) (leaf 0x1171b9))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xc658523e)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x13065927a)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be35c4f897)) (.fork (leaf 0xfe1ec3985b) (leaf 0x2b7))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11361f26a)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xe25bd24e)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x146685286)) (leaf 0x1da3946686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x20230440841)) (.fork (leaf 0xea1cc32835) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x108e0a264)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd55a3246)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13b66f280)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb5d64234)) (leaf 0x19a2744680d)) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1398c2)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xee5d5254)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x153ea028e)) (leaf 0x1fe3dc798b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 21 7 (by decide))⟩,(bitC h 27 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(inc h 6 3 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 28 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 14 3 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 25 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 10 5 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 39 6 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 1 5 (by decide))⟩,(up h 70 [78, 102, 6] (by decide))⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x7)) (.fork (leaf 0x1da1b43584d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xca13422843) (leaf 0xf3de0258)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xbcd722e2)) (leaf 0x10d18f)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x126645274)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xb215c2a853)) (.fork (leaf 0xf21dc39857) (leaf 0x154878))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10ce12422)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x12589a)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13f6774ec)) (leaf 0x1181e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e61ec39863) (leaf 0x168eca592))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1308b0)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xcbd9031e)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x134e6227c)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da394668c5)) (leaf 0x2022043c871)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11762726c)) (leaf 0x1de37c6784f))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xe65c5250)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x149e8c516)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 19 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 6 1 0 (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 33 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 40 7 (by decide))⟩,(bitC h 51 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 7 7 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 64 [60, 56, 128] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 29 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 15 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 43 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de1bc3384f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xfbdf025c)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc4581300)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x13d84a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1021e42c839) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xc214426811) (leaf 0x111e1c268)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xe05b9370)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x145683286)) (leaf 0x1da3ac6686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xea1cc1a833)) (.fork (leaf 0xfa1d439865) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x106e06262)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x123816)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x13a66d280)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x11a804)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x11ee36270)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x12a8a4)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x14785e)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 5 6 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 27 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 13 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 39 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x6a054)) (.fork (leaf 0xe21bc3382f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xf85e925a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xc0d7a2f2)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12a64d276)) (leaf 0x1b235c63897)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xee1cc33863)) (.fork (leaf 0xfe1dc2b837) (leaf 0x185703604))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1348b8)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xdd5b324a)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x14267d284)) (leaf 0x3e8770ec1d63886506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x15a29416825)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x103e00260)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x122814)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1376674cc)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1da3ac728e3)) (leaf 0x19224444809)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11ae2e26e)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x129822)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x14d69328a)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 4 6 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 34 7 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 12 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 41 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 38 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 30 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x15222414809)) (.fork (leaf 0xf61d439863) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xb212423809) (leaf 0xfedf625e)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xc7d8830e)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x13e8cc)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x10317b) (leaf 0x2bf))) (.fork (.fork (leaf 0xb615429843) (leaf 0x114621440)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe35bf37c)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x147e88288)) (leaf 0x1de3ac678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xbe15c27847)) (.fork (leaf 0xf21d432835) (leaf 0x152874))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x109e0c416)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x124818)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x141852)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb7d68236)) (leaf 0x15e27c4888f)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x122e3e272)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x12b8a6)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x1566a5290)) (leaf 0x2023e47b8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 22 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 6 6 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 28 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 14 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 43 3 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 25 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 71 [72, 79, 87] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 47 4 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd061a088208a7b11ec29dc17508c114de23d84608a67206c35a88d50d65149e64783a51921148e44b83468a3b147440945218c22183c1c245158e06145228ec5971172166228dc7f710611466306860b0709145e44a83408a2b1c041c2414f829e205a289c33f1041143e36f86e1106114361a1882089f71fc43fa883089f319ec3f0877a89d70f2c44183cc89d32074144888105090a26144881c89cf0e9425844e58b86208a271c5d11029138622f882489bf19c435a44dd902e040c212814489b7040c1e244d9861e0c2c1c341498292205a26bc6e30dba0e2226ac39709a7125c22d44d18e5e134216bc2d505ae0e02268c7310711133e24c808b0375132e4398616898f126422d44c58dea1be41c244c385a60b441c044af8dae2072256c2c3057e0e02163c2c7058a0e02255c28f052a0e1a254ccb119810eee1dd8b00894b0eec57f449b87762bf2248c3bb15f5122e1dd8af887530ea450b448987522852243c3a91425120e1d48a1089030ea45074105820a282223fc105140d11e60828a0488ef04145014475820a28021d6c3ad13d511be1d689e888d30eb44f34441875a279221dc3ad13c510e61f78988886f0fbc4c3443587de261220cc3ef1305105e1de896687af0f5c4ab441587ae25521ecc3d91291100e1ec8946876f24e420183b7125510462018926881320442864407901a13e2027c80f009d0d5e1ab882087e31a0441143db8fce14d430b42cd859a0e021eac81d08460f4e11b8280818b031440943bb95ea000457b4145828a205a016c813018200b406343af92be258403dc53700f6207a1d6c9df071e2782082c9fd020a27fa1d5c9ed10be27ba1d4ca0b0726283205ac561103102c64d980b11369002e00589c5136626d4108800b07da0fbc4e280b512f226244cd800b138e268c4d64211931a215c4c740b5936a26cc4b7885112e1002e20380b507de262c1f6897d07b625b41eb895d04220eac1d683af07760ea40058cbf197a23b2005c00b11f50ea61d4890887770f4c48943af877624821d6c3af12610eae1d5894084230f544a740b587de0fb41de83d707b2267c4d0898d131e26244bc897b12de25c44b48957129202d41db83ad125224ac49289190422245a05ac939126624d405a83f0880f268c4d84403880624541c5891688070eb448c43f18b1e204a1f7c97f072226021f6c3bd07b625aa1dec3ed07de0ef41db83ad127624f449a89291256249448c820f122d0fbe1ec894a87db0f5c4ac43db87b60f641ea894c87b70f5c4ad43d99286000c4a243d792a20e344a943d587560ef449f43ab875e0eac49743af87760ebc48f43bb87a60eec48843d387a60f5465e8cbb11d50f5600588f887a70ea448343bd87560edc49643ab875e0eac48e43af87760ebc48743bb87760ef465d8cb911d10ef600588f687770ea448243b787560eb448d43ab875e0eac48643af875e0edc65c8cb711cd0ede00588f4875f0ea448143ad8756242c1d683af196a32cc47143af801623c21d6c3a911fd0eae1d583ad196e32d447243ad801623ca1d5c9010753203c47e400b901623ba004c009114e002a1d3c009114a002a1d2c0091146002a1d1c0091142002a1cac0091132002a003c00910ee002a002c0051082001a1c9c005107e001a1c8c005107a001a001c0051076001a000c0011072000a1c7c001106e000a1c6c001106a000a1c5c0011066000a1c4c811101a20b21c3c80f101620aa1c2c80d102220a21c0c80b101e209a1bfc80100150df63ff800a86f71f14005433b8f86002a19cc691000d0c763478006862b1a3400342eb8d12001a16fc66b000509e6334800284e3199c005424f8b8e001a126c5c5000d092e2dd8002849316e400142478aa6001a122c551000d090e2a780068483152c003423f8a46000a11ec521000508ee28e80068463146c00342218a32001a10fc517000d086e28a80068433144c003421789d6000a108c4e90005083e2738002840b001c27280048407001c27180048403001c270800483ff001c26f8004836b001c26e80048363001c26d8004835b000c26c80008353000c26b8000833b000c26a80008337000c26980008313000c268800083070024267800a8303132c004416d898a00220b5c4c3001104e62558008824b10ec004411388720022088c4350011043e1c08008821b0dfc004410b86fa0022084c37b0011041e126800481fb092c00240f384920012078c247000903b6122800481d7090c00240e984820012072c23f0009038e11e800481a708ec00240cd840a0002051c203000102861008000813f07fc000409d8226001204dc111000902660878004812f042c002409582120012049c10700090246051800481030284002407f813e001203ac09d000901be04d800480db0264002406b812e0012034c0950009019e049800480c70244002406180de000202fc06d00010176035800080b701a4000405980ce000202bc0630009015602d800480a70164002402f80ae0012016c055000900ae0298004805300bc0004027805a0002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x155236dc713103d1b56387881e840f0004103451f8006147a1cac3950ecd1af635e881a8d771aec40d438b8db620721c1c6d5103903761c780dc85c70b8c40f42e585ca207a174c2e9103d0b9e1ca838284eb0b9c40f4071871a01c2139c275103500c61c580308297052c40b41fd84e6206a08ac3930229051e0a38816826304c440a406580060192093c127102904be0978814800f001c0fe42838506207213ec27d103509ee13d881a8eff1dfc41147818f02208a359c6b310351e0e3c188228d6b1ad440d47d1874e201a35cc6b910350a2e145881c85030a0440e47cf8fa220923e5c7cb10491de63bc88228f5f1f4c41245a18f9e20922cfc7cd1049030e061881281830304409445d88ba20922cec59d102514961c685248b37168440945978b2e204a2ccc59f102513362cc881288d3166c4094435801213321ecc3dd07c620ba108c4690422274c4d189c9139627542d689b51372269c1ec898d016a263a108c7af086a26d44d989a3134e08441ec4669977619a45de47dd903223143204129825220523ecc4a102060eaa3e4c0a9014e0e023e3c6450a6a15f23e2c81701ee054c0a747c3902607cc02080c08bd729342f58a4e89f313e441140c7818e204a3bdc77b126d10d621a89bc8e5f1cbc64247b98e5e320a3d7c435137d0ebe1d789628e331c644b94277903600dc02b82768f2702340f981ba8d6f1adc40d479198be10bc63047158cf61c5214bcb69052e2daa386c38d05861c32311ca9d0c462a7a37dcbbb0e662ef2312ca9d0c4a2a7a075c81b04ea03ac13b45ef8bde05bc1c486e5800a0e1a33bcadb03f62b62331caab155a2a7454f8a9110ea2a2232fcb690dca2daa2eac73d10610f3e11b83ce8b9b040c1e6450980921424409458589ae19dc1c4414d829a205a2b3c2b906890cfe1a28887067d134e37b86fb09a62092272c4a1037512c60e481c288cb20841a68361069110de214811b0809105e2e685d5070907ee40c841703f6197c40b44178cc6204a1f7c5490b2d0fb62328824877b206c110823b0d650cae1958733103d0a1e143881c875b17842f18384875710b435f40ef81de139440a43a990361a543d386bc8197204c062884f019504161868309105d02c65b482a716d502be1d2885305e212c2005c3ab0f220ea408283d713f60eb421b841700160ef41f683ef13b627244ee898d134602bc4c789cb0ace2582057c96712f602c44c7898d139627244b78971015e161440940b1931225dc4c3899d135a02c44e04417882e265c4d189aa886f268c21b89ad1386002c4ee47918bca288a1d5ca37146a1e4451283ab144d1e461eb89f708fe1224237c5e514410f5e2378791086a270c1eb8437135d1e464ec8435137a26cc4da89d7139621644e4443587ae268c4d543d9876e264a1ebc3b7082e26621dbc4350f221e4c1eb83d90ef60eda3c9c3af12c91e4638c89748ef71e443bd88131266142449a4791903a1e443bd8813126a141c4994791902e24d402689328ef724cc02489348eeb2b9c0038ae88ecb2c840028b228e872cbc3a18b2f16620974410474390361d0c597882104ce2cc23a1c81d0d322cc239dc73b10262fc41bc8bee8e772fbc1ba8bf08e6f1cdc4118c570f6e315239bc81b0e6e208c62a87b918ad1cde40a8c55083a315a397c823190211f463f472d99420e9c6514439995200246554437882e267421c871907da25e220bc4370e5a0ebc20b472d8e3225da2f2ca190bca2062391cb1504722c4a38fc0f902a6053238dc81702ae00f40a4471992de023c4b845b39392272c2d985af07111c465b18b7716f22da45b58b5d111a2d4a386c07700e119de33b86bc8e170c741c447078dfe14ac29246a38b0e15f215ac2b50dca206a1f0c6a306810ade61a83e1186d0ab6385881e83ab0adc156838683a7070c0dd8085070e07540e9882e8e0b128437686f381261bc604283868ddb03ec33f42cd97762ef42e28743103d0b2616482cc8dd3018c034819e8db3231c3cf46d788fa208a230c4611049039617d80e506011afe11b83c48d631dac3b68384808720741b980430501174e2e9881888fb1f9423e88248483204c2cd82410d5f169c1c446ad82e205cc1c046498c9207b440a46ab9096068a354c81502361a4640a80e702a604ba0d2c1cb01ce0692347c17300e1012e34f86a1070901260258049102d1a3640e82870516211c1ba88128d171bc437983888d13207c38888d10e250906409859b0482165a342c70d103d1a063bd88228cff072c0e140938376070404985b7839a0e1a285c73f0e8a0e221e4c3cf10ca0f22025c04b0a1620722dac5b50b6e20c233ec52b0af1186e211861a8cd7206432c86090c8119a639d87370711199e2e488188b87218c0a540338066170c40a46578d361ad2142c2851039193e5298a688c3b2a740e88a9e8c3708dc146456b8ade15ac2a8860b915e1682064c0c91025180638a881e8a371fcc28d45f9902e053c43281488b8f143c35b43a398d20e8c63545c597760c445de45c38ba220622ddc2bd08bd0d0e410834311220cfa2dccb8d1745164e5fd839517f9158664585608b1f2084165833e8b17224c23145278a4e32522b0c52719250dd63b2837510391196232886f08b5154e2e888148aa315ac2b7859c8a9f19fc411454d86ca20722a5c5570a49) (ReplayFast.packedGroup 6 0x233435c490d8a5a1492485c81b09ae0e2433c83a8921314a429249078d0209343c149058b3622dc234490390361e9c33d82318d6a08c435e4901902616942a0859c91ff11ec22e48fd903e19ec3f7868491f7206c27987b50d6923e62a285248c9b1d2c27985350c9a15e247bc4a102061e4a1f8c5a50a5e15f210ec3f1043a207a47ac7bb0f421e7a0e0c1bf10c60702479c8a9029923c611c872b05f51e8e3dd87a30f3d14f641284990a791a8e29586a30f9923be3f088250dae05d423048ed82f605e413546498c921902341c1cb01ee07122ebc5d90bae0e12337c08f011a165a2e7c66f0d0619b22e5c5cf0b960e123bbc3810d5a23921d0c77707422092475c1fb011e165a474c769092a0fb2473c0e101fe0372472c0e1022e0372471c1cd010a06fa46dc8230fde19ec38748d58a6216942be48d18ce619b2464c22f113916162c2881a918b05740b184d89187046c2e98814917307ec32048ad902a055c01b812a838b070c42981c48b87205c2e1814888fb11ec23e859e915307bc0fa882e914f083410348a5846a081a29ec53d1049228e0bf817d070122860a9815709b104a61cf839d0701049e0938867025122760a98157070d11f623e8822913707b43354899904a1f843b4859e912b158c292426b84d209ac1c047718ede1dc41c248938ede2246343866c910f2f245e585c5175e220e5c88b9a894b30e42524881982e30aa43ecc17184d121e6058be7090d201e5e08bd2900b1c1c5d84803972e2ec2400cb9717551ffe5b78b848ffb10445ac47f196862d623a1cb4316bd19de33b87428fd32a8c55c47e595462afa3efc5ef15191dee53c8a8c8eeb29e454945e58bca29a221dc43b14891d965158a448e6f10ec51f472f945628fa396c723100e2f52391c71910062f0a38cc70710022eb2383c7070ffe2e62383c48b0fe22e1a245c4410eea2dc2220c4110eca2d6a208c707082211042458b0a8e0f1c8c5a244118cca10443f48ad08ccb18dc3f28aba8c6f180c3ef8aa48c0717bc3bd8a8e8bdf17bc39b8a7a8bdf17943968a6a8bcb12042f28a54890310ec2408a40887711d421d8a2c8a9717b40b485ee8a231c0c294838d0c0615142a544c18cca18da253c8050ff90ede4028510844b129c1124051898201421d7c3b713720ebc38c89d088eb0edc23a870713750e8e1d1872e901b203439748118746204243dc80d102121de6198c4490e730c462248719866310a437cc31188521866088c2290bf3044610485d97be126a42ccbb9179d215e5db8bce90a32ee45e6484f976e2f32423cb8d174921065b28b7a907f2d9c5bd483d96ce2df241dc483169d0eee56283ba90732b1c1dd483795362aba41aca99155d20ce54d8ab0905b29c4542482b94e62a1a005c00b14c120a60058a5e876f20a41db8994905326444d44439993210e2244cc97087111fe64c8c9c88df325c64e421184222922201c211148d002e108800b14950f5e2018a2e842320a4237848908fe08441eb89f89053100c5194827880628c221ccc9b0871149e64685268e5f31f4397481198f61cba3dccc790f71203e63b87b88747314c1d1480d98a20e8a347cc4f0d1d2026626868e894b312c252473b9892129224dcbed093512465f584908b272fa42c9873b17e9164e2c98c00900f2efc401cba910032e543ffcb830fe32db43bacb570ecb1c8c5a044839622120a23ccb0f08f111de58684768e872c24220472389161d0c3b28b070e462c5a3b2c76516491d0e3a18b3287772b5c1dd441995aa106220acad3082919de567841089171fa42458775159a19dc56e47758eea2baa3f4cab70fcb2a843efca8b0ef729dc39bca670e5b29442f2ca3d090310ec5144475939e0eba21dc7190bca120423a89f1139a10ea2f2c5e514351c664db8707932226921bcc92506f112a64918378887312a421c872d194d10e621c8cae895312a4383872d19491c1e21c8cac87470e8c633873718b90e8e1d18c708d1f1a3c632873718b51a3e1d18c6e894b1294631873718b112961d18c6c8937126c39d8bf88937164c602449189221cec5fb44918b26300a243c4870e762fca243c59317fd120e24184870e462c7a243c7651659120e3a18b3a88f311e424187231639120e3b28b2a88f31d0c59c447788ee11e43918b1a88f31d9459444778e862cda220c44108ee1c8c58c44778eca2c9a220c74316690eee1dd84410cee2b92220c77515e5106625284190cee2b8a20cc77515e1105624d84150cee2b8220ac77515dd104624884110cee2b7a208c77515d9100e2018487042227d423c44038bca287a1d7c3af090611dc22089f2875f179450e437988321c641d78415080610443bd437586ea0de440945d5871a021c34742cd97762ef416685d4874f0e9c403456790420d442b343cf892a0f3a355c38d0e0d155e1c685570e0d06960e580e70d56069233fc0f70cfd002600488088ad715ac409467d8aba19f23e6c38d0a9515462a888128efb20943f1876f0f99135626a88248ecf272c2d689c88e270c04441830288c70c1442782fe825b15ec459858082572054095885b0259117e4128463112e117a052c3910149116e22d882485c30b8440f466d800219b2387c77d10451b4e369881c89930e9c2644349869220821a3c34710410d161a288208c83190440c45558722))) (q (ReplayFast.packedGroup 6 0x30f4612887c93c72f144f0c99517ae164a3c2c785186d034606885ad10250bd617a8ba693bf01d404881a080db01b403f81a08c0b181c302838493bb272c4e480d112f6204a4bbcc13183230bc43b887b0a4e25842b0880f12ee2022486c65910250a965b482a516d50ac635886750cd90a865b58b6905420ac4446c81d0cbe206a136cb690cbe09b440d42b596d222345b542a5856a0a9440e4807900e121a353cb6b052e1a9c40d46539032194c3218640825f20540988843025d1a662fb85471211099e262890c84bb099c12e881d0d32206a4edc0f3070d25ae5488aa6922f202424e89168e231c444b5471f8e3e205a062c0c5113916de0e585b6879b0b0423d846681d30f1407483cc858b209424b817508bd0946162820d04a21d524ecc3991149275e3138629071127561f3882e8c632a743188a9e93a70224038427781d609dc1c349d19792273e61f8bdb185a12444e6c49d1839271e03d819e90f321e417249c58a620e224e1c42507892706077877890ff18243fc87d48a9f0c0443f82fe843b08742a7881a917b22f441149bf811a0c024dec6450a6a15e24ddc78b00060e1a4d5c9ab102d22f638788bd0f0526e6001831b070d26de07f83c493631f8c3ea484d838621340df49af902e052c422814c935b087433a82e0824b0434092882e935700f44d4c1f30289269e04680c2818b031403380c0934b2d4c40e8b7316ea197c59f87f0862b176c40b416f8d7a08c418a838882d32934527816902de0e1a4d0c373133f023417d46af8b4a1aba45ac81308d222d42cc499d857608d44534509820e0e1a026c04d0a1220724cdcc2510de21ec2938c2d187e2024407856112c1258e40b80f902a6052a488c39307111d263a48753106122ce10e881a90bb153c34b866c8dab207c45986d487af1e4451d8817102a289c0ad83d71486295a254c4a912212036254880c8f6f258c42e44878f6e258c24344a58952129239dc4a90e75164e4b18592904f1e444134677923219da208c79112320de42088b5e88ef246423b46378f220de431b8abe88f3246423c483b923220ea201c791080526663c883d688770de43c8843a84231e44108470786f224643c88707175511063c8891906f211023fec3790f2224643fe47df8f220de43ef46038f220de4301471986f224643c8871889170de43c8891909162e1239bc3790f221cda332c79106f219924cbc3790f2218dc55c45e58f220de42f244818f220de424044758f220de423a43af8f220de41d745ef8f220de42f78a92905b002c416482b801620aa402c79112320de4402487b895221ea1d1c4a90745204625488108d1f12a4347480989522022430c7b710c1217e3db885e8923258c248449b92c62f8424d49958f6e303224ec7b7181d10862ae855f07090dbe3a987d083ef1274210836f03ee12e421a4993820203724c8c3810592262e11a82fa9313040c0e14987903e0e144c086710d09261630e8aaa8f431e843d288308c67204c0ff84ff048118c631986310711260e14982e7105d260637e86ff070925fe12b825b070125f641286090ff21f2a29dc825093214ea177c2ef05e206ea19fc33f104125ee4e585ad1391156e4c6855b131d24fe40f8b930b8a24fa4bcc4a1020606f2460c819118219aa4bbcc4112eb30946144973986a1e2c61b497186f21e44240864f0bca17ac51d429385220a4c417496f895608b4145496d820605324b5cb55103a2ddc5bc8969852e2d744b3cb3d168d25965b98b75052e2cf43f8495f8a4e203c2b089608d2f1a4c34b83848a2f145c286492186ca0ae417d48298f4e1e7a005c7911052248451c891312be002a490c4030015244e0ad8a248f6f301c1d08c088f2327b407789ee89531e4440e8c6112261eda1bcc92106f213d42544921902a24841bc84f70951248640d84a900720de248cc9191242206a4b1cbe506b22f8a4b0cc9f0871257e1eb821092bb17ac513495b846e108c1e2423f8e8a0ab211ec23f047a165a3c5c78b0f120e224acc08f0a920bfa218c431084a1e7a4abc22f0616118a4aac8230b7e19cc3404953846e0d9418248b1916215ea4a8c5a90b5620c2459c8b30c01253e40983890a0209024a6c8130b4a14fc2ce403b806600ec018494b884a10124a4c5430f9924ae40d882312561e9c48189428f6f1efc40b47ab8f6e208a1d3c7ab074d1d5611982068ea31e9c41143598ea21d541ac881a8ea31d4440f4947806a00c228ec8130a9214724a2c3c5079a08bc04d83869287206c26b83890cf21af23fac29d070d00263fa800892830bbc17683c882cf29340b38a4e8c4f2a743138a9e927f2e6c49ecbaf17890ebe4d183ae92772dcc49ccb4716b917c652685f1149d24de61a878b186d056e526815b149d24d65dd8321177924ce60c8c289263204c04680c0925f29d453e492d8ee624a2314ca9d0c522a7a285cbbb0a162ef2004c7bd0011090e30082430d0924ae41187690cf61e9c48349298ce219b2493c431102d2496132825f0701234e40e838311a612ba2f6ca4d0bda293a491c03d028d2486581854f1609247e40d867b075124765d98bc892370db44094919960608745824917983a24566168c3e86570cac1c3491398be10c4630491190f62024293880f08de158424446218c420e22487c821068a22241a048cd8d6e) (q (ReplayFast.packedGroup 6 0x263453189968bcb263453185e48903263424043af931a0eba327ca630c9d17be531898d0bdd20b6531882c8017298c0058a71150d20165048a63131a2184402452794f6149a2b0ca7b0ac12ade5048b8894df298c5374a6d94c629b2558ca0917152abe41088cb105e0d7c1a44aad8c220eb2552c74b09ee15e2551c04b056123f63a588fc9383182c2ce48558ab21abc2c1451390260db42894621868221541a4461f8c3e1882139c35904e5257e05a8640806300d4018881291d700d401848df86d2163a220ca631412263422087ff150a122a3c5ca7b1022257a04cc81501ce04bc04c81a28ddb28841c8878a81f703ec0e586ed11d606fa387c0ef0e1e237c4e0468b87221a2a550ca21078d28662508a1890bf16f442f4a9b8fca105254cc8250fc627ca549c12908cd025e04b81c4951f02741c3437186e210d2546c10303892a2e3b4882881eb03d406f80dc950b2d4c15a8b5494f7321c2518c889057298c537882a94cb2a5c33148c589ae1a2c40e842304c608dc1b2828a82bf23140af8104923715f44558580877b208405a855912360d0a11dc08f0106166a0f3c81b077a08ec46b86ba83c7079c0f183868bbf177c08e881694c7298c0bb8a64930b2a2454a898494f3035c0614a7786d2204a539c9cd185913d63f48676807313d401c8814812b025404e81c494d7200440343038606214c182496b94ea187453e896a868b20841a3888b068929a624c879294cf0d641a4498f931a204c4d9897b090111d623a898d931a02d44c74a1f94fe2a4450f4a618ca22d8252fc81f0e9614d41564a5d8d361a741c24a5b8702295604582fa94a7208c3d387828bf717ec2fe838483bf12ac0ef829288eb11d41d7897b136926de0948237136d28de077868091970d3c46547ab810628da39fc31b0e7e1eaa4cfc4a1133d294611b84a11341292e18780830e25292640c86450fb9291e40c85ff0fb929165b481d516d5290604682fc947f10545538abc947b2da44668b6a946f0c84389488f81320e1a17ec2fb111e0bf251ac93f13c128ce26c89570602020c1c3407585c201d41744a31903e14d4518459390c2164c3c8891906f21c8c5ec441590c21052241c861090519de43086768833218420c483990c220e21ddc8610775110643084408ffb21843fe448b90c2122a518c81f0fce1a12517c7d712a109d640f838709b2085413a49118b7e1aba3d5c911070d10763d5841d1035081e1138206806302a40208030945b11ac2388a00945708dc1e780950789017602e805f0375018602e806105f528a6182806b05f5288e24a84a30f9d0d2e1a882b906951c465b1871092c32e6c5da88590f6e21bc43d852712c215844078809187e30b44e689eb1792221c37d8ba6925f2aac3318623125d28861f483eb070d17ce52685f3149d1bbe5b486ef16d5287e30e8aa693770fac4dd447388e61322207c40f0f56206a50ecb6916d602c43fa4a1b800a0e224ddc3e91375286608189c2942f073c0e4882e942b072c07d884c94272da43458b6a9423207421680470501283e216881c89b710b426d4a0d91e61f2a20ec41d10461ea440a4a0b811a0da417d45b18b6213c42bb4861959607b4564421190c208444358a428423084452d486b949a293c51d886b147128265c088f316fd281e2ac8812887b1b5c21e87ce940b05c41cd89929407176c40c447d88fa15963b48822845308a410344db892e136a2b1c5630aca0e12500c15902aa20ba4efc52b0a4901b61c385b700f201b44ef89e5014900b64098369005921d641082b906ca21d24ffca270eca205452b8a5902b628e439749fd86ae206a4f7c82106da24941a148759042094c43a49958cb215642ce404d978a2f1c37d8ba71001012602680491025249e03d858091e70b3c41048cb86aa20ba459c6af0b3521d61a8834882cb2604158415f82be059426c484b903e09d442582e8906f1f842ad4833906e20cc54e8a9f152a21d4544485f90461f8c34047af8dae1f84162455b904a167c46587ae893b204c4d9855b075d0c3640b830d06122284479449b8936127223bc49b10bd105620a84768807100c52d48618422297224ec49d10c1217624e8c1e8e5b164c5e08bd88907121c48c83790f221cb223cc4791232120c5a847c188f22d32328c4791695164e2c9899489232f74248442f885e20743e0892683db07b43288814856306a41584267833a099a336c1ad0ee6012c42e88b30cd923a61d088e893db1d2c4f7492d85962082319c1b50c650286050809f05b20c123a8c69b1259084e106881b04261d4435e49d58ab219542d4846891e3128c47848938e02224a296c5fd0a5a2252473c11711cd173624b85cc84c309844f64251873a0942466c6e703aa1bbc488475d986a30dc15b89d480131d74004480b919a206a07ec0e301fa0f1a111c21d1016088a3b2c8270ec90aee15d830693f70ae44a949f98cf61e9c35a49f78ff216824fac39907360e024f9c5ff0b3d27be29a89ee93e313c435d49ef8cf61fbc38b49ed87321d524f5cbdb092127a6022803091f71da43f087ae908b14ac3e640c98cf623ea063c813018e211406447b78f6e217a4f3cb3f168d0a9615082a5105d141e24085e50c9e056c51c404d809a141c40b49e580c601a40d048819826220462088110a4e25842b0880f0d1e) (ReplayFast.packedGroup 6 0x287c585881313662af4047897b0a5a1f3420a8c1314ea18ec2908b470ffa09cc63a871116ba2dd42d285a715622adc4b98847184a2baa303c38d092a2c4c303881313be23ac047812911ca26421e0c8190bb6205a018c819085e107441183c1102a177c01843c1904a22643b486110c1e176c3cf804b0223283c40b40fb942a03ea018c821092a205440d8823083a206459f8a2713320844537882b085e311c4d1847513fe29b45418833006205d440c88151036276c34f83ad0a5615745e8825d144e2664108882b14de268c23a89ff14da2a0c41988210596125420d8111167e311c5838bd104ba1a8434f8a27133208444158a6f134611d44ff8a6d150620cc1658495102a206c609841b02222cfc62383c1076230d461285db0bc20eb440b8a3b08420e34216815b08561cbc0948b530c9e2c644758839102626cc41d8b1312f62a2430e8a1f0fbe2b0c3f28419082a19445a38b610e222d7441e8ab1108e2acc3f48677134a2adc5758c75155a113c2ab8ae1011e2abc0f781ba960f22945958a89130a187441c883b165a10b4432815b085623dc5a98813131e2acc3278ac1143e106455e8651082a2d845a3883d0e222d745588847037e023c296852514ea18443bd8c750b761fa45c88677173e269455b8c25164900c63cf83a104961da43b585db0bc60eb42108c2518ea205c51d8ab3085a21940ad872f07762d4c58c864f10762b0420c865116c220f4583838d059612543028b1313be204c047836905f608d4594817912fe00c2594c8e712fe2caa583ca890c3a05d45348a1f0b762bb455e8b910fd210542dc8bd10cee2d1c3f8871116ba2dd459441bf960e06fc1af8a16965b176c40b4b2b875a176c40b88e700630e3458980310701262e24a83810986262a4edc819103a10b44ed4b29956e2ac45d08b2493b7176c40b40579452015c4ed4a5794ae29b2593c97f1149296e1648a5a906f20943b48836964b304c5d38bb310b21edc4118b9b110e2ebc4f58c130e46273461a8c37126e25dc1f58b239372278a169c2d316292c865e289cd13c225da2ddc47b0b75152e2a58a4e94ab0b4c52a4b1f96e62ada154c2a9142d2c664cc821114de2a0c4c28a650c0a29fc58c8b1d8e5e193a58dc17902f60e0258cc3af14e226d212ec25d10412c5e189882e962b022417d480b8e96202a589c60714e12c4643681bc961f0da43e4833e8343067c42d81a0961b193c53f4b0b8382039607285b6960f206c0e083010392073c5838a169197232c13e4b09902626cc4bd85ee960f232c086827c960b193c3bd4b0385721bc626c86f096032eec5de89350e7d18ce02689e08a7f14fc3194aff8e762bf63dc856095f72d245ae473f8e8a1cfa57ccb73156e2e6a14ecb69053a2daa4b2c965156d298e3f08a6295ef19ec5294af5806a04aa4ebc1e3000a275a579c5db10312ba64e68c7515d12bae5d38ba115d51bc6182830104561bc2578c7e10fa92bbe55e841480e701cc0384509860a28a42844aed9346204c4d9897b0fbd2bae5d98859110e1edc4f5886f139a2ba66168c3f15cf20243c54ae581b620ba13ec27d10352b8e01c812c891f123c09c830495c3126457081cf0a42070404786aa95c3123c236846095bf28a4255447383d611ca49dc93b156d09f613e884304f51996332867695bb029c04480c0922b21bc4e689150951202e26b880a95b713c435b45178a2e2082430cc350dda30da026cb9d175e01344308bc491cb05e447243b7876e13f256cc38515af15142964ad58cf61e9c3f7868095a71ff422087ff052e2cf2567c7f10ffd27ce41287e713e525262e888188a3314644a44ab990261d7c2a4859c86f30de438c8ba70df6201a341c6830de513be27785a70259131e16584c68afb19ec15643ff8c0e2b3a1feca391572205a1fcc2210af90fce40c83f907e60ff41ff83fb0bb6252c40b493b96aa207440d8b3f052e24ea568c04b11212b3e2a389de959b0dd41b4894c95731cdc55c4acb89a214c434445138ab2144a286c3590a19224633a876b11212b2633a8890958f1a3c3c548fd8a6a23f2562c74b0cf61ad255fc935070e2aee5dd831b1779261e0bc89869573193c4ae850692cb2d5440e8b4916ba2592543c74b09ae247a4a6c94d129d29ee0ff894e93732eec5de89351372142a538c52b1291298e33d8684847f14c411f42eb85d60e2a502c0e11409282633a889284e709cc48d881a931b07b432380988c67080c10086af0b3622bc4a641e3953a078c54f44ff8d5e18cc27f88b7916e166a4c3c0e101b9258616583ec91ff209416088fe9017202c278858484e704b401c891b04e615f248cc74b130d12be3fe87fe8717207425788af071517de2fb894891bf1b9c1c44881900e0de4430c5c51721203e40785608f23237c410472394f62582283ca63131a141a2c9ca7b1101121e5048a63131a164a241ca09131a298c2414379941226345318861090e24641bc87910e462f4a4bbca7b12ed266e53d899a92e3298c4c68970895329ec25447ff94121ffa208ca63131a21842084637931a298c31b48479412211a2dcca090b7110ee4c6843a8e0f28244c68a6310c21c1a3fec98d14c61ff23efc98d14c61f7a301c98d14c6180a38cca0914c626344308718891726345048a6309151cde4c687368ccb26345318664932f)))) (q (q (ReplayFast.packedGroup 6 0x15e02b83049057208415c8351068d1ff611784628fcb08dc56f47cd86d202ec17d40d79396035c4e447b98ed220a22b0c3a30e76149c3dc847f0ac210e23d2c35f105d195632a864081b3036457247918bc20eb452e8928815f1a5412e80ae8db70e4c50e463b8c462a222a6c54d0ced18ce4d18a27102a204c4d9897b0a0d076e0f980c083af2a7454f863103b6075c372460b90ba30b2303c0b50ab229dc19f4409809210222a6cb050fd114b659f881b103a2d5414b8ace893b2da45b586ef11bd0fe61fc85788643205c51d815b0c050ad65138815102e28ec0ad8b1c818f2adc15a89a4806300c440c80c7021e208a18fcb5d163d031e40a8031018e2064412817518ea18745138999042220ac5448835094229bc21785db102e28ec1eb842d02b6182c536881d16a6127454189850d2a197c397883917a2193c50f8ac3083211e442082d30b762e4455985b9157a10543e08b6116ee2ac45cf8321156e2dcc5ae8b490cee2bb43f442d387420b4a063c819018e00c4087882282231874553410f885e1da441485db0d2a0442063c819006214b408788150bbe031a087c48b1041031e4128031103214b440a842f10461e9c33d854d1042176c40b842d10ca20744c386950f3e1dac1d6838d0bc6181420f84b3059606043a5855d0f9a14ac4ef87e51026023c4c580c70e26010408780c103e220bc258831f0db5173e358879e8a9b1e9c217882105960cf445285db102e10b4432881d0d2a1e7c3b585e3075a18144c387c914e2204a296c42f0742208c3d3879f0d2a207421685db102d139e1b48b14862f2eec5de8317063e20ba258c2b9020a1c4a245c825092a25821e0c2b9020a0c12175c31d05d50c866238c2516490c6e1d082d39052208a139c1ef096106fe41087c90f2104d65608418815f15342c74031904602bc63988250062206459f881b144e26641088a6f1056205444c8837026a05dc25085ff1512176c2ef88131366127453a861d106a205c51d83d715662a04216886502b622b43978a6d07762d4c471864f130a25ac41d877b15822af43f48419082a19dc3288b470fe21d0c5b0871116ea20f45588ab7108e04f44bd8bd117422e9c5d98859110e27ac24d881502b62cfc5138c471336268c42e84410c6504f661a8a21186d04d644c883702ee176c47b8816815f205440d8031104211cc40c842f104602bc2ed83d714da28ec2f185df078210b440e842b10ca107c24a8c47027a0d7c3f280010ed6173c33a82b10f3e23d461287a5026a2cfc5138999042220ac5378a83106620540ad8369093a1cbc3278a7f14ca20e441d8bd1102615644bd89b306ea0b2c40d88ad085a2d4c40e8823092a2e9c32c8acd036a0e4c49b8627157e2acc56084190ca22d8441e873f14ea1dd45538abd082a2d1c3888b5d1562211c42783210cee1fa44d18602826b05d450b81c1151a0bc40458135115204ac23684e7006a0ec43bb413d9042206440a8031104602bc2f185df078210ac432842d083e125440d8273102a206c23982cb0bb60f5c5368a3b0bc6177c5a9881d104612546238bd105a600043b585cf0cea0ac411c82fb14520c14559813d017602e42fc8155037e227209ec81510360b2c24a8c13184a15645138999042220ac5378a8310662d4c40e815b10462cfc24e872f0c9e29fc532883910762b0420c865116c220f418d849505960bec04783051452156440a881b08e622b432c813d07260e1c284831906260f24500839f025600d452d431b9512187450f8abd082a2d1c3888b5d1562211c456881502b6289c57687e90cee269455b831b0726054c34886af025607b4571431b860a28a41c3850909b20c6c61a86d515d61f8463a42d38ab225ec5138999042220ac53785db07ae29b45418833103620542ef88ad1476178c0ad8495167e2e9c62383ad16322c4c41c8a89107618740ba88f7161626cc24e808f0e5e304c4ef852d0c9e148453a896b156631d43bd8ac3157a1fa420c84150cee19445a387f116c21c445ae883d15622dd44238ab717422ecc42c88870f6e27ac4e6897713c201344d1848a84e7204c3038001056208e4169827311d618ec47283808c0f182c2f085df10ca0eb4210838d04e6181a39fc5f50c8a1902190cabf0472204c5a9881d174e1fc44d28ab717422ecc44389eb093621bc39f895909b22e445cd8baf178a278442e8c2d187e20243c58c750fc20c8239fc8130cb215645d389950b2e16ac2d486c316d61ffc02689e110ba30b461f88090f1631d43f0851b0c121f52190c6d506421cfa3f2c369102615641af85e30856107c24a83ad162605d450b81c1151a023c17888a913be11b427385210762117a305c17511ed09ce432825b12fe18ec47241bf86322c5a09ec94d0d5e182a057c3c1085a20742158865083e125401888191036205412e869f10420b2c139836906be204c3e6817508e606fc50b808b151a04d4454846d015e0ec44528777027a2bd2239c4b306aa11ca3e6cb1307591a8609482c48c7712541df82d3025109ce59f8a27133208444158a6f102a00c412e83c1085a207441089a308ea27fc5368a831066206c40c8ab3077620ec1658bd10d421a7c5a9815b10ca208c24a8c470bb6177c2f083ad147622b4210852b16321cbc560864f083219445b0883d0c0e2a2430e817514d2) (q (ReplayFast.packedGroup 6 0x156439f4a05902619644a648d991b2297a4f2cb77108d1ee634a87b893bf13d431182ae91031c1c44049d38cbe2cfa4dfc81d16a6197c56749bd90361d2c2768532936f012c13c86d29017206c34a880a92ef20745aa8297063d25ae25684a885ab097c16a447f8a561f8433d874b0d0a0ae433d87e10d5614ac04789ff0e2e0c44389443988fe10e247fc935100d0fce16583f28a87150c2cb463b82ea0f3220aca9b0c7610521f9c36907e5090e121816f0c0113fe0da84fe89232f1424848cd809a1242465c7c116c122465e384908db71b6c50944c38986274a432c5310e621c5a08fc11f1409187e5aa881d16920c6c5ae8b3d052e2c7a1f9c499137d04261f98108891317d430f861688df11bc244485b89322952426c52b0d091ffe3a584ed13791d4647f889f05a5117644f845c8e231dac4ed46ef875e1cba331cb610c672ddc50f4537858212a61a88620869f2f4440342d3858214da088c4f50e850426084811105a62062088c031102a044440c834f1032207421685db102d0b4e087842f10421d2c33d85cf0bb614ac40b842d02ea207434a82d311fe0fee3d78684869f0fec3f0876910fe125c410881b08e605d42f085e30bb60eb42108521102e1aac20f842b10ca09cc1a7808f0382206c0e781df11950fee34f8a088223206459f8a271332084400589a308ea1d941fd898f142a2a0c419863314fe2a5c331883b104200c437d8c470212205437783b1184a304c61a8111085a176c40b4111903a2d4c5e885db102e28ec0ad8b09022210643288b61107a12a41ff814289532a2430e8aed15362d1c3888b5d108e12a44c387f1156613d2377c8210212122a254cc7514b221443db886f095230fc61689cd13d62f245da8b9b059614f45c84631963e261c37787f10c6213d21fdc82107f60e741cf881b021220543a885db10311d4640b88eb05ae283a1fdc10909162082084c3fb02111cee60d8c29188220241d1847f08722bf439d8c3d0dd3304c43e45a9967a0c6a2b0c2bd020a0c02246ca7514fa1dd4088446d8d0e1d4219ecbb517910c6e3a18b1f130e197c5aa87f0830330ec2b04109904604240c08818855f29d4301861d09e90606410874b0cf6043c21785cf0bb614ac40b842d103a1a5418d8180855311ec1624181858a1ebc23d868482271234236845e821305d4084881900620aa42ed8815102e10b440e85a9103620842ed881710ca10b440e82af092e0cf4199827d022612cc0c081df109916a64098ad70286208a157c3ff0286208a154c1091566206405a8b3f103600c437d8c470302289c4cc82110016205453a8823150220cc29385e30bb6205c51d8865085a056c20f8a43103a2d4c52b8821028612cc19e833317a206a41ff8b1904fa2a2409a849702ea18740ef896b0ca209cc0e0884d03862bbc5b0808f102626cc0fd8b47107a277c3af897b075e1c445ae852112020ad4423877b182613d43f8898714b221443db82a916d60a94466846d13ca216c37442a9982631d43ff8b9d176a2f244d189eb100a2c820efca17055e0aa20eec1df03ba0a4a0a1c5e115a20eb2084c977092e208444b84b3103620640188181102a208c0ba89b70212176c40c4109902e219420f82730bc2178c2ef834f0212050c50b882f0ed2070442681c3074a023c40981fb0ebe1564004859d0b5216ac3d084310d3e012c29089de869f097412d825711220eb41c681290eed050e24b886502ea09cc20f881b0212285c41781c1038611b40a182c5128e022c094410990360d3c1a3810904f926de40c881d085a176c40b4977903200c41ff8823136e25dc34f83ac936f206440e842d0bb6205a1ffc55d07fd25de2f08891075a10841ff454b8a96293241ccc3f0eab30d44dd8c368b1f21744bb453f90420d942c742d585aa1d521abc3571041003e009800f136d02be05788208a3314fc40941898352062428c4165833606b40b24479907211e21ddc3bb08f120ee41c883a8a4f0eec41d447f8a4e11fa237c52708dd211e558884694b32ac45d04a1f95622e7a201c40314dd08461088a6e88332b0c20c4a1594b229b2507cb0f1041202e405881a8a2702d428949ff94c6207a4f7cadd102516ee2dd88248e7f1cfc40c49db8dea2b224cac9951025258618784a105720d940428237060d0ac60cd82b084cf0624133466d835219b247ec961103111ce20d84728bef14a42fb470f91fa207a310c62110410886387882283cf08840f347518dfa1d424eac9d51025013e024804e809b013449f47e9939a25da33bc7e90ced18de3e4863713dd23ae12d88ea8bab01dc2ea407d85962c3a039c07d00e5045e08c81170701265e4cb867691d7046447540a580f202924e5cc7515cd148e0ba818d038514360dd806903850d5e1ab85230a19271e5538a9a91cb239450f4637810e1c32154c2a90b6d15e64e481ed10b6271c2bc44ff902607fc27f44158c6e105246bc8230f4e19ec34046bb8d76235c35949c9834a11ec03648b789321a0a2aac5410aa9090640986af116e09024d2c64f0ee91fa63ef861d0fd124f649e849087af0f5c536499b86be22a24c3cb75156d173e3d385e10bc629742e749618ab2196439f47c3892a0b2c4098a0b046a0da40468a6902fa05fc3e487c3132124a62f18aa30759239631d8aa691bf205c51d815b0881) (ReplayFast.packedGroup 6 0x231c0bd496f92de0e1a560c06703811b9e58881ba8c632c7c31886e716d1216658f8b9b10b11fae4f085c51789029604280a48e231fe43f544618d3e1c4222ec82508ba11823f5c6f70ed22bc23e8c74b0fd61ecc32587d0916f05d445b4a778bfe191445c4a4f8942296a351c6ff0d4525c641283970976122a25cc4b912e12936294891a92db205c212896c9157206c45586bc868b02d42ac8a77068927ce2c0891b007300e440d497186ce10d24a5c825130227ca434c11b12950f5658e83d487fb11d41fe450792e2141c40a45d38fba190440b81fb008e05142e9811d10291fee2ac85310e96169427986470b05100e2018a4d042226645138a2510d2293a3a6c4a30ff50d6e40f874d06b502ae05a80aa880f206c01c840688ff1bfc23f424d84620932163c2c7091929565608816926b0b2452a45e5872e24d227cc5e509f12636322898c942f179450b4ac9875a206220ac1b5082902c6058881c956f2b2440f4a0f840a283a03ec07d1041105e0d6841694c72c5440f4855956e205a0bdca63102d01c60bd80708ea72b7c40b45ef8bde20521d3c753074d10de42a881a87df0fbc409425584aa10da169c2d310491d463a888248a6f14dc4104ad78bb620624c9c5db1031044e089882485530aa4412458b873e05f44c9445b904a162c22d48dd904a1f3c46e859e8fa71f4c41244cd899a204a16ac39d05a90ffe37c83fe8f4b1be456b432b86562eea1e0c7a507812d1603c88789687007400c81609683008c00f8160967707ec32c81ba9673207c10a830b109504960928064966f023c4c8402d902607cc01640e581ca071a59ac4d90605017e1458053050100b6409808d0059016e02d805f03412cce3b48a98966300941c04127824e20522d4c5a910352cbe1168288965b0e4c3344af795ee2072517c7db145d2bde3f2823705150ff61fe8af6911f0534017888e85132074144884905152cae61d8c73158d2ca63818701075a206220bc41710292c9e1a9834d140101be0378063037901ae048806b03792c960e58153022924d657a84970c750cae5de89350655150640986af071215042cc4b218236205258ec263103913261d68818896b00fc0a44229896a1322105c20b045122ae45586b89633207c23d82c105c11cfe39f8818962f05d4139402f829a00bc0a2486790ce051a58ac079061e0b924fbc9f71049221640e842d008e221450849f793ee23844be496b92d62082589cc730b1d0f5640e836507a92c3e03c81a090b32ed442c87b710de21ec21c880f101230fc61689cd13d617145e44b0b8dae11ec3e74b07903a0dd4346884905112bde51c8817102a28942f58b1c8e731cd439c883095eb12ec4104aeb89ba0534017894495631bec5c94209841208a2252c87d0949285e27c8aee93632f1c4f042b38bfe26c2155c1cb1561024e43c82e101da0e1c00c806b0125077e0e581cd03be0aac159838693fb01e44fe81a085330a6450b4ae7808a170a572c817023610944ab871b15c7205c44e838701f226ba570c10303e6071a56fc15301ee05324f8c15302ae227411789f08bbb046c2ee8816952f205c08d842914c5068e0f481a2910b221414140818102019c1804879903e21e417149fd903e024443c89fc925f29f44c28a97125d27f6048806f05c51d363a689fc95bb1284183499f8592267a56cc81d046e0d94508808912492b4637e86ff07592b2e1b28a29846e28a22b2caf71045142628485651445286640980830e26020406149f18a120f22472c9dd01ae0e1a2f7c157005604aa27cc475104e290c52b8a7f0bde23942464399846a0e6450c440f881a103c27c881a93b708d44cf49bf987e1e2e404878a932f1f242ea48d7902e0534074889c90cb1d2c4324697986a30dc49b83eb1371161634b89da849b1a043c1824d0b09215637189f0882b07fc2788854858f180c20a41db9512265a043c813010e076a0b4cb3d137d059e1d088d680e30034163807700e105865268a4f02d220542f5881702ce0582531c157007e170a1d3c64b0fb60e9a1dec82104c60ef2327ca7515121874383448d88ea209c5218a570e5e193c2468a750c06187454d47f594ba0ac41c246e98d1e1ba461e42a7904a1f8415344e582061392153c7710b3d0a1615387f481c70a1407182808b8f206c34a85c68c3f01141464295811629ba0eec28f052a077214fc5b7053e285a14ec08b14c507760f081dc81632c7c30f829d0162078c27a4ac9926e2b2c4b946678cce28ea064c81b0e96032440d44cd8b3222ec26640578136015a561c74b09e614ca4fbc8250c1227da560c1e50702011426e416182c20e1a069c0f101a52afe01f828481a7034c1e3415d82ba20ba47dc8fb10492af61c384ab007e0a3255bc1f309b929b62628ad883cb048c53641e183ca07841c3497592ea30ea558c0f7038d2ab60f98a6e945705e44734785892a28aa1aec78518690896112835c954f03b42db47e9973a304c0268baf13c22f2c4f584770fd10dc6249837095470124023859694df125c08181ba9313125c4c44437881a10da1f7c65907dd003e24a800e94db04841c04a698ed221fa531c5b70381297e553841894ab2c9c1c04663875e23f44da44098ca2198a1dbc3b70811283e0da85bf091128263d386950f3d15ee27885a70af51ffe2af87fe8e7f))) (q (q (ReplayFast.packedGroup 6 0x1bba46cc8d9103d17ae3b28b0d144e17ac4bb8a2491b319ec3f788d90e1d20b641689a8943f1dd44138833130a2d9a21dcb4f087527065bc8a1e93132de452c484796f2211a3e0cb7714b1081e3e0820692df1f045b146518ca2081a49dc65116c510665548418917b2aa4577440388062a0a005c403001508461088a80904f084454147758422002a283c5070ee91dee283877a8ecb141c53f447588ea1d923efc475104d0ebe1d78764886710cc40f44f9802a22f2034c069102d115627c87de83cb022c0f2437792de207209dc01508a9031609d80c4858f13e416341f986ee07e22bec57d103d16ae2d5881289bf007c4c442a789be206a0d4c1a9054d02c6058893a92b72ccc4124087814e021a32bc5d11031166e4e0881288d3195c40d40bd809207ec05e846886531bfc194441792b6205a1ddc1fb011e02ec2cd419d833a105a15aca3b08060f5c56c8ab3077604d45b282b516411a663818698935320cc4d44b67826a0eea4d4c9a907752d965418984969f0ebc4134b21950629fc5324869872e21a254aca890c3a2a5256cc00b150620ca4efc8190e7f196439f48a58ba22c82372c11f13211aee40980830102030a301c81d001e2b622eac6ff0dfa0eb440c40d381fa034c0fe40af88ae0a540944029805202ba249c66b0eb620fa22ac1291149076e30181da82d305a440d42c396a62d7440e8631018e2cf2043c2c30ba901c6409836d010d004e009807083b7277c0ed4341889e11541a040879026011c04344358d76206a0fcc1f9092612dc21a40d793ba035c37285b295fb097434a8b4f103512962528afc96c3207c15c8b3890cf178c40c460d902e10b4081860d03e6011c4334923902e07cc491457d8fde15f23e9c8250dee1fe43e94b5f974e24fa35fc4950d7d265e40c8559118125de0ad8816818f25dc0638b1e814b073418780a48487241c1214865898a21923d0c3990f41261e23d8af5072e119a3f8cb1f130e2a143f8437183ea0dc2306c817008e10b40c343a3874611ba26dc42d07a508ce11984da8963209438189f6890b174440c43298c1a29c2191c1f9096109a6134899704d508a61948323140107ae24281eb06a608a2202c259097610124adc11b0046007c00d842515c522c64fa895a8aff22c42bf48db904616f446d4b4589b20e1c1178304965b23ac1c040b9885e1efc40b81f3155a040c05c8b1190ce0512529c9cd14a507160e285b705370a6c14c43d3903a0d941e949f993f2206a2d1c5050b452b6e3b48822942320741b68a10912b184444a4a2b902e28e42f58562935324bc09a46578f4e19cc32b45ab8b561d6c2cc498980320084036443389b22d141c343fd87fa1dea1b8c43306e1217e4c48816907f190c32588308af7208c3a5867b11aa15ec4838388907b217c4114739965a0caa231c7391775089e1cf8a2a840f20f441f8a8516c103b6113820701da118a397c4750e5d250e2a485a38ebe168a417c10316211b8e32285350fde283a314c4b3096e20ba21bc4371035189e40d86270c5210da35bc2cb141510de26b8adb1285061e40b8103135104de21b86e309e21ada062c137018906160c38185024d158e5218a568a87204c2b1854307092aae55981348eff1dfc41140f1903e0e1c26c822f05d203c41e44945805e25140a6466f860a0bfc1ba866e8f43047c1c0462f90321964320400f885a003a316c8230b7e093c317862d0f421e0254aca95155500a640e8237092a01840144281903a2d4c32f831e80530e7c0948029004a0a0259ac2b916692d6e53a861d0cc914be0d8852e8b0714d42c14a7b8092097411b8365085a1b34140436f8c960dba297c1b514f5123651d8817102a289c246435b8d5e14ba112c0851139088e41187e10ac9042e0858223044a0d6a5acc2b905960b3c41b881e96af041c55e4b4b894612643e7498981ee054c0de4935903e0ae41a88b38917b083449a44c7898e2092034c103005e26245378069169506ee0818a6f0376128c3e54221844222f43c1841d024d14be322852e942320741198a1096232c4440b45718ae215b43444b11885a0512562c4ed0eb12afe40e84ab085a2afc4b74a9b895608b414345558a62155245fc02906911d66562881a8b3b204c2d587590b3917a6024842f0bd205123bfc783117e1dfa3efc7df0c3a2a6a035c817037a01ac44e4905920a204a581c21504f929e658888248e731ce45de448d82b6123221ec36516050336251843c80530334014838090f3207c26c887889bf1d2c26f452f8a5e246a47cc813007a29e20b1c163105d1cc638188f8812f03dc04b44b5902e055c25a45558b4a1cc42aa4acd86ca2b3440e4b5189da27e212ac5db102e09542e8881495d708743c14ac3903a0e1c142822d0d19163e4f589e10936163a467c5d110311ade46786b68cc721dc39d4631963e18c45b542b58cc60ad2529cc2d10e226fa0f2c817020610941cc808503ca2baa4c8c4a11321215640b812300822152510ca2114a50fbe409875f07dd2126561881a837b205c0a68849029d019e033807f03792c463b48b108cd319a4001832a969f20841b4882a969b08bc18582fe9697223c07c838695331dc454c4b1d8a2a21fa58ac495057a255a153c8250dfa0a9a588c7e311b92bc62af855d0ee12b7e40e8373046e2842463c5df085e) (ReplayFast.packedGroup 6 0x7ec409836913de208c2f38645020217e445081090cb6033c3d38695010614a41d685cf000219cc36385e9115603fc5964083809212cc25b8159103e22844098369059604240a9815702aa12544f781010976191448d821b01062274002822f08f6032c24a82cb01520ccc09480f08197032c06d85af01b20f641c483a50792283c1d087ed0f4616d2067c81502a6055c40f82cb009207ec40983690bce206c1db8351028601ec13a8879019e28b20a1c0490b02020c59c889c8187085c0608821096e12cc02481fb1046179c2e88815023a0b2c409836913de040424a85f90286030c50c8318828713dc40940c38bc20ffc262814281832084060881f0572030c29e40d1820610b453f40c39046030c27185e703f6012408e810309ba0342096c9dd11190426409808d0ba6040c2508add00ce2322080c221103903464a4810f10d5030e060881f17a2179c024881b167e21d440e8b5301861654411865701a2207c41082b90a7a205440d86591042207c1a882b903f6040c53f842b083e04743e285f902aa01bc238846b088e2abc14a80e112fd03466398a79174e1964544881502b626cc51d8b4f1486243451386ef161a2a44005840310661fa441d881f0b8a2e4c0fd810314fe10946238ab3048a04d41038b470b7227445ae884f17662f242c78b5f15da18c2037c157103e22841748879042a01bc44e40c38182207c40d88210bce07ec024881306d212a44f7825704b625fc0fd881306d2207c1a882b90c0e040441184f716722c8406189491432205444e811d029d030e3f1869914d21c0456440c182121d2c06088bb0b121f1a060c1090e9614d441081fb0c8a0124409836913de208c061858301a2030406881090e96012441187a7018619ec3f7882110260da432287690f8e27041be86e30e22186423f83db0b7a29743ac816f041e04b21bec81303f613da060c8250596125448d837d0dc60304054812907d903064098369019603042d7890b0c050df640981fb09ed088656f800f124904b64c089ec81a301240fd88210212208c3d380c30c9a2054409836913de2214475869501a2179c0fd80490ed210c40818a7e81a32094165849502520fb2061c82103f6204c1b480b51261020e409808301a2030a084c82103f6012440d8823021219645ac881306d227bc19f80a9129220544f88825092a04a41f64109904620842f381fb0092040c5b38661117616242c88657102a29fc216881d0a02140c29d86570942155c5b687ef0ed22704216881d020614d432285d5021208744f9812d080e13f4253874d06fa148c110474d8e9a11841d64b6d83520eb229dc825059614ea5b3c1fb09ee204a1dbc20f076d27c632c87ef0bce07ec02487110ed22864511811d042e17842fc894b025227c229dc82502ea14ec5b2c195151927464b78a84848b2acc52940ab80ba02aa0b7c24502dd12a641082b9095125de43789d08b07086c10c8582910b207411b8884876f08641db46f38cb214321b1c2190b01033e4098083019e0d8c061406f893201ba1dbc3b7080d0dce40e823706e62212350c6a110490156251867f0de500ae4bb802b00aa20642e985db102d28463498a1092ef25dc00c8815003a227440b85db103125de40a85df02611d9e4bb8766938317543ea47679472205c4d989a312f61cdc3b3454d951218742a646698cd230624b4c63312d227024e8c9d10f152d8e5488a538c3a28fa391cc250f821c8c5d985c510a22f243db89eb14a52b0653a89c29533031c2d444eb89b20ae4183413f9532209206ec3810252037409f84ea80ff01fc5604b3393ba0582526c64514990c5621683148b0719142c14b21904a2c6c3a84b1181121c32342c35906a21a12577cb490e851ae610c86b8913f201c331c85d185a198a1e5c3c7113e0f2a522c77b160a27742a54a118ce6224a4ffc74b13fd1d9e40989b30ece2842514c815023610344564a1d986a1e1c61b4405881a1012509cba7009925f624a8a289187209428a89f6893b284c24e881b052e2072446ca1d148a223232ac8250e0225f22eec9e51112211a2e4c8c3102e17242ee88148c8715643218654945711d45158a26905720ac4104a41846e12841b98a4095b31bbc5824aad839a2c3a4bbca3912ed2a1631989c111132a145ae4287850e22241414aa9903e1bfc4264a8389320b2c1804a11961a25743b247bf885e1efc40b81f3020600f453f486d903a005c00a892514211b2e36586c90d7913de04688f710da25e201cc4f70071285615c881f05960b3c0818823094220dc44c81770f2521ae53f881488eb11d452b8a1510d61cba540c5db10311c8e5c8881f184a1c8a53fcb11102d296640b81450b8607d4114c2291139270e4d2861d147d19a64f086691789269e40989b312f61cda486ca5712260eba115c365003a08ac59a482b86ca094c41547fd960a244c3bd45d3902607cc4d3443d82ae054c21e4319913a1ff4189c89d06260c6450045bb91462ab20afc81702be26ba151c825092a16ea14fc5d3121a190214cc299054616da14cc299053d1fa6413898482932b3c3f440a3902e05340a480f9007a136204fc0a3013e270c10680a31036043c1e249a9951218745488a5e81c303842c545858b0a0e1248cc919103d0ebe1d78a57142a21ac3774977969e290c50a8a2b144e)) (q (ReplayFast.packedGroup 6 0x289c4cc87750bb60f5c413883302b628ec4d1872f161a29942ff800b103a03ac27e88210bc2178c08e87e30ed2034c0878b3f107610bc60985590c8a22e41a882b90942040c2fc8095102a00d401b8a2713321dd42ed83d7104e20cc0ad8a3b13461cbc5868a65021e2cfc41d87690bfe13f42ac86451172178c2f0882101d617146128ba7012e0da458480ff0ca2037417884d90942033c22b82aa819f0bc417682b90942040c0678941114602740e340dd92962e4c5e885b9109e1edc437847117922ecc12280c2812f205401b80eb09b204742ed85ff09fa156432288b90bf200d4215882106a20ae425081030ace0d1c12b809705e6136a04bc8150942282c52d804f01be0144097858b097e05ac25e409581ea0dd41b48b0901fe194408a8387012e0dd43b487e30bfe13f42ac86451172178c2f080eb0942040c5a9881d0016027c13680950b3e2f4411e89b70759025e04b83690572025411a839d019d025e4a5884a80632604018409586ea1284081881d1146025411c82f70da62cec272869f0a85025645185590942040c33782ff0cb2022c04b809501b9045641187690fc615643228351057217fc002822f169a19bc04786610b56133435785bf0c5a0f6c59c40f586061c4c11a822f077e0ee404583870702037c07a81a70229075641185ff001603ac27e88210bc2176c2f18815023a1f8c3b480d3021e10bc1a8853902ae054c44e8277045e085412e8b3503fa0dd40ea83828a73205408e812a81a7156432288b9057220542508103128a0534069889d006a2d3449a808b0252252a18fc5ad116a019a11ecb0d0bc617846238ba718e6256c4a5823d172619642dc89a915662984041831e8a53169429c84cc82ab1284081814d005e1c7c0aa889d045e0f1c2948b3481a7208c1a882b9029a00bc450889d045e085406983c7144219ec425452987c60d9c1e040bf817e28ca27ec5d1102602340f980eb0206205441082b906d21c4c450882309fa176c4098821102a23ac07582b9011a0da438988a113b612840f98103023a17e401e84da89fb206c08785db023a053226dc6ad01c912a6639858e81d7174440e881f104214d432285ff0fce208c3b489c1102a1284081800b0bc2176c2f1811d1302252c387892d01c2206c075808d06d223ac4788991071a12a2075c8130ab229dc075855914ee17fc25081030bee211404786e681d70eb4254804b000219d411c88f50daa28c4342837f0e9e1d1c27e808b010a25fc1c0803501d6107421884db0f0513f6409855911e20dd44ea88310a36198408084e481d72054075812a89b700bc55044c9811a12842dd82350d6d12be450864103f6047405144a98bc224a2063cb4916ba031a0a2c9d3095d002e2ff8145001619142ac8640894f0ae41b48a32893b0214180431f968e0c7c3914471988e31cc3c58bd1139d051640980490bfe002c322882106d2257c0a241b58046008444641b1836206d424e42058406081424e445b8032006c44644438c66274c06144078ee21f4a202c8250bfe29e21f6ca1b02c10f2659e85a90e8626221dbca1313c1087e40f8b930b8a29aa075c0eb1139086610f82190d650ed64f58c7512290e9600084c8866710941cb833286fb1b34368879e8287050c54843638e5e2c321adc21f0d710cd61d0876908b50cce08d840486470ed41e0416f885a05ba16bc8eb05ad09d626d881c8443205451285f115b1086e0f88322842f17844a5420f82f62cd20ebc9a514a505be24c843d0b85058e101835a828b204c0f9893081072a2404141438eca244c586410993660ebc409897b131e2d3c3f480f102b628943b289a8820305dc32040ff81e2188c52f40f1961a26a206dc63d001501c640987c900e20e0200ac017002a25fc4b540d9963e2622067c257114d032e465896881872d1c4e840c197762ef439c832f064e058a041cb0d16c501be10d83628017138c08e800b0106196441188210bce07ec0248103105e13740a285e9103a043c504882507420b140ba8b648017195c40a811d03f6208c04188bb0cb2164403780c1103e17145c988250ed21f8c5a58a79174e31cc2f38a3b001616544d98b4f1486243420188330fd22cfc41d8a8917a20124081882f0bf2137440e8b53188e17442808815144e056c3e281570dde075c5868a9114be19442dc884f048a2d1c4e88b5d17662f242c78b5f163e223404286e6818320944ad86ab0dfa0eb2037c5e71476002c041859513662d3c521890d080620cc32c87e9167e20ec55981350ca2174451386ef151220540ad8b0d152209145a3896f0bba206c2f388210182020c2e88a3b0b2a26cc51386ef0cb22a2440a815b169e290c4868b0d152209140fd8049023a1f143f48ab3026a178410b84bb188e12dc25982cb10462f44612810301a217e440e8b5302aa055c2808b5d10c2030c065881f17260d444e8806f088611ac6098c75054a2162065c1570932032c189889d045e0c142308a6c8197008445b40c382aa040c24c84b709660cdc1af83351402251c061808503b225e2061c89d045e0f641e4844d099e04a2041c0491046020c53c895b104a1da43f187cf0bce2084409836903f60b3c25186bb0ba22054061881f12ae227408e85f881871bf437f83ac8107030c40f85d1102a047431f80c1104212dc25d82cb0092) (ReplayFast.packedGroup 6 0x7c21285ff0c8a1f74257808d0e25026e15c8369084a040c0fb808d02be1c4a015c2b906ca2a5c42f86f0803f20844b8800b8bb6002c4128495005608dc216800f0fb2040c1d0839d0796026c05b88230f5217040058825092a00ac11b84e315aa183440f8813057a007c2ac80cf13761dfc33c882106ca02d442d8116816b126421e82bd046e040c528803b02de24840de83930092023c0fd88b28137206c410836505962b2c4a98253149e123c08380b5157a01141ef809b028e0a3408688a881a717c42f983ec819f15641008162816f002c4128499102a00ac410836505961f64007842d046e040c4a98acb073a216c52d83cb022e0114083889d0bb6170a056cba7015902d6410835509660d22056c887012a2eca055cba710ae213c5d985c51722030a04ac7c111122622028c8a1135d00b61658820805717446098823144e26645598b53103a002c63a8825188e2e9c015881f17261714016881b167a197c2ed8a3b07ae0ad442085b9109e025439f87e9015a04d45e88050812b00ac40f85c5174e2e4c5a9881d005a206c32f88230bb60ad442085b9109e289c4cc83d7104e28ec59e8c13102a056c559800b104a126463a8c47102626d40468b150dde268c0558b0d17a2299409a8050805b00ac40f85c5172620845138999102a056c5598b53001631d44128c47174e00b42ed873f12f628ec1eb82b515121fa406780ad026a26cc10380530b722ecc4278bc9134619dc063893f17a2163a016c02b103e17145c98103184a002c41288210596304c5138999102a056c559849918ea311c5d38813136a02341b486b707e62c541d789a315e6292c45080ab104e28ec15a872f161a299409a820700a616e45d9884f179211dc5e889eb139a30b443b878b187e30d409e83b9124500ae32288211046207400588250a6a1fbc0168a27134611d441187ef0a6a1914410881502b62acc005882516a631d4623802b0bb61cfc4bd80b514760ad454480cf026a02b44d98207119619dc5a485dd17a20252016c81b0d2a1e9c3a5867b0ffe1af436e802d0ab223542bd84370ed616fc2fd8779049e185a016c10305961264409802d03e602341b4817501c902565d38b4916ba031c4c48bb310ae304c44384770ab214d46128645104602dc04a8b3f0e461d2c20a83f112e500ae08182cb102a126440987c303e602341b488eb0bea276c4518ae1099603bc0c6802b09b502b640a815b144e02b2067c8eb099102de60987b7168e2d745d380c713122ecc0a480959826208c22d81b110c2025205ac99908ea209c5328ad714760d8a056c08302ea1bbc47b89b2805b204c1b4808d03e600b447c80b5123502ae5138a3b03e620540ad8ab302ea285c15588e4813f029c5884097986a30dc1ae89370eaa25cc3c4878712a20c3c2808acd04761c4a00ac01516410256580897680a72d4c40e88cb088501463db8b5314c22e4c612881d174e110c5a38bb316ba2f242c789eb127e273458f8c2d08b606c443b8861137d002e00585d11029007e042830f0a9d002e08e804f003e208400585db10be00ea027c1f3140e29da01dc365085a08dc107401f8bfe207c3f384a1001610b411b810310460f1c00f86450bb6156408e88b9005e1c7c41083650062142200fc813003e2082018c2cb059e226200fc4a1046e28544d0400b8ba2007c40d84fd01d61284081800b102a176c2ac8821023a29dc15c88230fc61da43d3810f029a00bc38f88a1094e00c4042871306ea0c7c052403190462d1444e8375000a08bc5a683c7011e0fa426689110f01007e2e880eb10420ae427e84a10206002c2ff86450ab222e40188019003e021418784a70e260dd418f80a48063208440a84fd01d6128440e800b0062055c0a9889d094e0072018c8230ed2304c01885ff09fa156432288b9144e26643ba85db07ae209c4198a3b102a04742f080eb10420d4415c815b02062d4c40e800b029a17e4215841f021e02dc0128b3f13661bbc5868a651076007404a841d0836210c218825d00962f441c680970bfe13f42ac864511721284081803b05e223f4373403b81d60c245e88b3f004a13f405b85ff0ab2191445c815b0b8a12840818b53188e2e9c1a48ab311fa020c09a820711962d1c2ee8b5d109e014c00d804f03a60144229803a80a717142508103174e22341c38b1f00a6262413d8bb3013e0b745e48381127e03842544097812e0dd42948755147a23f4420823d01c202bc27c8380812f0e340818303046a0efc3bb40958062205408e85db0bfe13f42ac8645117217e401280b70942040c04a8037009e01440568025016e23f40554095902a0474095403b897e12f200ec4a1003a008c117830b022a0dd459a40318bfe13f42ac8645117203ac41082b90942040c00580310032007c042830f094e1c4c1ba831f014900c651389990bb60f5c413881502b628ec4d1872f161a29942ff84fd0ab2191445c8775106604742f080eb10420d4415c84a102062d4c40e800b00621074209841b1046304c0aa87690856043c2188b3f04ba2bf41f0804b10762f441a38b09071a0dd41af80ff0a5219443aa8a3d047a03841a08453133a23f41c082ef007604540e9403189fa205408e85e30bb6178441080eb0bfe208c3f1876901a6025444e8215006224d204ac823102a075401b813d006a))))) (q (q (q (ReplayFast.packedGroup 6 0x29cc49b837f0a1607ac4f1843918320bfa205c61d14bd101e3f08406835305540d444098df6278c58944039032176c40b43f9956e06021f8ca8710350fb629587308007000c2a043e1900e0ee21edc47b092e0b0454943b5876a206a1dccc1b07150ed634a892a875f206c33d87b5109100564108825002a14da101c9a304062c12197cc3f065d0e8e4bd8440871730944398c29188207f421c86e903ed0e0e30e8a8914ea268c2a684f5040717b43bd8a45040616ca16cc5590cba06a432085450e6215bc2d142bb823e09a6250882105720da40468269068618843e4823513b20b6415d41d794a6075c4ae8162828b2d4c40e814508810dfe612887286eb16cc3bd436390e61cea1aec7df14550ce65c9881f04ee0ce21aac40313090d1607e809a868330fc60c8c29065d0ce602985b904f1099e61484391882099a197c23d16550c9e4d88c19185231040fe843903ee1a3c61d824911fe04f213ccba70b8a09e218fc8cb05bd09e64278278853f083c14f4071903a204c4368070862f08f460c81eb048a0a020c0ca73187e202442889e30f6e30641238c2903010a0e22d8b0105050c2634784a507450a6e14d847485ff30a40ea8c4110110bde623880885e72c1459987fc85e3304c49942ef96822232176c103092e17340748a8e84f7232c5a380ab16ba1edc58f886f015a09ea168c7c105a2025216fc9e50bba0b4632f89e6859f309461f8c41186a30dc49b8c2907d619a213cc7b704f10b0e1608820856b10b44b1426d90a20cf423b826c853f099c21c429b9226158a0aec1d508710306060800302b90a661198baf0f6e08ec14c4149875e244c0a4429990de27ac5744283909e24743db83b484f707ac4f5827b08dd0a0661f84391012075213dc91703a909e648e826c84ef2d4c40e884113a619420aecbbb177a0cac197832702b909c61198baf0f6e08ac136c86f13d6083c5398439187e099e40481f6849f1c645e3848684972f14396424990fa30f2123c85d10e1091642e8c2e847b2734438423b976a2f2a119cbb310ad08ae5d98bca842f1dd441a42158eea20ca107cc7310f507f6639881083ef31cc40741eb98ea21ea0f2cc751021075663a880e83a701ec2924147828e2072033c067102d071e2518aa0835b0a7c40c41a98bae2062006c00d0985005e00b84f8834f214c0f240bf8bfa02fa01dc49f007504de09b881a81a3034440b419b93fe207a0c6c29b0531008e011822a82770b4409d41858ece204a0b7c643103105ae2ed881882c7054c283415f881607aa0aac19b0351032e065805282a711d43b240dd8cb2156406e401584b600520a4c43b14ad051e4b182830d160a1209fc1fb0de5018e03181c0822b16e4428410d92c204f207fc8d7008204a207ac39d046503be30986150d0103ae21788d681cb29a42f085e30a2900ae40d8b3d005503860248a7e81bf04a411983808013196c00440dd8a02169c4a140bf8aba099a04dc81b06a22c0a033c42d023a05ea027c04501a10136412808708f61a8201dc1f5097100be59e881b103a2d4c32f840880572d1c140401f856e0c5c403401d8092141426e400b8cae007c00e881f013615642ff864500561d2c00586a30c81002e40a801f003a207c3f38535013615642ff864500161ffc55289190c8219ac125824903f6103c2658185151900ae0058815003a207c410881b0666037200ec657013615640058425003e17fc4108645102a046c015881b0fba190433581fb01b61c7c4b684a1020600ec0ab881d094e00bc00e889c805f019c052402b813615640158a4d0b4e033c4d18a2708ea002c40a811b02b617144bd8425003e17fc5e888210c8a2acc5d387dd0c8219ac51d82b503f616342c38a890e5e1c7c4d9810915da1aac041803b0cee2e4c1038b5316920b0c2dc88cb015a24fc42789eb13c2126c42e8823182625cc2f28c1910e231cc6178c3f12ea2b1a015c3ad102a2084005804d1036007c19981030942046c15c809b0ab210942ff86450fba190402780db0e3e29fc017814d005602fc26c881d10461df413c82df0f320074369889d06ea127205bc4a1103a0f5411b8365008a296a026c815016e208c04d80cf1566268c3ef8a2708ea1fa409a81030942287c544800b0236056c41082b90b8a25ec2ac8425003e17fc5e88645174e1f740278a3b0e3e29fc017802b0e5e02fc40e8b53010626cc576865f1082232c33b89e516920b0c42780ad13d6126c0268333075a20743f185ff00161dcc349877d04f21e9c3cc895501c101366098ba702d201344f0885d183230bc43b83ad0b8a002c5d381ad03361dbc2f280de81c323141c540df98e6252c2c98b9314d502de39f809b9292026a05ac1f309ed026e0058815104620844098369003e02dc4108813016a002c15c834506a6026a05bc81f016e157c2ae80df0bfe208c3f1881f0ee2270429a86450e1e1d2c33d87d10afa246447987ab06fe236c2de883d06720f6c26587b1048e093c4dd83890f1a13c42d8878f0aee1304138851b0c69037e40d833315a204fa05bc81f003e208440985ff0c8a002c32081fb016e206c19980dd8f36178c10b40b7903e14d441187e306d217fc322870f0ffe1d2c2be847f13020fe43b888db0b7a0ce424484f68137002c40a811b0bb6026a05ac81310420ae41b4800b102a) (q (ReplayFast.packedGroup 6 0x8440108b3d05821d4419a89871826043c014881d16a6100c32f86950ba2176c3d1815b0206289c51d83d70bbe2acc3978a7d125e149c09a8ac1108229845a3802b05be02540288b3d1046125c19a881910421d441608987005220742e88a271346206c2ed8a3b0e5e0084201815b14ea0f5c53e8ab315822d1c5a987df042224bc09a8a610056025432f83930a4e210416f8c250bc6177c34a85e10f721ef43d1810f18260e9c23d861d1422136c29083ad151215341c6816907b62e7403c881b17a22acc32f8c47167a268c40989b312f611b40b788051726118c11d849113c61c64428848880a302b405585c508ee024402883f281232e9c55988231036207461285db14761ee43de865f16a6311c53a8b3d1346204c4d9897b03b62f440b489eb173a0edc5398baf06c606044038c35186e287449b864f0f12124a03cc041030d00a624b88210c760e7c1ce88190ea2206c41182c1130e043c19a87a7004200a440c80910042208c40d8821092e0b044c388190ea218ec1ce839f0c6e01e434e869b102615640878a0307da1d4429083ad092e18ec1ce8751058211ec1c685450e06074c1ed8117034201140bd81cf01a2170c0d681f5164d02462ed881680530d9411b8a4f01221a5401440918db2205c2ef843d15cd01e659e89a30fbe29d41c982110042208c40d8821092e0cd4160898710321d4431d839d073e18dc0c28a65107606244d486511512204c2ac897b1366043c23d861d0f4e174454586d9144e205c51d848d0bbe231c0ad8ab316b62d1c1d185a912de17745ce809500f21e9c24b83350ea20b044c386d9102e040c2f185e10a2a177c31d839d073e18dc409810f08f6087433d86730a420eb41c687310a8a074c1ed82e30342024458c407991561b24111874b06b206b403c807707b601142e182b5113a0a1411682868447206c3d38497066a1d4416089870db2205c08185e30bc2145454588c70c760e741cf863710262f440878c47182608c435a873910c20cf44f58223102e15643a8838d0c221cc41ed857307a5088e1c288d1047230941e381810dda200c1118b92835b06841728aa705c10246022809106a629620c4c81b092e0cd416089870ea218ec1ce839f0c6e204c2ac810f08f61e9c30486590a92226c19d847b0ea2206c24b82c1130e18ec1ce839f0c6e204c2ac889b09be069432c85490c12043c12e86950d3610d434d869504ba1d4431b88130ab2226c0d286590a921824087816b102e040c08e814b035a0eb40368189045a13dc171443582d6205c081811d035a0eb40bd81890aea15cc2a88ac308690cee2ce81a509be2a2c36c85e1102e178c4638b1d020601b43eb81ad045a13e445586c9050a0cec143883f0ec22a8a27cc8130a92196433983ad071a062449282e30ad613de2a880f3160d13be40f83a7033618243f085691382194c28d445d903e206c3d3867b137a0ffc23085e107090c7640d881f0cf61e9c22e86d7120e0c742b244dd902619642ac8b1d145e2ae226dc5e30c12206c1d387690f4e284458e851508420eb43eb86530a8e1d242e3850f106214941d487570ada0b8c39a8394825b2cf45a38b5d103629d44d1812c89331d2c22d86db093227220a5c14b102d066e40f85d5033510765cd8baf0476124424d880104961072141c0a70e1909ee13d81b11722207c5d3827b01860a0a18ec81b103e1d2c33d87a712061af4268831d138a0ab2265c81b0e961dac3b68385043329745a8414b82ae00fc0a541ff83fe08641204185902625ec4d989a314fa05240c244c9944e054c53a81d70919008640c85d11029006600c80208987068402c81c08043008447188630d050bce2ac862e85af174440c4221844e0b5a002c4f505e6001411044c1934626cc21d87fc822318745448a7509020442213c93b150904463bd8111091d00ee213803a897f156432384ee83c3116c0f082a4897b0abc06344b986520eb2179ca751512187417944ad86a212b41a3446d88da0fb2112c4a10236040c3ee88b912da089437344af90361a542f0879f06ea0e143c886710d8222aa215cb370d550dd637f86fd075907e621581f8844328944d1822106e90bce17984f48953156432c8518892715642498a0481a71f7c53a8211144a11d44978a7d102a102c52f80d313ba058a102c01900362afa100ca75134611d453e8a91167a206c40e80b1163e1dec1028200894f207454d838687a722e40274265903a10b4022826507a51296460889b023a04ba24fc9a30fbe11d414d8667144d127653a8a2502c612720c4c7030311127630e8a3e893307b446a41bd887a06f21f6c5590bc60eb429083ec891f29d458f8a99036a05842a642a790361a6c15340b196aa22f449c80b085df2b3c17783a2849f093c3838b910b8a092a205ca75134a102a244c7b7113d121e5d781808727084410a4271812a09c2096c31b163e04b41c982ae84e309e44418270825b2cf45a38b5d02590b8e10e807b0e120b8a241c36d0f920d0a096c5a9163e04b40ed430998760c221c9c393040a16ca100c2010db511fe1b68237133d080610085b288e318cc4b481b508b6078c51f43fd93460ff21d1c9a3102626cc1d1443b9346269a20ec4830cc510564f285dd052e259a207c937187d0ff640989b312f60ff217fcba7015a2e6c4f58baf0532) (ReplayFast.packedGroup 6 0xe4c59e8ab30a4e311c25984b70b8a2e9c23d8211004225ec01988190146176c40b4033903a2d4c201865f0bb61744504815b108228ec6128a2707ae10bc2ef872f14fa24bc20589c314c22d1c01582df012a02b40558147092a089c15e895706d2292c44e8ae3007a1c6c0f880b30176158438982831316060c01981250255051e4d982af0c3a2ab40b48b9d119a2ebc24d8147184a311c254875517a2060460941479512193c127860b069e0d8a08cc81b153a2a7c31286270c561d22051c8190bb601c415e849512a60c2c1b2897d005212dc2598021062610b440c85590976208c05c881b0232028c2ef81fb0cb212d438240a386ca08dc17e808f12a61e9c504837d0d9e177c2cb87cd0145046603882bd092a254c11b842d0042089c1b2847b04ca293c12f82d500be0b7405082db035903fe21681030d7d038e2168937027a00fc0a340b987421da41514071904211ec40d88230f4e008440c8071103a100c34a85db01fe206c038881d0cbe2d4c4d187df14ea0e4c59e80291566149c42082111032100c41184bb0bb628ec14d892f026a29844f28a7d184a00840ad8695188e225c23d87a712f615642f180b907421da416240b98ba228243d185e10862289c3de85df0e5e2f444e18b47005602540c4861d092e040c55680b9103620642f18bd101ba136c0718b9318262e6c3db807913d629cc43981eb087207544048c3f12e621844d584a881732a242a680b902d226cc5ce880500f227ac24d8119089e28441d688d70a42151439881fb0ad622e208ccc13033503fe40980ff10460e843b482a281ff10c42ef849702062ab404381f301fe061a071c3ff0b0901c623d882300e20e843b4849508bd031640187ea8123176c40c40798b8a0cf2038c81904620244154839f073a206c03c869504ba0084216810300e220642ed881b004200a425b84b300f220642ac81d702b6024434a8b5517a21a7434d8ab314ea2cf451d860d030a10ec4e18b4716ba2c7c0e98b93018a2e7456782230a99031659e80210052206c03c86950d361a745e88091096e12cc40c855903ae074c5c986fb0e96208c33d8a750c1a0614559815b147610ec4e18b4716aa268c3ef8211053624bc2058a6116ba2c7c04a83930a4e194420a89b312f6040c2168c13092e187425d8c470f4e0cf44f585df0ba21e5c2e7817b144e0ffc09f8a89100a0302038c81300e20db430681f3008e1f2408c80e3018a0542118c5db102d088e1ff83ac827f24dc2ac8861027a04fc0ff41d788f62da45b581b508b61a9c0c686a50af1074e53a860d030a2acc0ad8a3b0876270c4d187df04220a6c497840b01862d545a38b5d0726149c3288a61082a26cc40c855912f610b460984bb188e11ec4118b1f1736074c32c85d10c0a04743248a2702f6069426f81db027a0cac567833d100627ac06041d3982606243db815b16aa12ec6238ab30a9a2b3c401823b13d630940cdca73059e21cc4e541898b8a21420acc0e71649030642889e30f6e0c5a048c81b00f200a440c88230042024440c84bb0d3612cc25b889708f603042ac8a0307da1a7434d8521021e1a5412e85df0bc21e5c2e7817b0a2a15140e981a1035a06342db8331165d0306409816b0c1902462ed881680f3268c3ef8a7507262cf40148ab30a4e12ec6238819096612dc44b847b1036208c3d3821100421b642e8879f062a205c51d860d07ae289c463815b0876204c4d98185125e102c4e1897b0ab219445a381db17a225bc2ee85a9079201e440d88230f4e00a425d86d9102e113c3ec40798552304c04888c70bbe205c10e867b0ce62e4c1d68b9b071a04a402280d10b8607bc0ac80c110a20cf43db89eb00f20dfc0f5843903aa202461f875d027a0d3403a409191561b245aa80910e96240c0c48b9d159e2da40da818d161e12620c4c73910c2214419e87b713d608f40f5843903aa202461f8c2514e5024640d88230f4e304c01088c7005212ec6238819112e11ec5c98b9b01221ce44308851067a1edc4f5823d03d610e40ea880900f230fa048c8130ab2206c27885a704620d6c1ac8905035a18e44934079984a29ca014c8231036206441087a7092e00a440f867b0e9601e440e869507521b7c36e86e10312206c014881f0e96208c33d8821012200a403c881d1046206422e84030206125c3c98029103601e440e88231032208434a88130336207c236881a83370b2c18e4189859623bc474824d048614c40c485d5055a0fcc4b8874110261e7c2ac857b0f7a20fa03cc81b0052207c3a588230cf62e4424b87a71042268c3ef8a750726084459e819b103600a440f874b104619ec410809100f1066e1658365046e23bc4748a5112a62b2c42d8c13120e159440989b3030a25ec532883b03121d5436d880b16aa21042dc819b0d361a745e88ab3026a075c5548a03070a205c1c7822283af131c4b88129188e0994612827b102e28e421d81d68447099406f419b90361d2c33d87a712061c2c4554189847e207a048c3a109961ebc269884c80f300a440d80790d3a1a6c40c882310420b2c40d881f092e1d2c33d88ef103e17841d684c5109901e640c80291046208402882cb0639014640f881b033614ac028869b0759014640f85d510361d2c33d87e10ed21e9c1214029892e206c41188211032268c3ef8a750726))) (q (q (ReplayFast.packedGroup 6 0x1d2c37b813f0cf61f84554814c830f1764508852105b105363d3889911f6183c38e8a5d158a1fd2054c7a71379029e41286091042098c1b683430152029c56d89f511ce237450684830fae299c436814d00121a5428782128307174440c418185720d9440b823702060c0c59a830d07be0562091c9eb1836091424d838a80af0d9440b842904c61f641cc8237020612841cd8a4f078e048c02285c300ae186a090c08d102e07cc4108369084a040c250826915c20aac09081cd1356223c11784ea828f304c0a34167885222c407e829c82a323842d0414d857e09820a3c18900f21edc4f58a7310e60b3c14f413f903e1f8438a41378c16304c1a0412b9036207c3a586f70fc219ec300890703fe1342092c1b503c104264b08b9081cb06dc0dc82fa8193201c60d860b0715030661a813d07661432041c237085a0f1a038c9e315620312034c3e70645010640b8103094206f2014c81b0e9620942ad832904322602010c8190bb6205c01088190082206c014881d1046002c2ff8a110ed201a42f185e1075a108428a890914ee023c0dd40698fc60392026cb9b0099014640e89a317362e745c98169075e13d4513877a809b01e44f58ba70b8a121a020c8211032176c0148b531036207432f806915662cf44d187df102e28ec14d8827042a149c4208051172616e440f8819097601c42a9815b00422f4434a8c471046304c3d38937184a020c47e88130552205c1d084310bbe061c020804c81070d5409a802f03121edc43781eb087207544048c3f14e627ac03c8b9b0056020c39785d1144d0146038802100a2206c41188d90fde16fc0b382a880e320642f180291036207403480211032014441185e100e2206c3ff87ef0cf621941f8407191b20aa440d86950f4e178440b810309c6225c25984b7074210fc21885df00e2033c409818700820132038c8170c8a206c26b843711560d6410e867305d201d42fd8421117208a40a640699036014401088230ea22362028c0211032002c2ed881680672e9c2e2893c8053206c014802110321ffc322874b00662054279867d10362054279819d0f5a0a9c1c240338042206441180510052176c30688130ab21e9440d867b0fde1d2c29a87a70066132c34089070b7a134452e871713f213b4262402980522082019c81b09e2079c2bf4029903200a425d881f077a00843228033148e00a440f82c109761352019c817004201c440b80690042206c019882280e3002c40c403380662062034c029103e12ec16084d48053206401080690052176c40b40698016176c40b40518016176c40b4029804200a440d88230067174440a85df0bc6178428a85db0f4e1da43f182b310fe128c216860d020605ec40985590a2229dc1d680690a1a19cc11681c70efd00a627180511566268c0108029151200cc4d9881312f6056c2e885db144e28ec33b88231036207c5c98b3d0c3a268c3ef802100522a2410b80331366204c4bd81490fd220ec2e88a27021219442dc85db1476056c22a80c303122d1c5e880cf1042311c2d48b9b00f227ac24d8c25182629cc43989610eaa0242028c5db102d001e0f4800680672a0430640298052011c0f9899301a100a647e8812804300a44d187df14ea0e4c108802110462cf440d8033103e2e443a58051103a2d4c201865f0d2a04dc1d7891f0dc2056c513847514fa24bc41d88410b72208425d80c900662e440288b531036207432f8b3d13461f7c53a83930422207c41183af144e11d4497883b108216e453e80210806056c3a5891f0dc21b7c3d3867b0a661a5409b8029097620645598c470bb604d451d8c25005e298439789c3168e00ac03880ab015a03042778c1308ee2f4417f40c990322acc62385db151226a43e88a3b184a18740818a91005e29843978a3f0a9a2d1c01581691736200c11d80c91032206c6128c470f4e207c33d874b137a1a5409b86fb09222f442f08c13098a0fe2064cba70f8602ac05a897b018226cc414841d0f7a1b1436389d505990306056881f17221da4609847717a20bfa038c46107fe0eb2028c819104201442ed881680a3208c40d87a70066207c33d874b005212ec028889700e202cc1b28021044e10b424a823712fa0994081885b124a04a402f87af14420f42048c1eb182629cc140407187421f62028c8190042024409580331722268c3ef8a7507262cf4014881b10422acc29382111046008403884bb024a28ec14d892f026a19442dc87a7103e19ec3a580b316aa298453e815b17a215646238365096612dc37d842d092a08dc306843b134a270c2388b4716ba014440d882100e2207c3a5854901461a6c23486f511a21ca439085711329014654480190a9a18740818051091e2e6c609833d13d6032412e8a7b00be0a2409f818d038a03040e0880307762b3c2d286da81930cf44f589a30fbe0e4c59e8527042228ec14d892f026a19442dc8b55188e206c33d87a7019222ac51385df05de038c40180c08257176c40b40918122183440941258bb62062059c81b0d962822051c223103101c640d881f0e9619ec1d084cb0a561be41fd40339042208c03880b9057a206c014802109762064019881306d2028c019881300e20af452840a3903a176c504842f0bbe12544ab8a4b0f7e2b8a019c81b0052208c03880b9097620644d187df14ea) (ReplayFast.packedGroup 6 0x55455483ac81ef304c05440238042206401d882300aa038c40980b1104a205c08e85591136206c07b8821104a008c0d2810f12c205ec1c340f7826e207a071c021104a206402a88230ed2195425883ac80ab205c47b8055103600844128823103203dc40b881b004200ec07188130162056c4d187df14ea084451d829b125e29f44d4861d15122a444d9843b12f61ff44e38b3d072620ec3288b4712de17740558ba717a2311c2e28ab3119e153451383c90636110448e83b7119a126c0548c1281ef207c3a587e10cf6055455483ac8163233c40a405581c62e9c59e89a30fbe29d41c98211102e28ec14d892f107629f44d4865115122a4430e8bd1103600ec010882510461da440c87a70bc6311c308860f0a42297433985d10f3e22ac40a8a270d922acc0ad88c70e5e2d5451f8b050a9a29845a38415016202b405580f7076e28d41d18acf130223ec0f9805481ef2f444f5849b0152304a02ac1b500a9038e59e89a30fbe29d41c98211102e28ec14d892f107629f44d4865110460084412881900761da407188dd0fc22e4c2dc813f15122a4430e8bd110362acc4678a3f102a289c5a380c302b61cbc0c4854d06362e6c03c89eb093603a4062860d074503a662380a91825038e0108819104600ec412813f167a268c3ef8a750726084440b8a3b053624bc41d8a7d135219445448a910c3a2f44410881b0ed21e9c2f18c470c22183c2908a5d0a2a284433988d10ba22d544558239184a20545138a611566056c30685df0e5e294c2a683a3168e10541e4831b173a0d942e2896101c603a2053c81703e61284572403b9046206401088251036029c01d881f0e961f8433d8aa900db20943048155075900a640988250fc21da42f080288077280c0c1803b102a208415c818d00d900ee01d881901ee002c2ed881681ef280c05380f7102620640108137904a1f843b485e1005104863ed87b306dd03de01d8ba717a2204c4bd81831366268c24680f7005628d45c98819014e207425485c5167a1f7c5138475104e29d44978163102a0c8420c8b47084e247410a883b0ca216e442789eb093619642ac882105720084412881b184a182c43983a7012e30fc0fe843903ee1a3c61d8c291832304a07bc8210306205401d805e812f204c61a8c37126e025c3c487631299029e01d8819014e002c2ed8816814f029c47b840281533064122837f041e309413340a79032176c0c18815167a187454489a3144e11d453a8a7d152226cc409897b0ef6271c5a3803b0fbe1fa44d4896f1036205c0ad8a3b0cca0c6c0568827042a20ec32885dd01562f444f5849b174e0084053803b10362cf430e8a891346060c513847514ea29f454889b3102625ec3bd89c7168e205440b815b1476199418d8021094200643ef87e9135225bc0568827042a20ec32885dd01562f444f5849b152e2acc09e83a3076e02a2053c81d16a605a432f83b7014d03c607b8158814f056c30e8a7515122f44612860b156622041dc405f82be205c212811b152e060201dc021103200ec41289f70962017a036c817084a046c081811f10aa04ac04389ab13ea0e0410585b680bf1c041d6403b807623dc201403b8042206409f8b3d00422064410803b00da053430e8ab31512268c0c18a2708ea29d453e8a91147e2d1c3ef87e9026a25bc41382150a4e19442ee898f102a26cc1c183c91026156432e84ff1116206c4128187103a108c1b2823700be1ce442883d5009224142d28861040602c45aa897b17a225842a586db159e2e7403c80a713d628e424d880513c602a2074cc1304d902a6612813680db20640108825102e23dc409855900da17fc3f18a7711ba13941d081a680db206c0c1803b1032008403680a7102d01b640e813f104a284440b84a1003223dc40985590206109440a811b165210041fb85e301d21484112889d08fa07b42e181a50bde01b2053c4010fb100ee0b580211032060c40a803b01e2029c40e80a9103e048401d412b811a128457040a9903619ec054819a814f20943fc86091042206c13183a716b205ac09f8513102e194c05340f19032176c01d88f7102d032640181468077206401d8021104a2b6c045c4b10caa0eb201dc03b0bb6206201dc8190042101459e89b30306289c4d1881312f6205440b815b151228ec22a8b4708ea1f7c413815314ca263c078896f042a20ec32885dd17a2206c53a8b5b0c3a16a41e4803b103a2d4c0b4865f173a2acc402823b13d603245e88b3d1366060c51389a3102625ec40a881702b62a2451d8455168e11d43ef882702a629944c780f112de2d6c1e485a9007605a45ce8a751036207432f8b530c3a2acc402823b13d6085441d86510bba17140c4849b0115032640f86fb10a2126c045c021104a206c508865f0c3a060c40a881702b628ec544881312f626cc5138bd110322cf44d187690bc6309429088dd15661f844028b9313c61c64064403b8306204c40a8817023e040c25088190ab20084412881b15b61e9c0458815102e20841318237152e0d9408184a104e6006401d82b902be119409588251422040c2508559102a178c3ec80830a420fd41ec8225070e07b4354412b84ca059c144408b825607ec59d8399011629520cdc82507fe101a0c6c11f010e09aa0a6c8250fc617fc46e8af1149104fe40d8825103e)) (q (ReplayFast.packedGroup 6 0x237c1db80e2805700a440e881f00a22904028881f10420ae4014881d046e0d94010813f00a2207c2e28ba71566268c3ef8a750422008440c8011030a299409a8b3d1726204c2e889b312f6289c4c784c9018624741c985270ca200a45aa8a61168e17741198b5d103a311c5e88821151205d44b08201146a038a014c82310320084014802b080602d40ba80f6805700840218021104620640088029102600ac40d87a70cf626f432f817714061da41ba8a3b095e29c40a6404382ea2092017cc4105e100ae40d867b0e961e9c059876902ea2092014c0210086206c4118051103200442ed8817005602d40148b931566268c3ef8a75042228ec14d892f026a00bc32f8393167a149c5a988410b7229f434a87a7188e00843b485d11516015447a8a270f7a056c08c872f134a05d40a3404382ea2092015c051103e17145d3881b103200442ed802917262acc4d187df14ea084440b8a3b053624bc09a802f123a197c1c98b3d0a4e2d4c42085b9109e2f444f5849b184a311c0108177102626cc4bd8559005618bc3238815144e12340ad812d03b628d40b4860b01d20d8a015c81b1032176c0148a3b0cbe0532014c81f103620640088051046e20841b282b90d2a208c01081750942258441280b105fa280c0878a8b035e177c46387531689004641080510042004440e82370846098c014804302e211fa014ca0300a220844b88029002220744098485102a20641b2842304c608dc14588230042205c13288a500560ca409b83a5163500ae40b836502e605c425081030dca0b244a981af01e601aa014ca031042014440f82b90022015c40e4011904200a440c801112e20084229882302ee00ac201806d016900ae028881f0056205440c802910420da415c8a4b0bb6029a015c5d1103100a64d187df14ea0e4c59e8ab30a4e0844086818514ca04d43288819102625ec4d9882100a225c4010801108a6206c32f8bd11046176c4678401102e28ec2468a2702b62d1c0ed896f0bba0c6c05580ad0052176c3ec8816805305340b48029076e03a409140119032100c028802b016a20841b4882300422d64086815102f223b41cb8495037e18844348011027608d4076816d0142042c1824151904202d44b8817700da0aec40f406d80da1bfc44c410d919e2052015c8190bb628ec61288191026054432c84a91036197c4d187df14ea0e4c59e8ab30a4e04345a988410422100c410805112e2127c497813514c227942ac897b1366208c0908bd1119e2d6440a8a27091a056c5a3802b0156076c056816913d60edc24d860b10e6304c60c8c291882054c3a587e10769054e5e88821103e03a404b830882a3043440c81510bb628ea0a8c81b0cbe05365e88b3d16a62acc4d187df14ea08442018813093e24bc09a8a6100a229f45448a910c3a28fc5a3802b015a27ac612897b098213d40b483b70c160e4c293884113ca02ac24d802102ea26cc5d388cf07722054513815b110104fe25081b305f5043641080511032208c2ed802102ee154c02f881f0062015a074cba7043d01562e8881480a300840ba882500a2208c40c89f70e0212c41d640519406205c05a881b00aa207432f861d15122acc53a88231366204c4bd8b3d102e268c3ef8a3b053629f45488a3f168e10ec3fe84f5063601440b48b5304222a5409a896f079220641c985270ca217744128bd1004205dc3b488cf027e23746128815144e062403c87e102b627ac5c9849b018a1c6430585c507c1015659e8ab30c3a2a2453a881713461f7c51d829b14fa2a4451f8b4704222a5409a896f1366204c4bd843b0ffa13d41e4881b063620641c985270ca217744128bd1104600840bb805509c61da4467813f11ba289c0c487e111be2e4c5ce80c500f227ac24d80e880ab015440c8821104600844128177102e05cc081810d0e021c0c1d6410d902e010425182651161015640c881b004205dc411805501cb204c3af8825142215643b487a70d2a0eb446e837d0f7223d42a285990f7a28ba02ac81708522cf4559861d151229d44d187df14760a6c53e8a91147e2d1c1088a95026a25bc4d9881312f610ec3fe84f50792206c18d88190726149c32885dd004220945e88821104605dc3b488cf0b9204fc46e8c25102a289c0bd81890fc2056c1d18b9318262e7406287b700f230644f58245185204341974041904a05443e54023818a038a010c0231032008400585db102d0086011802110321014411403b846e039402040239032176c40d803b00422094411876910321e9c2f189a30fbe29d41c98211188e2cf440b8a3b053629f4497883b004620745a9865f1412174434a88f50f7a21042f08815144e056c397840b134a29844f280550232230c07b8b930c66051e40f8ba717a21714427891d01c628d40158ab3147d03de4128375106d038e4f580e280ab206c011881d0cbe2d4c59e89a30fbe29d41c98211102e28ec14d892f1076210453e88190ba220540ad8a270e5e102c53089e5134a2f44544861d160a271c47b802b167a2d1c5a98a610076008441188190ba2289c53a8c471346204c4d9897b0cca05a402a8ba7015602b41db88cd01c7126c07b405580562e7440e82d1103630944128c47027e11b45c980c88047206c4118021104a206402a8609028e038c5208022828f207c3a587e10cf6) (ReplayFast.packedGroup 6 0x208c3b48c4714ea206401889a30bc2178c28a80571032178c023861d102625ec4d98c47104629d40188c25104a268c5e88041167e237c5ce80c900aa2e4a02bcb5515a62e7403c8bd113d6038c24d80c51726226447d84090c22201459f872b0f21015623083ec808320940728a110a4100ee2e88818803b00742ed8818803b100c00e8855010e010400e840310462064018803b016901063d08814800b268c512872f151229d4002403b904a27dc25887010b95007600e88cf1029008e5e88022803b00c402b881d10261d7c40c85590806109400882591046209408d88cf1452040c03586110e0615143988041094600740fd855100a9007638f801d099a16ac0428825024205bc01d40858b5a0d14052838680d7204c4bd80471366268c467848d00ae100c5138a3b002200c440c8823145201ac0428bd11346011c201815b1366204c4bd8ab3055e2d243ef8a7504220a6c4978a7d0876102c5a988cb0022031c04a80311032208c40e861d151205145ce8079072611e413b806d031227ac24d8b3f184a304c0468b9308c20eb2046ca7310e6200c062832718321c6461481b110c20cba042c05700622064411881d104a28441d6406b904a2ca44fb40579032176c02b405f81f60e1a02bc81700ae10043ec405790ea0042023c82310321014018403b814213ea00dc01b157900a653a881713461f7c51d829b14fa26cc21d8028800730d461b893701821e24001403982920d72019c23706ca293a018c8190bb600cc40b88191046209401880b50c12055441b86ff075900ce4108c13103e268c3ef881714760a6c4138819001629d4497801100620ae41b48a4b06a22d845598135172629f40b085d1144e1cbc4e18815007600e462385c5174e20b410385b9109e00cc4da8c25008e006c5e880b0808f207c40b8819002200c415c836914960d445b085d1102a23ac1c384a103e602344ed86ad055500ee40b8369002208dc216804704a62af408e82b48073205440b841714520e1a019c819006220944108817016a156440f801106d20d4415c8a4b16c2265c40a811d113a12940738387007a22b42fc841b082602ec10d40319042268c40b881312f6206400587df14760a6c53a8a7d136610ec5598029104e20b44978135040e00cc4118ba71826233c40a8a2702b60abc5a4896f0bba00c46238039151218742088a99015a025411984770076268c3ef881714760a6c4138819001629d44978ab3026a204c4bd8a7d136610ec01488cf144e20540ad82af169225bc4118033006200e4544861d08222a64609882d040e177408184a1188e00440418bd104a60d942168237174e02541198c2500d630dc1f483eb157a0424055403b828a23345e883b7015100e64128609065205541d6403193461f7c40b8a3b0536209c40c800b14ea24bc5598135102625ec53e89b3087600a44678a27102a056c1578b4912de20b410385dd174e208c019801100720e6408f80b7151218742088a9905a208cc60980ad08ee040c2508a29184a2f444f58a7310e600ec08f88170732128408d8259084a08dc1b2805714b600c4022817712c60a3400c828f157900ee0a283b7173a30645d78c29064e0cbc4008c35186e0adc09e8b9107ce0c3c04282b902be0c044cd86e6806b00d44f44039904a18241948155075900ce410881f0b8a2e9c5c989a3102e204c4bd881900161f7c51d829b14ea29f44d9843b18262acc0148827105a24bc09a82070b72213c059881502b6289c1578b4913a2014423b80330022205c40c800b103e0d445b085c5174e2e4c4d1881312f61f7c51d829b14ea29f44d9843b18262acc0148827105a24bc09a82070b72213c059881502b6289c1578b4913a2014423b8c25104a28a40f1803b00222054206811b1452207c1a88b610572208c3b488130ab2182432c889b0f2a1e643ce869109b20e1c219884b07221b5c0668b0b043a2bac4fd87f70fe628dc48382eb103a124c09386af129e0e24375837b007222bc28f403b9512017c208814515322e744668801100629cc4398bd1064d00ce6238033102e2064005881f05722e4c4d1881312f61f7c51d829b14ea29f44d9843b156600a4413882d125e04d410385b9016620540ad8a27055e2d244e88823023a00ec41288130ab219ac3258659103e0ae461284a9012e2f4413c403b903a0d9401d4033951218742088a99173600cc0548bd1146902ce2e8881881632e4c40f8823174e00444d18b5300a60ce4028893701c6035c25e8a3481572e9c0568b9b00d6038c5d78937164501b640e8b53063d00864a8875b072900460108175103201b400884051045029e0fd81f3140e0402050c81d0d2a1b843dd88d280db004440c800b0bb6205a027c817009e037a035cba704e101560f98a07117101465d385c5123900be3058873005e010e0f5880902b900ae51d8817102625ec26040299582056c24e4011904201444118021005200ac0218021002205d44124043903a05dc0188a5080232cf40148b551566268c3ef8a750422208c40c80110056138c0c28a65026a29841c985270ca200840bb88130ab225ec4d98051103a08dc410836517a21da43f085d10062288c5138acb05f6263c04784c90d562d1c20a80ab008604dc0b5845701fe205a021cc47156629d40bb8a89022205d430e80ad0352)))) (q (q (ReplayFast.packedGroup 6 0x1b6423885080d72c3453240658fe22622029c7f11739013658f8b9c80872b4c0a24041895a208201ec5d1103100be26083fc805b0ad440b40218952204a00bc5e11031001640c800d182600145d389a3000226cc409897b007228ec39b85eb001a1f7c4138a651352085401e861d15122a4440b8a750982271c0368b9100a608cc40f8b53119600740ba8103092e238c4118c4702b620646098021144e005c559854c8043304c0ad861d134600044d9881312f600e439b85eb152213044e38b53184a00443328b49018e02b423b815b0c3a0084559814480432e9c5c88b9b175e207c4668801005e29cc125887317762ef402187451071001640a861d134600044d9881312f600e451d87370bd62a24548881714ea13044e387df104e29944d48b9100a6207c5a988cb042a00f40368823002e2acc00240178002204c25f8ba70466311c5a98c2500222d2406380ad173611dc5d78bd113d600bc53989e310e6142c2078042801b000440989df001a207400b8819104600040044017802e2062004c8130ab20fbc28180090cb218242a4875f0ed219ac2f0855109ba1cc402588f4802f208402080011366204c4bd89a314761cdc3ef8039104e17ac5328817001a208c40e85d1102a056c205848d042a00f40368b531196289c00e802d0cb212a42ac8495188e30940088ab30cd60abc2f0864b018e008404b8b9318262f4400b4041801a208c40e801d000200b424a881f0baa005640f87e10ed218244e087f30fee204c19485590cd605bc2f083ad0c96012c0b2867511ea08e436a80150a35008640985590cd6192c30487690fc20ca44e084b900961fdc3f9816511ea20fc11c89510e8e1d6c4ca88b512b21b0c18880208047204c2ac860908a21da440f85d50fc20ca44e087f70fe619ac2f083ad0c96012c0b2867511ea08e436a883f002b25443ad873d12b22652006c0011026277c000881312f600345598028801b0004006801513461f7c4d9881312f600e44138a3b0e6e17ac5328023155601b2011c065001a208c5e889a30fbe00044d9881312f600e44138a3b0e6e17ac5328817188e2d4c40e8011008220645598815144e037409a815b11960abc06382d10312008c5c984610099008e0008813103a12a44b98c25173601e44f5849b10de010c61f8a731825005653a89a30fbe26cc409897b0072209c51d87370bd6299440b881d042a008c01e8ab501ba12a400a4065903a003440f882308c2028a026c81900770ffc01d403d88f209da011c135105a09da00ac40b1686056c4eb80d2801b20845d38a7517a2268c3ef80011366204c4bd8039104e28ec39b85eb14ca205c6238b53103a0044020881915662054513848d026a20b40ad82af1196081c0368b49018e0b44056823313d6126c5d38c25104600bc51a80011026196440e84a90ab200741658495182629cc4398091186a30dc49b8755007a1e245668081173602945c840018022208400e8015000214dc12d8257058201f41cf849508f60034233401785a2013200ac403002a00742298001002204ac0e481cd1042021c40c8041004500560008011002e005202bc5d11031005e00b85db1031005e00b88150ba22062023c5d11031005e41088170002004400b801c8083174440c403b875a206200bc8eb002e113404f8128802f0a8c006c01716350006000801106e605ac40b40019032174440c8821102a007401580010bb6004401d892d06d2177c4ed800c807b08cc3db8c25175e0a6411d8c37126e27ac1f589b913c600ba006c1f9102a23ac2398227092a1f241c08b1b00e600342738319007a13841e183bf135d00f60cc8197025d00ae5798816800300ec411801d092a2054015881f002217543b487e10c1220844e082cb06d205ac40b822711d600041c6855d085500062f083ad009600041588381011223c201dc8230056207c230881907fe0eb2018c5d50ed21f8443f402b816a100a011c1cf020620544758473044e0884094838112fe08242db889d006e00f401184b703be019406a8629083e176c4914023902a05d424b8467031e062c08e8130803b208440c8023003a174440a40238bb6206200ec819104600c4412801d103e1bdc011860d103a226423086110759008e00e8b911032011c4118031104a207c37b89f713461f7c53a8211152a205c51d829b14fa26a41c9847915122a4430e802b138e081c2dc815b0df623ec5e88023103a2d540658851156613d44b28b9b067a27ac24d803b0ba2289a01dc011052e204c4bd89b3008e20644118031104a207c37b89f70c3a2a243f086fb172229d461289a315a6200c4f1860b07720de459f867b0e4a1b52011c0551025007640c85db102e208c40c801d006217842f188c30169007600e803b102625ec02389b31346208c4128819103a174424687df14ea084440b8a3b053624bc1c98a7d087620540ad840b08f209dc036803100822a245138b5b16922d4c4658011018e02540c4861d188e2acc0a28b9d00f201545c98022808320943b484b10caa0eb201dc817007620544128047104600743b480311032204c045897b1366268c246815b144e29d451d8ab303b62d243ef8211053624bc53e843b081625bc00882970c3a2a242088b1f012a0e4c23c82070bba0624023861d102e056c0088297102625ec4d98a3b104a) (q (ReplayFast.packedGroup 6 0x27ac539809103aa10e4042886f0f6e1714036402d80be00742278817008e089c003817508f62ab441084b7096600441a888190206125c0e181df005a00740038175102e089c41080110206133c4bf402d805a177c02e88d7021e026c13e889d041a2cc42fc402d800e205c00e882102ea29bc008835105820be41a34013803a001c0ba847b008e2ab4410805f096e12cc0088351102e125c0818b170002204c40c8559085a03d412980410026007440b805f0206125c22783aa8027004c19b80350ebe177c01680fd045a0f2c14683e307ba041c05e85ad130500d655f807101e1004e23d8175092e00d426181ab002501c6113849702062c5c0ba8abf03960f94261829301be0114274406b8ba22062020c175102e040c24b81c3044e2c5c410842d04a603440278045007e017402085b706c209fc030c3d90795011e023881480bf007423d89a30fbe0004409897b136600e44138007130a2acc09a8029151228ec53a802f0c3a13d40458a1f040e05d440c855917a2208440b8c2500221d44609805f03f6174440a8a2702b62ab404f806110ea0042030c81d028a1d7c4808755147a036402680790b8a27ac0368a730f6e0244437808508de022461d8933018a01545c9405f803a001c24b882102ea0f341cf8c1300220d4416089a30fbe0004409897b136600e44138985156604d40148a89147629d4017861d09ea022c50f8207103215645e8881702063094537850d0cfe22342e88815144e056c04f80d900c220740a2875f00060134035805f05f20a5445f406b80f227ac539809101022ebc3db886f010a11bc0448c3b00e224ca001c817020630d400183b101c1018640b8103092e013c02e890e80bf0bd417c833e80b7047409840498c8a205c0be817f0ba2029c0278814806b094c3508117006900f624d802a80630a4c30f402d902e227421685c302f6012402f4007800e208200ac039028500360448085087100260468097010a11bc0448c130491001e0088007003a008c40a833302d6205a003c02d003a005416080070002204c008881913be00340b586590ab218242e882f31046094c40b881503da11ec216811d004e15240048103029600c422b89fd0132129c255837704fe1a345514031885a040c35f4027902e094c013402d90460054003801d00222064006816b0ba200c41298817102a009e0138365089e00b41a54015802a208a00dc085011211ba00ac01d0022206400d803d002a0e5c12a4015903e00f400388190c12000440985590fc200742ea801102d617443b480310c5e205c40a87d5023a208421684a3004e0b2c1b28253088a115c00a898d15ed00f600e80111042003401188150666100a011c5d1103100360b5800c8037001c40c8001103e00740088449089e2bd4011882102d600c440e8027102d001e00389711041001e0038011014221d400d403b8b8a045200dc01b0bb62062013c2cb0151006e00d82d71029006e4118001147610ec4d1881312f626cc01c87df104e205c0ad806b103e009c37d80a1085a2e440088297042a2acc47e8135005200f423c8207144e006c0458633022a207c37d8011014220841298bd11722001c14b801d184a08dc16583650692304c3db805b16aa0a2c57d826f15f214b419e88030075016e23080a2804f0044050882104a6205c2168007003a125411b82cb06ca14fc054806102520114013803d051a20544b187e480b31edc4f58020800f001c410403b93d6278c01540078076028400e8007057a000440988fd103200f440a847b0022094c1b28351096612dc5b08a6300b6113402c85db102d016e00e81750545016611b849508f610b455e80e701f2020c1f2809d033e068c03b82930c3e04a201dc8210142001c40c805b00f6007425b84b30002204c40c803d102a23f423d8823002220ac02c85db007600b203dc5db102d016e00e800702ea0a8a02cc42d06ca094c11b828b04ca077402d8128805b10b41b28253046e0af424a825112a62b2c030830b0252045c55e80450059001e003801d0976208200dc8171476006a015c60b10e6021c21c81d505e2025a00dc15b055d001e40c80070bb6205a003c0011026206401e88fd0036205432c80a1000e208400e844d087e112c2168823046e125440f80010022094c1b2827504ca12cc25b828b009204a40ee805b03420d5c03d805905f60c1c28e87330e4e1a22003c819007a205400d8821014208dc00e8495085a0f143c280011026156432c801104a60d9413a8897096612dc1458af70092050409981dd120a16b40ba8113000e0a4a010ca73047a0254048815c80372acc4d187df0002204c4bd89b30072209c00e88fd14ea24bc09a882d1032156401e8a27090213241038815104619640508237092a2e4440f8011052e30942ed8821125a00840158a3b04a60d945e8842d02b60abc045863300762e9c56582fb00fa1d54047859b0b4e304c3db886f010e10e40ea809114e627ac48e8abb00362c02054c42d06ca08dc24a83cf0f0a029201dc81908c200ea052c42d04a6254c5658b568143208400e80a1072e12ec24540a19032176c006409f858e076c5a48410812f310417b4095987e0792048cc3f05ed023660d8c2881172d244b74089988e2bfa043cc4703d50216623880c8103211c119407d8b7208ca039c847109d) (ReplayFast.packedGroup 6 0x2c5c0ba8013174e2f4461282d310ea0f345a98c13119620642e88815144e11cc559815b0cca027c0a280730f6e005c0fa8025175e278c499802910de30ec00d809114e627ac028802b81b2274c0324029986a30dc15b8068804b01344e98052802f2084239839d073e05d416588170206125c0e18295015e073c4bf81170692145c1b3835f004a28040a74013903a099407a800f0065000e00e81751032000c32280011026156401481fb0c8217f401580370002204c40c8559005207ec015875f120214bc4b980030c8a19042fe8817000e07d40f789a312f626cc01c87df1566287c4138985026a2a2451d843b002a005c0ad8a53040e004c5e88821003a125c612801105820d4460980350966015c51383ad0cee11840458b93007600ac40c80030c8a00044098559005207ec32085fd075a11845c989a30fbe25ec4d98039104e001c4c28ab3026a205c5448a3b0876005400b815b14a6015c51386770116178c358801318261d7c480852f12e6287c1038bd1184a004414b802d15de2cfc3d3867301dd00ee5a98afb005a28f4152846b065a076403182e4806f207c23083ac806b004c00e8821092e0b4a015c00713460004409897b136600e43ef8ab3143e209c4c28135102e2a2451d843b002a005c0ad8a53040e004c40c800317a23094008881d16aa0a5c46585d1144e19dc57d80d9006a004440e8297000e268c00089b3102625ec40b8a89147610ec00a8ab3002e056c52987df0072209c4c2813516aa232c40c801d0ab200a40fd80030c8a208401585d1144e19dc57d80d90c8217f42f186b100ce12cc0fa81ef143e081c0098bd10206125c6128c13006e0d443ae813d06c20a44192807f05cd00de0168b930df61fbc03687b710de021c21c81d5012229cc4f58079009a14b44b08083019e26ec2b24035903e2e4446c86fb15f214b4036833d100627ac4f1803c805b036457c803b00f20162015c007134600044d9881312f6205c5448a3b087600545598a530fbe00e44138985026a2d544658011103a0a5c01481fb143e081c0098819000619142ac8bd110423094015801110ea2072015c81f1722236437d85350c66045459f893915f20cf44f5849b005a21cc043846f03aa024461a8c37126e00ac3c4806f048100b65398c128057004440e825310c20d941024029800e268c000881312f626cc01c87df1566287c4138985026a205c5448a3b0876005400b815b14a6081c0098bd1003a015c5138677011600b40038817003a000c0148a6f011e206401580bf08c20eb2015c817002e001c00e8003104200ac02b8011112e0d4408184970386148c33f81950322064c049803702ae016a016c81f172200b2015c001102600740038817134625ec4d980390fbe2acc50f8827130a04d45448a3b0876005400b815b14a6081c0098bd10056289c33b808b006a00740098821092e0b4a01ac81f172200b660980408057174440c4029803a001c24b8817020614340e18017103a10b40688045007e0bb42678128802f20542e888188027206400186450002204c2ac8821102e040c00e8497002214442ff8a770cae005c3208867075a205406d8515023a004c22c8457088e012440e875f08c2012c343881f0cda1b4c1a8807501d5004e40c80030002204c2ac80170cae205428883ad000e29dc410801d0022125c40b81030a1a070c58b8195032619fc01684610096207c161889306a226b2001c00713460004409897b136600e43ef8ab3143e209c4c28135103215645e88817020628ec00e8497151230940088a75005205d430e802f040e13d40458003103e2e4437d801302b600d4609804103f600ac3af84430a5e240408a89730f6e21bc043843903aa024453989eb067a238c51e8af9013e1744513402b803a001c01a8c13102e004c0ad8003103e1bec5c889a30fbe0004409897b136600e44138985156604d40148a89147629d4017861d09ea022c50f820702ea20645e88103092e3094008881d16aa0a5c4b48afb022a2be43db833d13d629cc015887313c6021c4018439008614b40ea88e3144e1fec3aa80908083205c11386fb02ea040c24b8c250386143433f81d1111a15543198755022a1edc43780870082205c19e8af9052a2bec0278b52808327ac539809103aa10e201ac8190026000c40f80011026205c02081f500aa001c40b80111042007423981750206125c40e82530fb2238c1b284450069010640b801d0026000c40f80011026001c24b8103162e05d440c88210022070c286867f00aa00b6239881702062074216825301a22afc01f827f06c20dac03085b6802720642e888148007268c3ef8001102625ec4d98039104e001c4c28ab3026a00a45448a3b14ea00bc30e84f50116287c1038817003a125c0818b1702ea20642ac8bd110423094008847b00be12cc25b804702b62ab40358a27013e004c40e81450ebe000c5e88a75000226cc4d180070c3a2acc51d8a89102625ec40b804702b600740358a27013e1f7c01c8827130a04d4014802f09ea022c009881d002205d423d8aad103215643af802d03f6240451e80d9028a013403c89eb0eaa287c1038c2500aa2e4c01d80c50936182c1238091010a10e40448c3b1266304a001c2a91826000c0fd89010eaa28f40204003902e040c0e18003024a010606c804d00f2))) (q (q (ReplayFast.packedGroup 4 0x40c24b825312a60dc41b28237010604e405283df155d005e4d187df0002204c4bd89b30072209c0038985042a205c5448a3b0876005430e8a5f08f229d401789c7040e007424b8103162e05d4410800300262e9c5e88c250b8a005c25984b7103217445598815144e13d40ad808b013e01cc015805113d6126c0108c13184a2f4400185c5174e007400388171042004c0008a891476204c4bd8a75005e187455984f51366268c00888190ba2289c40a815b013e009c0a28025175e278c21d80150fbe00e4413898514be271c045802b00a227ac305821508f2081c039849b1266003400e8c2517a2000c4d180011366204c4bd8817000e2a2451d843b002a1f7c01c8827130a187452f8a75005e271c00b8011104205d405c88190026174440a802716a6289c0ad8ab3028a2e9c27a809f004a2ebc04585c5042a11e410380730f6e006c2ea89e3126612dc25984970032040c58b8c3b049230d461b82b70eba1d541f383c1020a0a841af853104722a0c440808f167e22543c840218546304c0148020803717144f18933174e2e4c07480cb10020924028889114e6003643980970019005e00185c5104200441a889a30fbe0004409897b136600e44138007130a085440b8a89147610ec00a861d14be11e453a802f138e081c00e84970206) (ReplayFast.packedGroup 3 0x254c0078365046e020c0198139006100260008007151228ec409897b14ea00bc4d189b3102e10ec00a861d138e007424b8103162e20840018011001220642e88815144e056c23986650032006a004c007003a20840018c13002e125c5c889a30fbe0004409897b136600e44138985042a205c5448a3b0876005430e8a5f08f229d401789c7040e040c58b8013174e2f44008801f02b6206423985d1144e1994045844300fa1edc00c80091566051200fc8150ba22062006cc251266003461d801f0491006e5a98afa80132e4440f8c25004a20045d789b1045624cc4f58a7310e600340048c3b0d2e201a00cc8210596)) (q (ReplayFast.packedGroup 2 0x2e9c5e889a3000226cc409897b151228ec21d80150206125c3ef8039104e261410a801114ea187458b802f14be271c23c8207002e2e4400484b3096e206455984f50116110c03e8005184a113c2e883ab102a289c5a9815b15f6010c0128801175e26c411589eb0936182c0068c12800b001421680f504a6) (ReplayFast.packedGroup 1 0x2008c40a40019042007400080110666100a000c0010bb62062000c823102e000c000800b1031000600e8007102e208400180130596))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000840040000000000080020000000000000900080000004a0000010000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000840040000000000080020000000000000900080000004a0000010000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000840040000000000080020000000000000900080000004a0000010000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 53, 55, 58, 87, 100, 103, 157, 171, 218, 230, 235, 250] 0x4000840040000000000080020000000000000900080000004a0000010000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j5.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
