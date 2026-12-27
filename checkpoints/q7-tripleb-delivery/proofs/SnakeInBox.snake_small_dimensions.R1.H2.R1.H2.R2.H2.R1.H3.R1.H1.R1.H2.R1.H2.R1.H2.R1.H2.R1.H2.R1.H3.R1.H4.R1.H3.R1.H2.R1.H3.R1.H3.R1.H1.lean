import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfa1b435865) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xeadce252)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee3cc738e3)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x138840)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xea1941a825)) (.fork (leaf 0x1021e43a869) (leaf 0x1518f2))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x105603262)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x122894)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x140850)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x7506a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x12e8ac)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xc157b2f4)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12c651278)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xda1ac32863)) (.fork (leaf 0x11518d) (leaf 0x2b5))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x110e1a268)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xdd5b3364)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x144681286)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 16 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 24 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(prev h 4 7 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 35 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 27 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 12 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3ec798db)) (.fork (leaf 0xfe1bc3584f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xf25dd256)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xb8569236)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x124e42274)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2342681d01e03806c0900a) (leaf 0xba15426845)) (.fork (leaf 0x15224444809) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xda14426845) (leaf 0x133836)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x124898)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xd619431823) (leaf 0x13e675282)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x7a0b40e80d)) (.fork (leaf 0xfa1d432835) (leaf 0x14e86c))) (.fork (.fork (leaf 0xca15426845) (leaf 0xffdf825e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xc8589310)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x133e6027c)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f636c5d89b)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x115623444)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xe3dc037e)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x14968b514)) (leaf 0x1ee3d4798b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 18 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 2 3 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 33 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 29, 77] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 40 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 22 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 6 7 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 28 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 14 6 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 43 6 (by decide))⟩,(up h 121 [122, 123, 89] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xfa1b43282d) (leaf 0x1488e0))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xee5d53a8)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xb4561234)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1398c2)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x720dc1a833)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x10960b264)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x123896)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13b66f4dc)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x11620c05803)) (.fork (leaf 0xfa1d439855) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xfcdf23e2)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc4d82302)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13065927a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x17e2bc4f88f)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11361f26a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xe0dba24c)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x146685508)) (leaf 0x1fe3bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 25 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 39 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 21 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 5 7 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 28 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 13 7 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12d82a)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xbd5732e4)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x128649276)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1a233c2884f)) (.fork (leaf 0x19623c45883) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10de14426)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xdb5af24a)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x14167b4f4)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xee15c1b817)) (.fork (leaf 0xfe1dc39857) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x102dfe260)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x121812)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x136e6627e)) (leaf 0x1f637c6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x17e2ec5b8b3)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x118e2a26c)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xe75c738c)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x14ce92522)) (leaf 0x1f63cc698b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 3 6 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 34 3 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 26 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 12 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 41 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 23 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 38 4 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 29 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(prev h 15 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 44 6 (by decide))⟩,(up h 121 [125, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xfa1b43584d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xecdd2254)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xb255d2b8)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x11ee36270)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x102a03) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x106e06262)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xd1d9c336)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13a66d4d8)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2402803004003004)) (.fork (leaf 0xf21d439865) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xfbdf025c)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc357f23c)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x13d84a)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023e440879)) (.fork (leaf 0x19e2bc4888f) (leaf 0x2bd))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x111e1c268)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xdfdb824c)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x145683504)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 17 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 0 5 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 24 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 39 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 21 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 5 4 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 27 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 13 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 42 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x108a0f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf45e1258)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xba56d236)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x126645274)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xa213c2684b)) (.fork (leaf 0x1922a444809) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10ce12422)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd95ab248)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x142854)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ea1d432835) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1308b0)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xca58d240)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x134e6227c)) (leaf 0x1ba36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x17a2ec568ab)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xae15429843) (leaf 0x11762726c)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe5dc4250)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x14be9028a)) (leaf 0x1f63dc798d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 19 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 2 7 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 33 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 26 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 11 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 41 0 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 7 4 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 37 7 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 29 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 15 3 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 44 4 (by decide))⟩,(up h 121 [123, 125, 105] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xe21bc3582f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xf05d9256)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xb6565234)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x122e3e272)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xee1cc1b833)) (.fork (leaf 0x14624c41803) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10a60d264)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xd5da4246)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1418d2)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x12222408809)) (.fork (leaf 0x1ea1d439865) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xca15422843) (leaf 0xfedf625e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xc6d8623e)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x13e8cc)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be35c4f897)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xc214426811) (leaf 0x114621440)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe2dbe24e)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x148689510)) (leaf 0x1fe3bc678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(inc h 18 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 25 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(inc h 10 6 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 22 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 6 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 28 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 14 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 43 4 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x5b036)) (.fork (leaf 0x1e61cc31833) (leaf 0x160eba296))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xf85e925a)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xbf57723a)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12a64d276)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xbe16c2b853)) (.fork (leaf 0x15a2744688b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1348b8)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xdc5b1360)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xea19431845) (leaf 0x14267d4f8)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1422741081d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x103e00260)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xce595242)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x137e6827e)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be36c678cb)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x11ae2e26e)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1298a2)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1468dc)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(inc h 20 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 4 3 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 34 7 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 41 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 23 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 8 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 38 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 30 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23d4798d5)) (.fork (leaf 0xda1ac3282d) (leaf 0x1478de))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12a824)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xb155b2b4)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11de34270)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x620bc1682b)) (.fork (leaf 0x1021e42c839) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xb613425843) (leaf 0x105e04406)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xd159b244)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x139e6c280)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x2102202402803004)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14c868))) (.fork (.fork (leaf 0xa611421803) (leaf 0xfb5ef25c)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x11e88c)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12d653278)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xde1ac33863)) (.fork (leaf 0x15e27c4888f) (leaf 0x2b9))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x11161b268)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdedb624c)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x144e82502)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 0 3 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 24 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 39 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 21 4 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 35 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 27 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 13 3 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 42 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fe3ec798db)) (.fork (leaf 0xde1ac2782f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x12c8a8)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb956b236)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x125643484)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xea1942a845)) (.fork (leaf 0x15226444809) (leaf 0x1558fa))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x10c611266)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xd85a9248)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13f677282)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xda1341680d)) (.fork (leaf 0xea1942a835) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1005f93f0)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x120890)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13466127c)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee39c5b8a7)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x102151) (leaf 0x1368bc)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x128820)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x149e8c516)) (leaf 0x1f63d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 2 5 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 33 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 26 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 11 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 40 7 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 22 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 37 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(bitC h 39 0 0 (by decide)),(pinD h 29 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xe21bc35867) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x12b826)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xb5563234)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x121e3c272)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xea1cc1a833)) (.fork (leaf 0x14622c41803) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x109e0c264)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xd4da2246)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13be704de)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x14620c11803)) (.fork (leaf 0xea1cc32855) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12f8ae)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11f88e)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x13165b27a)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ba3544e895)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xe214426849) (leaf 0x113e2043e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x12781e)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1448d8)) (leaf 0x1de39c6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 25 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 10 4 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 28 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x5602c)) (.fork (leaf 0x1e61d439863) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xf75e725a)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x11d80a)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12964b276)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xba16c2a853)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15787e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x10e615428)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xdbdb035e)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xd219431825) (leaf 0x141e7c4f6)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xba16c0e81b)) (.fork (leaf 0xee1cc33837) (leaf 0x150870))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1035ff260)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xcd593242)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13766727e)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1de39c678c7)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xe615429843) (leaf 0x1378be)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0xe7dc838e)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x14d693524)) (leaf 0x1e638c69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 20 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 34 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 26 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(prev h 12 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 41 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 23 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 8 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 38 5 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(prev h 15 7 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 44 7 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xda1ac2682d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xeddd4254)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xb355f2bc)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11fe38270)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1622b41882d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1528f4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1328b4)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xd2d9e33a)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x13ae6e4da)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xf21d439835) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xfc5f13e0)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xc3d802fe)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x12f65727a)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023fc4087f)) (.fork (leaf 0x19e27c4788b) (leaf 0x63e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x13583a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe05b924c)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x145e84506)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 17 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 0 7 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 31 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 9 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 39 5 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 21 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 5 5 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 13 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x5)) (.fork (leaf 0x1021c437851) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf55e3258)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xbc5712e0)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13b846)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0xda1ac2684b)) (.fork (leaf 0x13623445883) (leaf 0x15687c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10d613424)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12581a)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x140e7a284)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x13a2540e815)) (.fork (leaf 0xf21dc39837) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1025fd260)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xcb58f240)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13f84e)) (leaf 0x1ba36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1722dc5a8b3)) (leaf 0x16625449883)) (.fork (.fork (leaf 0xae15429813) (leaf 0x117e2826c)) (leaf 0x1a233c658c7))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xe65c5388)) (leaf 0x17e2bc558a7)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x14c691520)) (leaf 0x1f63cc718d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 19 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 3 4 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 26 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 41 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 23 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 7 6 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 29 5 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 15 4 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 44 5 (by decide))⟩,(up h 121 [125, 113, 105] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xde1ac3384f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xf15db256)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x11b806)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x13a844)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1722dc1c837)) (.fork (leaf 0x18628c41803) (leaf 0x1548f8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x10ae0e264)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xd65a5348)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13de74282)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x15222414809)) (.fork (leaf 0xf21d432835) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xff5f725e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xc758730c)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x13365f27c)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x17a2ec4e89b)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xe214426811) (leaf 0x114e22442)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xe35bf24e)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x148e8a512)) (leaf 0x2023c4748d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 18 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 25 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(prev h 10 7 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 40 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 22 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 6 5 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 28 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 14 5 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 43 5 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x6604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xf95eb25a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xc05792f0)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x13c8c8)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x20238440861)) (.fork (leaf 0x15a2744680d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x110619268)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xdcdb2362)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x142e7e4fa)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xda19416825)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x131832)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xcf597242)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13866927e)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x11be3026e)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xe9dcc252)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x14fe9828c)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 20 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(prev h 4 5 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 27 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(prev h 12 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 41 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 38 7 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 30 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 16 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 45 5 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xda1ac3284d) (leaf 0x14785e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xeb5cf252)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xb0d5a2b2)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1388c0)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1021e43a839) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x105e04262)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xd0d9a244)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1408d0)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x79072)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x9611421803) (leaf 0xfadee25c)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x11e80c)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12ce52278)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xea1cc32863)) (.fork (leaf 0x13e2444788b) (leaf 0x2b7))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x110e1a432)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12681c)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x144e82286)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 16 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 0 2 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 24 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 9 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(filled h 56 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 21 3 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 35 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 27 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0xfe1bc3582f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12c828)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xb8d6a236)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x125643274)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0xda19426845)) (.fork (leaf 0x19224444809) (leaf 0x15587a))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1338b6)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xd7da8248)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13ee76282)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xba1340e80d)) (.fork (leaf 0xfa1d42a835) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xffdf83ee)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x120810)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x133e604be)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1de39c578a7)) (leaf 0x16228448889)) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x13683c)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xe45c124e)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x149e8c288)) (leaf 0x1f63d4798e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(inc h 2 4 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 33 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 11 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 40 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 22 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 14 7 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f23dc798e7)) (.fork (leaf 0xda1942682d) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xeedd63aa)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xb4d62234)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12163b272)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x7a0ec1a833)) (.fork (leaf 0x12622c41803) (leaf 0x153876))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10960b414)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xd45a1246)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x13be70280)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x12620c09803)) (.fork (leaf 0xfa1d439835) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x12f82e)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11f80e)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x130e5a27a)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be33c4f88f)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0xc214426849) (leaf 0x113e2026a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xe0dba372)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x144858)) (leaf 0x1de39c678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 17 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 1 3 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 25 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 10 3 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 39 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 28 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 13 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x87)) (.fork (leaf 0x1e61dc3a873) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12d8aa)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xbdd742e6)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x128e4a276)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xb215c2a853)) (.fork (leaf 0x1962ac45883) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10e615266)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xdbdb024a)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xd219431845) (leaf 0x141e7c284)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x7a0ec0e81b)) (.fork (leaf 0xee1cc33857) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x102dfe3fa)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x121892)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x136e664ca)) (leaf 0x1be36c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63cc5d8b3)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0xb615429813) (leaf 0x13783e)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xe7dc8250)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x14d69328a)) (leaf 0x1f63cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 34 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 26 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 12 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 41 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 23 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 38 4 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 15 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 44 7 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfa1b43582d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xed5d3254)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xb2d5e2ba)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11f637270)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xde1ac1782b)) (.fork (leaf 0x1021f42e83d) (leaf 0x152874))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x107607262)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd259d338)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x13ae6e280)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x640a813024043084)) (.fork (leaf 0xf21d439855) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xfbdf03de)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xc357f2fc)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x13d8ca)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023f44087d)) (.fork (leaf 0x15e27c4788b) (leaf 0x2bf))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x111e1c436)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xdfdb836e)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x145e84286)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 17 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 0 6 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 31 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 24 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 39 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 21 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 5 4 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 27 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 13 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1021c437869) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf4de2258)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xbbd702de)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x126e46274)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xba16c2684b)) (.fork (leaf 0x11e23445883) (leaf 0x185703604))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10d613266)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xd9dac248)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1428d4)) (leaf 0x202384688a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xba1540e815)) (.fork (leaf 0xf21dc39857) (leaf 0x14f86e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x101dfc260)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xcad8e240)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x134e624c2)) (leaf 0x1f63746d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x17e2ec578ab)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11762744c)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe65c5250)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x14c69128a)) (leaf 0x1ee3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 19 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 3 3 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 33 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 26 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 11 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 23 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 7 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 37 7 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 29 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 15 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 44 5 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfe1bc35867) (leaf 0x149862))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xf0dda256)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xb6d66234)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x12363f272)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1722d41c835)) (.fork (leaf 0x18624c41803) (leaf 0x154878))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x10a60d418)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xd5da4346)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xce19431823) (leaf 0x13d673282)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1322240c809)) (.fork (leaf 0xea1cc2a835) (leaf 0x168eca592))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfedf63ea)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xc758723e)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x132e5e27c)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x14227c4e89b)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x114e2226a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe2dbe37a)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x148e8a288)) (leaf 0x1de33c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 1 7 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 25 6 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(prev h 10 6 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 40 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 22 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 6 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 28 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 14 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 43 5 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x5d03a)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x10613f) (leaf 0xf8dea25a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xbfd782ee)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x13c848)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xee1cc2b853)) (.fork (leaf 0x15a2744888d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x10fe18268)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xdcdb224a)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xea19431825) (leaf 0x142e7e284)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x7a0d416825)) (.fork (leaf 0xee19c2b837) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x103e003fe)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xced96242)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x137e684ce)) (leaf 0x1f636c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba36c6a8d3)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x11b62f26e)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xe95cb252)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x14f69728c)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 20 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(prev h 4 4 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 27 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 12 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 41 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 23 7 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 38 6 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 30 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 16 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 45 4 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1da1b435865) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12a8a4)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xb1d5c2b6)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11e635270)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xda1ac1682b)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd613425843) (leaf 0x106605262)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd1d9c244)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13a66d280)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x610a212422843084)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc611421803) (leaf 0xfb5ef3dc)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xc2d7e23c)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12de54278)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023c440871)) (.fork (leaf 0x19e27c4888f) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11161b434)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xdf5b736c)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x145683286)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 24 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 39 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 21 4 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 5 3 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 35 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 27 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 13 4 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de1bc3382f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xf3de0258)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xb9d6c236)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x125e44274)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xbe15c27847)) (.fork (leaf 0x19226444809) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10ce12266)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd8daa248)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13f6774ec)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xde13c1780f)) (.fork (leaf 0x1ea1d432855) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x130830)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xc9d8c240)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1346614c0)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1622bc568ab)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x116e2626c)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1288a0)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x1458da)) (leaf 0x1ea3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 19 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 2 6 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 33 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 26 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 11 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 40 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 7 3 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 37 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 29 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xe21bc3584f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x12b8a6)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xb5d64234)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12263d272)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x18622c41803) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x109e0c416)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0xd55a3246)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x141852)) (leaf 0x1c237c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x18620c21803)) (.fork (leaf 0xea1cc32835) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xca13422843) (leaf 0xfe5f525e)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc658523e)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x13e84c)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x17e2dc4f897)) (leaf 0x14224447889)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11462126a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe25bd24e)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x148689288)) (leaf 0x1de39c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 1 5 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 25 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(inc h 10 5 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 22 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 6 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 28 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 14 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 43 4 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x5702e)) (.fork (leaf 0x1e61dc39863) (leaf 0x14b866))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf7de825a)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x11d88a)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x129e4c276)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xea1cc2a853)) (.fork (leaf 0x15a2444688b) (leaf 0x1578fe))) (.fork (.fork (leaf 0xde14427847) (leaf 0x134838)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xdc5b124a)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xda19431845) (leaf 0x14267d284)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x13a26c0e81b)) (.fork (leaf 0xee1cc2b837) (leaf 0x1508f0))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1035ff3fc)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xcdd94242)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1376674cc)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee39c6b8c7)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xe615429813) (leaf 0x11a62d26e)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x129822)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x14685c)) (leaf 0x1e634c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 20 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 34 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 12 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 41 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 23 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 8 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 38 5 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 30 3 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfa1b43284d) (leaf 0x148860))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xee5d5254)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x11a804)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x139842)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1021fc3783f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x108e0a264)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x123816)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x13b66f280)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xfa1d439865) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xfcdf225c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xc4581300)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12fe5827a)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x17a2b44e88d)) (leaf 0x19e2bc4788b)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1358ba)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xe05b9370)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x146685286)) (leaf 0x1e23bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 17 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 25 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 39 6 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 21 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 5 6 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 71 [69, 87, 103] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 13 6 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x85)) (.fork (leaf 0x1021c437831) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf5de4258)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xbcd722e2)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x13b8c6)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0xde1ac2784b)) (.fork (leaf 0x15623c45883) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10de14266)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x12589a)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x14167b284)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xea1541a815)) (.fork (leaf 0xf21dc2b837) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1025fd3f8)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xcbd9031e)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13666527e)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc5a8b3)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0xb615429843) (leaf 0x11862926c)) (leaf 0x1de344678cb))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xe6dc6250)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x14ce9228a)) (leaf 0x1f63cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 19 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 3 5 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 26 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 41 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 23 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 7 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 38 3 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 29 6 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(inc h 15 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 44 6 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee39c5b877)) (.fork (leaf 0xde1ac3382f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xf1ddc256)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xb7d68236)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x13a8c4)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x20230440841)) (.fork (leaf 0x13224444809) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xba14426845) (leaf 0x10ae0e41a)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x124818)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13de744e6)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x19222424809)) (.fork (leaf 0xfa1d432855) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xca15424845) (leaf 0xff5f73ec)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xc7d8830e)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x13365f4bc)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0x17e2ec4f89b)) (leaf 0x16224446889)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x11562326a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xe3dc024e)) (leaf 0x1161ab)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x14968b288)) (leaf 0x1f63dc7a8f3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 18 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 2 2 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 25 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 40 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 22 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 6 6 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 28 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 14 6 (by decide))⟩,(bitC h 20 1 4 (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 43 6 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x6a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x12e82c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0xc0d7a2f2)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x12be50278)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xd219c32863)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x2b3))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x110619430)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xdd5b324a)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1438d6)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x15a29416825)) (.fork (leaf 0x106a0b) (leaf 0x151872))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1318b2)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x122814)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x1386694d0)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f63cc6d8d3)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11c63126e)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xea5cd252)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x15069928c)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(prev h 4 6 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 35 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 27 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 12 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 38 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 30 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 16 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 45 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bfa748c80d10220c3a747c843100223fc3fe4e8d8f5e1ec46ec4e8b902e210a740c74d1d013a263c38783109d3a1e1bc83611d0b0c141838dd69d0737243a08e818ea2377273fc2871bad39f641b860111c617ea73dc89b0c9939e623b843a9cef1c4c38b8dd89ceb10ec739c3030602375a6e4c83f0e7a37243a04e7185e60bbc6eb4e6f851238aa736c2f705ea375a735c2c9059e376a734ccbd199938867108b1a9ccf388458c4e659c422c5a731ce21162939867108b129c27384c5174e5f9c2628b272ece131455396e7098a289cb3384c5134e0b9c16288272bce0b143d39567058a1c9ca7382c50d4e519c1628626fecdfd1405393e6fe8a009c9b37f44ff4e4b9bfa27f2724cdfd13f5391e70d89f29c8b38244d44e439c12269a720ce09134938fe70489a29c7b38544c34e0f9c1e25da71dce0f12e9384670889689c0b38444b34d7192b235c4702894a9c7335c44a34e37905e12fa71ac831009938ce41680409c632034281864c9c5f205c36687b29c5b0a041fb4e2b86e20d82714c2fd1bad389e2d485fe9a1b34346eb4e259bc213f438e84f49c472cb43678b2e9c432c3c6f28b109c3f051441b4cef907a0aa467782b09ae725fc4c08e018a0a01cc41f4dfb8a2e01f441c4dfd93ee378c4fc4e0b942a285c703c5b5106e036c2db88389c07281443f8a069bff28c45198e0d8212045c41a85cf106d384e5118deb144938764f389e510f2270a70dce1b13aa278a70dce1b1c3a38244d58e17133a384c4c68e0f12fa38346ff8e031c0e382c6fe8dfb199633244864dfb9bf6246a6fecdfd1251382e70589329c0f381c4a04e039c0625426ffcdff12c13836706896e9c3b382470b8e151c1e38444df89c1135e26a44cc899b132226244bb89691c3a381470089491296251449c8d73126d38764ac856512a9386e7048e171c2a27444e989c31c3226ec4d4899b130e25fc43689809c33270c4d68877135d35c66b889351bbe24da6b8ce01127138264cf8de91341385e70a8e131315385670a8e171c123814700895b12ba25544a4894b128a24e46b889369c2f38444b54e159c1e25e2709ce131c2238344b64e139c1e25ea708c9631bce2592707c9711bc225ca706cdff1c12257a6ffce031bfe253a701ce071c0624fa703ce0b1c0e24c2705ce0b1c1a3324663890a9c1b37ec48c4e0b9bfa249a704cdff1c0a25326ffce031bfe24f2701ce071c0624ba703ce071c12331c66289089c1337ec48b4e079bfa2492702cdff1c0224ea6ffce031bfe24b2701ce031c0a331466189069c0b37ec48a4e039bfa248a700cdff125638047018cc1197e240a701cdfb122138066fe891e9bff37fc7008cc319822412700cdfb122537fe4908dfd906224726fdc82d121d37e600488cd001537de00488cb001537d600488c9001537ce00488c7001537c600488bd001537be004889f001537b6002885f000d37ae002885d000d37a6002885b000d379e0028859000d379600088570005378e00088550005378600088530005377e000885100053776419882f1095376e418882d109137664178833108d375e4168831108937563ee800a9ba71eac0054dd18dc6001a6e7c6e1000d373636f80069b971b740034dc98db6001a6e3c6d9000d371636b80069b871b540034dc18da6001a6dfc6d1000d36f635f80029b771af40014db98d76000a6dbc5c5000d36d62e180069b6717040034db18b7e001a6d7c5bd000d36b62dd80069b5716e40034da98b32000a6d3c597000536962ca80029b47164c0014da18a42001a6cfc51f000d367628e80069b37146c0034d998a32001a6cbc4f30005365627880029b2713bc0014d9189da000a6c7c4eb0005363627380069b1713940034d8989c6001a6c3c4e1000d361626f80069b0713740034d8189b6001a6bfc4d9000d35f626b80069af713540034d798966000a6bbc4b1000535d625780029ae712b40014d718956000a6b7c007095200126b6c007094e00126b5c007094a00126b4c007094600126b3c007094200126b2c007093e00126b1c003093a00026b0c003093600026afc003093200026aec003092e00026adc003092a00026acc003092600026abc48f0011355624580089aa712140044d51890600226a7c4810011353621780089a9710b40044d49885600226a3c3930011351613d80049a8709e40024d4184ee001269fc275000934f613980049a7709c40024d3984de001269bc26d000934d612780009a6709340004d3184960002697c249000134b612380009a5709140004d2984860002693c2410011349611f80089a4708f40044d2181e6001268fc0f10009347607780049a3703b40024d1981d6001268bc0e90009345607380049a2703940024d1181c60012687c0e10009343605e80009a1702ec0004d09811a0012683c08b0009341604480049a07021c0024d01810a001267fc083000933f6040800499f701fc0024cf980ba000267bc05b000133d602c800099e7015c0004cf180aa0012677c053000933b6028800499d700a40004ce9804e0002673c025000133960028023000d338e0028021000d3386002801f000d337e002801d000d3376002801b000d336e0028019000d336600080170005335e00080150005335600080130005334e000801100053346000800f0005333e000800d0005) (ReplayFast.packedGroup 6 0x210a70dc8370b663dfa721c1071e7939161a88753107d37f66ef84b49c1720e42d586590ca53b7e76f88389c271c7438c8dd89c070cfc19d884ca00340047018e131c16393c5098dfd1c8a390c70d8e151c2e38244f989f51c32391c4d789e70a922602723c9871336391c4d789e70aba2642723c9a9132e269c4de89cd13aa277a721ce43136e391c70e89c89c8b391c70e8e45139a278470d89f49c073fd451e500194a2293c8008a3f1c062902800ce4f141e395c72f8e0f9fea28ea727ce4f1c1e400c4f090011c8a273a707c9f1200627544ee5003a002272c4e48e191c8226ca800ce411c8626e2720ce412002400c7078e111ffe35c2801cd73130940067f689949fff254c26989549ffb2c046f78b029ff72cec6f68b3c9ff320f45a4828d16953fde60187a718093e066308f8118c53ba67748c8d08b2322a774cee9108538f66568df7195d37fe65a8df9196d391672189bd1c8a3fb470b89989c87390c6ff8d731c7937fe7f689969feb28c47fa8a311bfe20ec2ea8a329feb20d4519810d10813fce0e188389fe320e42d986a90ca93fbe55b81ed15713fb64c78dfb13213fae4f289e70b1a161c6ee4fe996f62e3c5c88b8117062dd44588b6c9fcf20e42d986a91d693f96034805e9fc712e42a84fe1906e051468881489fbf37747eecde91bb53f6e134829304a13f662d485fc9faf37941428fd69fa31c147e84fd784ae09427eac7cb0f793d561bd83711eaa15527e9cc4507c6311a7e8c7091bb93f3e29384b909693f3639084fb09e93f2e2b085549f9314942938dd89f8f0b7c41e4fc58a02378439085071ded3f0e6e18dbf1f81363641b85fb1b5636346ee4fc1907e3efc47e87429f7f1cec41f4dab906e3dfc6d585fa9f7b0b8416b8dda9f7720dc35985ad1efd344e41c8d131f7301e46ed4fb797a62f547948765107d3ed60b481249f67210c3fc88fd100138a617c8e289f63073441c4e2d908210747164faf8882210a69cc32d1a720cca706ce0d0baa20ea7d6c56f1b363eae2bd8ddc9f3320f40e781d103aa376c1698f9910993ea60b6816f1bad3e9e41e82b119de0f241e08d431a36376a7d2c69b044e20d269bcd371bb53e8e1fe840910993e86420840d02060fba7cfc37906f6155a7cec86f035d3e6e0e880c903613e6641e83fd05aa0ac27cbc16f00bd3e56202839f07813e4e1ed83dd1bb53e4604880951bad3e3e1d783ad1bad366e2b78d9b0ad53e3673582aa9f171cf441f4f8988aa0e742234d13838607246898f8783a6376a7c2c7610ece37727c1c1ab10d206ba7c0c40710813dfe2fb88369efb21041fa88af07dd3b9e23b8ee69ef70e8c1f74f798b1e16444274f7789f615427bac61d0c42213a759c72d1d653dce41d85d10c7e1a0a7b8c8391e7e16cc40c8e8d0f653dbe3e387c1109d3db6649847d19293d9641d86991ec93ba66458c8d1dd2203c41f4f6b90761aac31b86869ed31a643414f678eb61d5c6ee4f659076172c29486ad1da93d8e232830e9ec3220c0a54f5f8d923be47aec7bf0f8a213a7adcec70ff13d66016883c9eaf15e42808553107e14ac7904f558a0220fa784c7a11e113d4e5368a829ea32adc0eb8ab89e9f172474f4f4d8afa15fc7834f4b8f3e1e027a4c8d30ae93d1e41d85cb0d153d1642083a9083a3cba7a1c745107d3d063eb8f329d770e7475d4f3f90721acc287863d1db13cf6101883a9e7711740d74f3987ca213279bc839103216ac32786550a1e36dc40c8e8d1e6b1edc47a87ba9e131ae47844f3390820fb446083f09e63157c2b285589e5f0fb44204f2d98ea37cc63b4e9d8d321a8c74e883b1e57225c1014ec9907608bc7644f2997a60d0c5ea4f27988a311c3e587cd1bb93c9634c883b045e3a72791c7fd11e6200a790c363116a0d7a78fcba517753c766078df118213c3e64b8f0e9e371e7c78cc2fb06bd3c5e45b84429e2b0e7421e4db98d9636e43dc4f138d923772788c83b0a6e20a43434ee39dc63282787cee3193d3bbe777883e9e1b14ac2a94f0b8b9216bc7524f09904a20aa783c8151026213a782c445112a10ea77fceff0ae13c0e41d820511263ae2780c6990a52154a77fc8d10ae53bf640c85ab0f653bee41388150d5e20aa77cc7b512021ee276cced910713bde29284f49deb116c779c17108813bc622d84409daf207476b4eef8626229418a4eed8c0e182c4274eeb988a0f7c6234ee99916119c6464ee782e2111a772c759109d3b8e64d8df519393b862d987b29dbf1acc76c4ed189a23b4276ec6410c7e376276dce8d0ff13b6640c8ed78b66193a763c7291d8d3b5634288f30d153b4e2b588db0ad93b4635685290ad53b3e31e863b1bb13b3634c85290aa13b2e45c83609d9320ec0c28eb89d8f1c9c6ec4ec5829e20da761c5f711ce17e2760c55111b6153a74ec83b0d463a7275fc3c5114a0f1a75dc84302e23aea75ec20510753a0e741883e9d77115c2214eb9840220ea75bc6ad0d093ad641c86371032193a759c72b1bb13ac631b88429d5f37d42434ead873a0e8c71788429d5710fc4214ea9850609f46eb4e7f851e39fa753c8391036193a752cde30c6216842cd4ea3901a1fea750c5b11bb13a7e41b85af0bed3a760b5820a9d370d0419e8dda9d33052441b4e979bf220943e8881510553a56421880710263a3a749c6fb11ea)) (q (ReplayFast.packedGroup 6 0x276472c4e4f9c9e39044da4e4f9362271a734cca51cd139366518e689caf32946544e5f994632a2897d12f14c5383e8978a60a00344bc8008a649cb7396c524512fa25e383c72f8e571c9a393c508512f9cb62932896ce5b149539a66538e689dc732647714ee999123ba2895cc871dd141066429040a253320c8204f2d98be3cb2893cc5d1e593ffe62d8ffe9fef31647ff4e3998ae38e2702cc011c0938ee5ff8e3a9e3b2ff478e8ff718113c7678e8c14a24b2f04891cbad22432e6c88fcb8520572dbc711cff916b5392e5958e4a9ca72ca47294e55964e39527fdcb231cb93fe67308ff91ff62c847118b309ff73fec59f4ff99ff22d32710caf11c41399e5778e669ccb2bb47324ffd95d2398a730d11d1cc23ff4573902b15ed3ff67fe8b04a23b2b4488dcabb22332a9488bca8f222b2a04889ca6b1c93295c728cff5148539664f58fec9feb3e047fa8e591ca228244f48e489feb3fd451a4f8193ae38f64d889c49c7f251471f4dff928638fa734ce691bfe38f46594dff9bfe32ea734ce691f0238f46584f819bfe32e2796cf2d18e63e046344f2d9e5a31f27ffcfff18e23e046334fff9e5a31ea71cce3918de3e046324e399e5a31e2702ce051fee3032702cf1d183138ee71d8ff7181538ee78e8c169ae735cc7fb8c069ae73c746094e4b9c9635cc7118b389ae73fec5a34e4b9ff22d52729ce531c96388c59b4e4b9ff62d12729cff916a5395672a8e531c462cd2729cffb168539567fc8b509cbb397472a8e23166539567fd8b409cbb3fe45a74e219c4239748158afe9cbb3ff45864e679cce39748158afc9cbb3ff45854e659cca39748158afa9cbb3ff45844e639cc639748158af89cbb3ff45834e5b9cb639747268a0d1ca9396e7fa8a389fdb3fb472d8e531c96282a7f6cff5146d38fe71f8fed1ae638ec7028e391ffd444663587d518d934de6f2883d056233bc69b82509eaf3d5c760510f842a084c10c8fe31069391e22b846908ca391a73ac84308e639d2686c841105220ec1f883f7023e3432886cde30222035c05f510b8426033c0d7502797a62f547db90269fab1b247ea51099bca1b9c36586c09fb320dc3028fd8a20f3784032805ea20b20ec356901c9fb737947ed510386f23d52880c83b105240727e6cde11f993e6e6f085251f993e760e880c91f3a3e6a7e7cddf1f9d3ed641a80391f6943fe6f0807b00bd3e5e6f08f969e13379412b839904a13dde2978f769bf337e47844f4f9e9e20da78dc7a71e3543f66f08ef69d5b0e547564efb9bf23bea87dc83907a60f5c0e150f99c2e08e2804d009108143de2a988d50ab143d641d8f3d1112081a6fbc3771bee102424650f3906a04a443d812aa1e31ae46fc87d90f4a20aa785c7b11e153b5676a883aa1df37a404750ed8bf620da875c443108543a621d8842a1cf111442150e58caa20e2871c651107143862fe8836a1bf17fc41b50dd8bd620d286dc30f107d43666f286c0a1af37b437250d59bee1232869c68710754346341883aa19f37a429150cd8e8620fa865c73f107d3a5e3ce8e96a193381c41880dca18f379412850c58e8220fa861cde709d137c66f887aca183378c05f50bf861a20fa85ec311107d42ee189883ea1730c5c41f50b7862a20fa85acdeb0b8d42ce6f0805ea1630aa441e50af9bbe00aa856c14b106d42ae153883ca15337ac07a50a79be610c2852c147106d428e0978834a14304a441a509f824a20d284ec12b1069426e0968834a1330fd4420509787de210284ac3f31081424e1f88840a123378c2cd508f838e20e2846c1c91071422e0e28838a113072c41c5087856220f2842c2af1079420e155883ca1030fdc420507f8ffa210a83ec801108541ee3fc8842a0f31a2441d50779006210a83ac7ff108541ce3fd8842a0e310f4421506f840e20ea836c209107541ae6f084f4a0d31a2c41d50678d0a20ea832c6811075418e6fc8490a00700f441e4e4d9c9a400c4f789e50b02279a801c9d5200541865e98f6717a9417e41d868311d61a1a82ec83b0d323dca82dc1271069416614982991bad415e42188190c6e3eca82ac6970a061552829c83701aa0544762505190520d7a827ca670c1a29a2826c2e71d360c62825c3a11bad41266fc84909c4f20dc3028e26a08f20dc73e8dab0c123772822c75d0ec6213a821c3f510813ffe7ff8956a007400c4ee4ee99dd23242820cee9191d35ce6b989829fdb3fb44c9503f8206042c7144cf1907a00e467882aa9f33074c0e8883d1bb609747cc82b0a07b17e441b503b813605dc7f25039835a22040d85037819a34840d7503597020b445c14fe59bc20bcc7f25033956e197455c503197a61d4c5ea4d3b907a0aa469d82aaa05f18640b48ddd205b37b46ed502b95ea385c5795029958a2b1c55b8ab91556227455150278ebe213a812c64f1071408e1af887506d14086156883ca03f1ab4340501d8a821a0280dc6950d05406641e82b110c60ab280bce85088d405620f9008a02720fc74d9011907e0b9c1b88316a01f053441b500d85ce0d92805c36511560d7a804c3f5115a0fb2803c26108ca0f02802c74f0e96213a6b8c25d07b60f12708c47b1fe5391e3ff8715107d386641d810704260822753c8390a2a3a9a704c42501fa0fe270bc6b1107608cc35b88389c2b14542b54f059e0a) (ReplayFast.packedGroup 6 0x8bc92952a3851220f2950c6051bb94a7e61f915f248a4a766268c4f1dd630dc61d529b8d86436294cc07124ed4a5e533816514d14a5655b865f15714a4e8278a5522454a462078fed88be435270ecbb3178e2f6a727ce4f1c3a3fb2947cdd5109d4a365b08b74a517299c30d8a68a513168c3508e30a50f20fc03683411ddd4a16533815914d14a0e5e9834f17a9437e41a8ddb232a00d49004db5906e16a43dd8db521bd4a066158c3aa4ff397c7264d7f906e386c2d98d7ea4fb299c30c8a68a4f72a3454a5279906e20e42d390e51b66437a93bc0cf035149d622b84469b332adc3308ab89f0b2f4c7c28bd49b3f367c6cc90c4a4e7033c1e35271884e20da937c1810306375a936c17502ee375a935c5a11bb136b66d68db71df149a6533861314d1499e58e917b163d499655b86631571498e2ce90909aff35fc86f52618f4e131c749524ba2a245e48a98bef22aa38ec925525f8f4e134437d520990721964904525d816e02e46ed50a782c6429a92dcddd1d021b1c3a4525997962f7a92bc0612165495642082952441494e08a8eb8a4a31074840524f8096469a6a4cd49109949361ba8360a49745646119245249330bc923cc3d189939167228ddaa48b449c7fb8ee32252397c7878e4ca48736046c5856ca483196c6ee523f846a213291ec5c90b9a376291dca95155546c68d88840a47313e483552379b6e36bc87252358aea23642b752339082041c918c841080a3df2917c5790a1615c2916c84302f248ae22d9070a443488442052298a2241aa913c5030d421542912c841022a3cba911c4c521da36242b75221822a1094797521f90760844115906ea40b1a64902521d8e1a1c2c4274f5586f215e47aa521b8d2a3d1a90cd0e908ee20e290bc093012e375a90ac69523ae1a32909c7d5212548463ea84250ded483e41e840d007642c2906d08f11064232905cdd923ce37f2904c5ab21c946360c2918ca40f1a54902c5cb0d19480e3ea9092a36711548d95201906a428443e90a2a3ff20fc12f833d217147f608e811f1c5147ee1d191e4a3f3210c23b8f04a3ef176c0839064a3eb210c23b8ef49f9713ec7e590fca3e7419447490d2a3e305fc0be917ca3df14242bc8576a3db20d420680cf23da042c82d51ed906a1034067825723c2416a8f5cfa50426434a8f4c83903a203547d851e78bb2175c6ec51e5a36220dc8f1c5db212d47860818dd6a3bf12ec87b51dd9bf615aa8edc22f0419476637b86fb1b8236328ebc5d30ba237628eac39b0732375a8c5c2fd0126462a8e9c0c301ee43028e8d083114642128e7c83903a601e484751cd9bd63a6a6d0cd9d1b4215c28e5c5010af215528e4c5410f1214042bc86990aa9471e08a80fd106a1a547069068a38b100c8d851c388ce115483a518d813246328e0c47708fa41ea8dfc15b02c23a6a8dec215013205ac10651bb822a03f441a8e0d1ed146e621a91b2a36f385c11790d29d3320d40aa803921e53ec641c908910e23ec27b0c8371ec23a628dac45b2367119c839517f8512025c8bf51b1a12e222c840504b873e412a8d7c83f233246540368eeea35b033c2098261200e22fc1df51ab8d4a1a4476a51a984aa431a8d3c02f012e03ec85751a58196426a77acef51085468e3558838a34306240c38dd6a33f20f40199190a33b0964863519b8d4a1a3c869519982a2055474d5197906a104c067909fa13e221482d519582a205546ed519380e2436a8c8c83d04c2104c858518f88aa111a8c6c22f043603e4106518b80f646260328f96a30f089c1098f6aa30b20d401c81552139460e41a82230186416a8c0c4031ef545fe0188119215d45f614d829d1bad36ee41e878b070a20fa6decdbd1b761eca8bdc263107945e65ef8be11e522f1c8bbcba9176545d641d85cb0d2a41e28b9c83b0bb2151c8324e2d880621041ca8e2ca2e30b4441e516f985230e26b9cc1f17f635ca8b6cbd717d145ae5d78bc8a2d32ebc5e15167970e2e728b2cb5d16e13fee5ae8b769ffb3ff47fd4ff5957a2b4a88acabd15b144768898aa69cc32a445534e5d95222ab2724ce491505396672c8a5e9cc7291452f51219cb22962891ca4514b1449688f912517b1447e88f91231789447e88f91211761447e815911f173d40ae711902b1711388e7fc8e2316e53fe67fc8e631cba39845924ff99ff22d7a731d11b1cc64474575511ba232446c56a5119a22e446455f5117a226445c5545113a226445454951139c92444c5424e499ca239245374e519cb2394452d4e599cb23fd4523501b822a20ec07e811b203620d28b1cde10122019c0c1805e9fbf0b84383870f05ae3f7a817c61302ce40ba8b0c83b0bb21ab429e86809def1ca427c8de10c66144477b4ee98f52130271ec42900853e0623f80de9c8312241724e4f9c9e39027f6ce4f13b23fb47c089ec9cb3393c72c8e3d13b53cb67968ee8a2573cb48955127a24e44aa8afcc4318a545766208c52a2b7310c6285159988231428abcc25186945566128c32a2a72fcc702515197a22f928a7cbcf17c945365e88be2a2972f3c5f15149974a2ef28a3cba7177545165be8b92a2872dfc5c9514196fa2e5289fcb7f172944f67258b689c432b7c710513b95c2388289ccab5159144de5598ac8a26b2ad4565513395162a72800d00114f544c68008a789c83))) (q (q (ReplayFast.packedGroup 6 0x18949e153d7820204146eb53d5851a20f26a0cd411bb5340e0d48d03035d4f4e41c8aa120664f465558ac0a79f026c8be53cda27a2b6c8a28e671e3e394c8a58b6522a62de48aa8b8f22b22e8c8938bb71dc62f2c9788bdf1e1e2fbc8948e3b1fee49269a99248a797055409852d7901a4b5a7c3c1d11f0d4f2687781d310714f1e41b85a90fa640f447590e0a78b20ec04c90f49daf3b5c41c53c38e4a144c83553bb823e333c147803127754f0601890b0a54b10049525029958e40a45508aaaa77f0bac23b8f88a77b41b44398eb8a777375c7c890aea773133c9dbc5cd276b12e46fe5295a52a36646ee4f398b9a3f3a75bceb710753f4e6228c471fa63ce299dcab726762ae29d9c83d204222848415395a72a4ec6201883ca7170f9c6ed87cb271533c669d8cf11bb54ebe5ef8c4d17de30f471d93ada6a630ba9d5c83502064e3a9d4c8a121754e9e2808ddca74b20fc12f939ca74720ec2a39392a743183473e539f8666229c198539d907e42e443590bca73720fc1c1807121753da641d91d71ed14e4e6ae8d59272620ea9cad39510794e663de88e30f6d4e5e34b85030aa14e3e41a840d271d4e568e880371f314e4e34a91d721a14e466f383491bb54e3e01d905a9f1b20f41408f8ca71b172c41a538b9bce37729c4c83d04c23e9a9c3c0c3270b088c0d45383907a0e0c9075381818e0f029bfc7d31c5d45d68ba883aa6fb385c872537ba0be434c70b8ec4a2eb1aa48ba53798a8e3aca9bbcb6d171a2d648b253758a7648a29b9c81920f54ace41d809925654dc642181851cf14dbe1738099071a4b8a9b6ca6714d2059c0b48dda9f5715e47d54e9184c23a42850c83d04c2100c8584d17a0b6345c850536b8ade235c2b9536989a215ba9b3c2e904d646a2903c6ad240d3c5642184551e294d962968554a6c7100c8035361906a033c019935f820a416a76dc84310323b6a85fc9d51c9d4936738924ca6bb20fc9ae90bea63f20fc038931f08ca4d7645990da9d6f150475b535b9bd637729acc83f101a4b62925c83f25aa432a94fc83b0a6e20a482f5111a2224a7a6ffc52920d14bce88892f31bfe2e445d18b8b249549168889244a2a74bcc8a94d739bfe4bcc6b94e39a22238e278ed2f31e3944b671f912c9ffb499c7fe4ff99c7e499c97a8ff916ed39569338e54a23338fc97a911915b1394e9338e52a27b499c89e4e0f9c7e383a72dce3f1cb5396697a8e3f1cb144be71f912e9c4738fc93392f51c45447671f92f52239445e71f92f5222d447e97a92671c7e447a815d2f51c7e499c8158b9ca2434bd471f9120a23738fc97a911aa6af4bd471f911915a5392671f92f51c91394671f92f51ca1393e71f92f51c9d444e71f92f522262ab2899d1312265449e88891269e5b4444796512ba22244aa7ffd1111ffd3fde8888ff6a2af37fc8ab51559bfe455271dd2f31c7538169798bf51c094d566ff8c20a6a737fc61153518a5e14cc6ec4ceda0b633b484d534f821e044c6eb534d907e09841b882e721b5407e80f883aa69720ec420840305123cf484b93498136027482553479c1a20d40838840a68b047408f8dd6a68720d4209905b007600fc76053418742412c714809b21fd4cfe7a88ac4a67b35a42628faca67719943318ddca6730e341af53378faa3cba99ac71f0e423762999d3231a7a376a852d0a511163b12998c8350076088c8cb532f907e0b9c74d8eee9fbf2e047ef8b82a65b210421281191e5d4b5e3c492d6a65720f401891d0a65313443e986f6a64f385c359908ca64b2adc0f58ab8a6470d141a5884ca6430a141458dd6a63f20fc0388465217d40361ba900ca1eb20ec10a90f49de7210c23b8ef2a63b20e440c85b321c94c6e41f83751ddd4c664f3858113c94c5e4d6852d135d4c5641f8bab1e523872989c83b0c6e20ec7b586ab11d21a02988c83b022a08bc836530fa5ea38fc7288f531c92413c52a530d881a041c985d097118a424a984c2cb059a2132983d17b061638047c55305898612dc6fe530380d6074c0d85301819e4c0294cc46525314c0601d841302614bfe41d906720f214f476e52fda22230fc94e915f22563fdc97dcee322523c3c9785001a1c623b481252ef8132085487a52f985120de4765cecb06c544c671f913125f2294c97b92ef20014be67079000a5ef4a1451f4dff9082306c1d18c1c9c7f28140688a06a5eb4bd471f84bd1bfd4bd641a883d1bfe00fc71f52f397f24b145fb52f1995639a2977ce5b225d4bb629d850f20d54bae20e83f8a5d3413c52052e7906a00bc20280cf20b53d660238f59215d46960a891a4a5cb0e2c1b552b7a56e1eea971c37506d54b8629d853f1bb14b7e01790aea5bb15ec6c38556a5b715f42bf884ea5b320fc8bd92d78a063e2a96ac8d51e854b4e70085031ddd4b466e68dc721954b3e6ee84c71f594b362bc85090ae14b2e7ac8045215d4b2628790fca58f15f434f8558a58b4b141c2883ca58b1e4c41f52c3898e4af2960c033215d4afe6c58d870a9d4af628a8ed29d873b0c41b52bb8d96376295cc8370c0a16a481e525780ee495a95bcdc50f654ad62358449088d4ace41d821b020e3af2958c841020e4abe2029096a55b0a54955c38d20454aa668f8ddaa4972e845dc8bcb2495482641c881924114a9e23a8446a54b0fec42652539076) (ReplayFast.packedGroup 6 0x1d849ad54e790761a5c82f54e597023ef45c154e39cca2b0456b54e1970250cc5c154df85d2375aa6cd4d920f551ae0b5906ca5af4b5c41f4e67818a0f02682d0db1a0a42e2732d12f1cc93886897913915623884562913d15b645147338f1f26aa452c5bc93f7171e45645d1946b24893ff68978ffca9bb44bc733513ba25e44eaa6dd12f1c41388e8978e22a05744bc81554d991de41da9edc52b27b54d6e9ad8ddaa9af4ec44204d0f84ca431a688cd111a1e426aa6ac77f013e0d82a69ce4b2222309c61554d1907608bc75c54cf8f3e4762a66c6cf04d24ca2a65c83b0bae44129e6d12f153644e45578e2124f64f3284ac405212933de67b8cf91fe553261b882e706d5531e10991daa98b20642d892b6a987494c41c54c19086203438a907ea97f0a54924c4251e65451e5b08b7b1fd244fc5d19147176e452c5e593f717be4564a06924924893a8e421871b1d4552f6067821324da01a40d454bb908620a4391907aa9732ecc5e6915127ee45648938ee325e23c3c8948ff7189a30f49d6940d296f2f7c8bc94b5a0622efa93dcac5205240cc93d54b388ee16c441c537d9d7a3cac9be54b188ae11cc17d8179088d52be23281a8a95b0e8c42054ab908210340839096a80b20dc3749404a953299c30f8a68a94f20dc26886ad1b5552965c0870f1705528e7a88ac0a92b21042e5949523c9486e37484cf0ded45d6311883b0d5245d4470921aa2df312c613916e9e8b311462387cd290149464209251110e3d12a50c4c90c1243b2a4fc6f11b194e9e9d3883ea93b37b46ee549b905218b49034d1b9a360f22a4cc5110ad54e9e9d38e82a92f132ca295495881a20d2a49c1d5039e2132a48c6310c663762a47ce1720dd52362d89090a9170bfc83d5489a89e233c8e554878b061624793512f95ca50fc5715157a2ae44bca428a5ca25f44bc53a548594ce29a452a888f14a5520e5cc82ff172d5206622938b188d38962988e24a8ff4d1c8f1883a9a4f06a469381aaa8fb11a4219907ca8f701c411181a928f322440d354778faa10743dd51a39c2e0834781816b234551d641e840304ae42c2915c8431cda48aa928c3a924a13aee75d8842a8e714e429e8dd8a8e313ec8354cfb8efa4f541b04d079bb63e1c0378d019a02341c67d90eea8df0454106546d907a0dc41308ceea8d72edc6268bcb187a2f7ca0693aca8ab0b9c1c69454a8d32904731883514e229cc9428a532245519e41d809904363caaa32c8371c2e13448764f2b90763cac75e546386f620f2a2ac27f28a9518641d821324da3cf27ffc83709a2514a8edc16b23b549fe294868c9e432f9c1b18f2106da20fc5d48fd322d645645f0940d275a30f4626912b1dc649fc78791291ffe312461d8c2b28bf4fc4a2ecbdb17ba40c45df91689dcb1d54772545b835e340c68e8e6aa8b30ddc42654579076085404c8f3ca8ab0dc41b45453906e1acc70d545181324be2a27c5010af2155a95ec7a3257951360ae81631d35512e55b81e7157142de41f90b710de42e2a24c7d51e6544d6421845721d544e689c9135156e2ae45578aa3113a2a82a23cf8f21d1511641b87d31e9d39566698cd91c5209a41c6832ca6a720a479e5153a2a64d4a702ce0526a5455670291549ccb399472a4e0f9c1e29d28abd12f14ed4d4e9a991569c974d4c6184f1d9e3a2f5c5f64e539ca6499c7258b6aa887394c5b353559ca62d9278ecf1d26a938ee5f88e3aa807026ca0154419e5220fc7c286170c2a409a938c7db24e150fe11386a3106950f610a8099022a476a9bac71109fa4dd28c9c83f08ca464a9cdc469273537fe41d86ad1bfd46968d28834a67b359c99e530184464c02986d30d1081497e1c6925ea4c30e34930543b8a521a942be856ea873486c41d51e5a3ca210290cc62d108618bc3119218a337466c41d51aba35620ea8e2c84105124712a1bc7d507ed4d9e14383ab26cd3ce62658f38a86b1c949ba54338e0e3ef4387935aa7170fa49c55431873e0ba412c8fdaa77b4ef441d50a5a14a20da968c18301360bf487f52d59b8e20fc6e692d525a14a461c09290a85f0e6417c826b1fad41262118235209147ce8f9883aa85b18a42d085d1212147468e8883c9c5b38b4420542b88b21f947d74e63a25a398a800d001107150a640b9076a84f203483a5425903641d2a11cd4b109950863169072a83f5004913541d882e1084a03541b813a0d82a0cc843101a18c47475417834e50560678834a82714dc3548637240950464208e7f281f100c84b540d97de38eaa05c4d11efd502602590aea80f085c107884ca80b133c8ec5403813a375aa00c4bd21614ffe38a8842a7fb4adc6ee50fd89f643f2953c185254d4fee10a81aca7f30e941d38dd6a7ef454c8aa4fc796b22d829f2d3e51f8e21329face511c923d4c9428a5299f733ec67e81aca7e72f6c9f8d35517d63c729f7ca671eea29a2906d20d1071341e6828d09035934066808d0703594fb62aa88cf0aad4a8630492a0a7d71aac34653c99bf614549e453e9857e421a7d2c83b1f4a4f9e83388f121a13f1e5c08fc717054f965c18b8105b620f29f1cb8111622e0a8b6d16d1ae54f866138c2aa1d7210c83888bb21d54f7e3cf84d10df54f763cf856aa7b71e7c3c48780a14720d4851886521354f6641d906511ba41e29e1c53109f2)) (q (ReplayFast.packedGroup 6 0x4302ab6c0cf08ae0f02ab5c0d3218148be29487a3245e4b3a6a4c3c51a92353e1e08d4f078955a641e8379241d388ea8e9483262e388c8b3952b20554bee7b6912b25f5559e7a88aa0aacb20d406490a31a3a06baab1c8431e0a05f47394def9bde2132ab0cac3151a3982aafc2eb291555762688d9b23b1556ea8e931722423d4c97b8e48aab3078c4265115a22a3992aabce071efd5556209905aa95f031ca5755538f3e4da2aa8cd451a42376aaa7ce6b23a155361c89062aa97143caa05549907203647d854cf9b36533a855c83d082642aaa13c8430e36509aa95d3e316d93db67b68c93103e32527b6cf6d10714d065589028a89b46fca268e02a367115442184692366240483a52f182f244d2935c4b924d5547653e950714fd54e6420840d23614cfe41c8aa3155e4cfaa83c17b107618e40b98838a49702641bc8360aa63210c17d84772a15544642182f11e29540e42195032269419e41d86ad20cd3e767ce95111085542e421950b21d13e767ce9531107e492c99a8da50fa64ada7cec8412a623e74a9995232a0e05cc6df8ddf2a72492c17f883d080654741b4837b1f7e380497887d31faa4d02978cdbf2a62548c41f95331f3a2104a9c924b107a547417f836906f63efc81192f10a06270c5cb87f70fe2315441d8acd0c6e1a645518b592a554bc67ce9533108254e492582ff2a6254746df9523107a0da41bd8fbf2a0e05cc70084031bbe1f4c7ea92f12683210496893412a6e095caa3c3c911020f12686ce071f614bc641d8d5d1ab64d442ec86ad1da954aea918bd52a622ea4a838f5102e629f45469133226e536c85f912d22ae2a2454c8aaf158a2b6ca6e8e532a662e0c9aa91431e3e3e745f38c951ada35a47938c37148251a4543952b2a5a398456b8ff51cca3ff45b08ffb1fd22e2c5d18ba1184e4bc2a24cf872071492e6df95232a62492aa9cd3d5052a1f4c3649538aa7f0aec843525f88ee54327a1c039059e4eca7c6c0391f19550e8259096aa633e74a98883caa3b1344a8e55318fa61b241b882e72a66515426886fd2a3a4f541b4553ba75a30f2aa0c6e70dd237627cecf9d2a22210a9e0c3832781478608591e09f3b20f47ce840310813e7641e8f9d2a66548c6df9541105220ec420953b2a6236fca8381732a463e74aa181d12496033423281ab00d23d0aa9dd53b0fa644247ea92b71b4a37646f08d912196098423283bf0792031c1cf8e7f0efa0dc4173925f28060daaaa1cf9d2a4636fcaa184652495550eaa095311f3a548ca838dbf249620f44208281105220ec0b98ded2a8654fc6838ddb00de51241bf8841105220eca18846f283a3ccc68681f505da43faa24c83d04c20a0484382cb059a11e42379406aa8720f4420828102e637b4a9f8d071bb6550c037884102e61f54a249081023e07d4825807505da42caaa1d2b71c0e16cc8e74f43aa8220f44208281105220eca18953719a253ea86ccff51ff954fe41e828128d95506aa086c9273155067ce9077107a1f2caa0953f073a2102aa0cf9d2a4636fc92555319f3a548c6df953129221b149cc883d10821f2c20195412a6252443628f9d1b7e4e643df87c521b21bac6f2862d1076548ca838821104a1dc43b5877b1e86550c96d95332a4637c47ae869f0c8a1552aa0d077073a5502a9fc2612a7d551625e803f1069550e41e884108060e0c85080312a8554c642095332a76377c316883b2a4636fca98883d0502100ca18953719aa53eaaa1d53722c701ec1769162aa8354c4a76953f88aa0f22a90cdd71f2239cc87f4f9d8e5654cc7ce9521292154f601f8550aa43132c3e986c92a41345668a8d211f613ce613090869f3b21047ce8f391b4a1f4c95b4f399e723aca9dcc5350dd24ee2a9bd04b268a425a79cc7751e713e7641a883d0e3620fc39587f11b2e54cca838f9d287e084c41d91e71d6d3e7641a840d019e05cc6f68f9d2a6e33b4083883b1dba54ec41a840d019e37b47ce953700720a0416793b2aa771f4c36486e92a73133c37e55379f0e376c03781b0aa6b0cd44388336aa6737046e79398aa6320fc28190caaa5f2adc0ec8ab8aa5b2a347a88a9527a154ae98b950702e629f4a8c8f5314ce29a44478a5326322754724552988ae06baa93c0cf2a3d54961ce845724e5548e6e18dd1273154863cf86e90e05547e1119302aa3b1e9c1c687d30d924e646e786f8a9d70e0ca75551b90820e748e254ff8a6e53fa886c0c722194bc663f8843177245349fb9159224e3b8c9788f0f22523fdc6268c3d275a50345ef8bcb179a2efc5d987151755546698b89d52632394285fd317217d372e54b8aab294536fe6df8dcb2731545e9aa8b78aa2b11541ce8f151132439a939c40524e5544e567867715995446a83884108ee05cca864ef588ee0bac77a550f9bae01ec196550d873a0bec93a550b91863ebaa84c6290c563762a83c8390b661f4c95b5505873a44d2a81c1790c7220eaa80ce6b03c24c22865c83f1f7e23ec86554ff8d32419aa7ec5150e9153eea01838d299153e64208403073a4202a7bc10729eb103484954f389f63762a78c7b911ee1eea742c11102323a12a77c83b042620ec0bc8e42a9db45ec13092d6a9d720fc130931e9ae309746b88881079153a62ab855527da00fca1f905aa8b30db4a2c535f906a00bc9af535b8692) (ReplayFast.packedGroup 6 0x382e46b8e0aace7207c40c884305f6542a6c4cd891afa40f2b38d0331545387670e94d2acbb59747fe4fdd988a311c79383e907ce3f726e7c6c91b9e1ef2ac6c6c92b194f5e9eb8f3cacdf270c520883513aa4c64a8e566d826e3fcab35c843030a542a70ece1d27e1528ea518838a05b2adc55c933b03ba07648165669a5fa309c615501d8d564072b33ce4b187959968589663aa8a15427eacfd52b7159865c0870b1705597e38382d71ffa57fcb2ed61b1fe9596e6228c470f9a0fa47ef4e3f97022e0ca528e3eacb31b2c9945657898e4daa96dc7c125b5360e6c18550a7171f349c556558a0615f434f9594a6ef290441a883714aa4a14b1953e3ab124f8c9bb56538a8602648325651819e104423083c0ac9f55847a88ac0ac9b2f4c5ea8347069a2132aaac83500765552978d2f11085371652a814114a5373e6e78dc4ac972b6ca6e564980de4132b23c6230d2e434a7a4d2cd1f563d22a94c0cf2a5159165389584ac873abc18d908eaa1f38a4a8750c1a4da4302b20c44d088d58fe8178a68a5db13f4976563d97165622b1dc06b1cd558e626386f8ac6f0afc1619018ac6b0b4ca495633a2463d4ab18c17d02fe375a97ac83d05064bd2b17d3551cca520a976c62525d958b63b38f44ac57499c623561fa81a2f6cb0f562997be57a69fb940d2bd14ebe5df8fdf27222e3c8a5958327ee2edc8ac8bcb275d589e0d5887b035958967a98a96ac471b3c3de562193aa4c64889561fa7e2534ab0ec6ad2815586e7a98e609f733a6c7dc5619ab6e428a9adcbd317aa4a0c9ad56178b561f3479a50c98a124322b0ad0411e1d4fe623b93f8ac2701ec81d5611a2ca53848b3560f96c62dd29adc76726b558361738368aaaf555c847560b9cc24362b04cbc72c0f2e2cac48bb2ac0b06dc0dc832c9b3f15e46cf8574ac07131481e56019afe4ff26a6cd571a9a3494a2c55ff94ce29a49b68de92b49558654b9560a75f4ebc9225361906a084c9b055fd8066416aab0caa127a62aacab04fb9866e0ccc1338fb8abf72b5c73255f99ea62a5c55555f79f0e06caafac9c313aa4c6488e55f3979645448bc93f725f750348ac93ad187a31347fb92faabe3210ca488ea2a10b421441e55ef82d611740ea910aa18f09a486355ed88d611347d75085a10e219484253f9a7f249d288dd11b1ff94ff66da93fcabd7104cab655e9a2b24eb4923d2472489499e1f383e91bb55286a508836a8bb2ed45e3945d24ce2f6aaf3d4731bb257962668dfca703115c9c055e386fa4352af0d16522cd5636383958cabbf20f41bc90b0a843210c40694209ddb3bb473e516d90860bc4a8a4d239d72348c79e511f8a0620346e455b5ab7e22e4ada512fa25e447c5df903122d957768f48d12abb737b468955d9902641daa22c83709a25112aebce071d8557565c0921d1705574e25d857b21ed4a6e362929aaba308bc41c55cf815242c2ae6d4010aa1572e71388371bba131482355c98d921c1c37c4fbf9b8e3efa73cc2fb1cf1571e41a86050b464372ae2c22d041e41b2ae1c5012b294ba652992e9106d360e6c18554ab83541c31b8f3d042620eaadfd2c50f120d82adec7890aa156ee01992c102724272adcc7a7259956dea1f821320d14ba689092e8ab6b4b143c48362ab670bec8fc55a9815656a2ad8c09d24d956be41d816b262156b65e9834917a94ba67a992e92a394b3696692ceab5735a496755a98152416a9c8cbd317aa4a0c9c88f84a59313ec96455a7906e184c9e34dc59b8a5632ad2c6130c3237727c0c6ad245d5656aca883ca4c31c3c93050c99ada35ac7d5857511a64b3287cd0f921923e0411d55a39f564cf426288d90ae9430606190c0ab433eac2aa50ed9afa3624876559f9b923eaaacecde91bb9566e0679316ab330b9c73755979c520d7aacad0f72a8a55c6ab88554a6730bfc38d9338aa7f54fc1b4559388465602ac8cbd3068e2f52ac7c7c30f92213aac6c6fd11a61c02ac5c625259144963e58ddc9c7f1c1c6ee528f845a3af26e9cdd3251d4bd641e8033215e0af481052679e522ea26c2cd7b1b0a40f28b7cc37187645ba894d1291e1d35ce2109308a7eb11a41e0531788d20f028a3c2fb25593db6a1f821321a1520ea418f6d228d52e67b694b8a79b520c7b693cca9a73db4a69551daa3a4c5c9fa4f219eda3c82897d483262e54748978d7324ce4bd471f912517d13886a418f6d1c4144467b69110a5fb3db497e52f3a9063db4979530faa3a4c5c98752459eda49128b3d48322cd3fe6a8e9317225e3fe288cd3172a3a44628a4d48322913c7ea418f1e9cb34c5c72c511da62e547488e5117a62e547488b511fa906547498b912f223d40ae98b94832a3a40aa890d3172241446e98b951d22354d5e98b951d26ad392698b951d1c91394698b8e509c9f4c5c7274f53aa3a3d4a889d51d262e444a899d51d226544c6a8e913115162a7a771cf6d1dc53c3e7b68f0eab13520c5d05587aa3a2a22ac2d51d150d560ea418ba2ab035164426838b06d1350e8438cef1a863e1aabfc21f02a6426aa9ec83d2a7a421aab9c83d0d2e4154ab990f6aafb16c43d9557ba57e3a046ee8dc7219955e636687bca1cf210c873889920e154f6962953caaef0adc84352418cb24902abac5030d2e20f42948fab0ab24154ab9d5452ae34b14858556f818a)))) (q (q (q (ReplayFast.packedGroup 6 0x355e41a88411076041cb6f950724e210141098e19019e3cf46ab909b013a026c692904b2182344487c56dfadbe20dc3eb8fff10715b7e42088372dbe1764b6785d7266a210c41a8405073a55b2b72c39d24615b8e41a8223271d5b861ce9410adbf5b7c41b87d71ffe20e298ec837107216cc6bf9237a04a48dc87254ef8522431ab6fc8412dbe20ec41a94ef1c9a20f276cc839103220dc2d98ed9263a35fc91bcd9d246d5b7e421883924e2206441d88370b6620d49a388410faa084c3598edf0a1220f420682891ef64adc91b84c5207a569406790a2adbb033c84d55eb9b324c94b1f5271907a49c4af588349b1320dc354854109a23eecaa594ce9bdf2f541a68deea4e320e4b6792711b12210c39088370e3e479c7ff56db9aca3e126c2c45702f241c2b66d6cd1081362641d88351082231408384052da6362404d9403018a0f141e590c09b13210441d8835118a4ac414e8405020e5b4ca30565ba8064ce2affd5ff1c4543064208107212e0a6c14e90c122f93ad631b907ea6fb210c31394c0adb34c3441e56cf90825b2442187d5106e20e441a96cf0b662064b6c937d0d5218dc75a8ff11b3a1014b6b883d0512596c41b86a90b6636246bf86790cd2361487b565ba46e47ec7ff52378f764adc91b8ddca6fb20d44208405106a210441d81072d9e5b2442188392da64df4a8395c101360274a018213019e3864825956f2cb6426a9bec8412d9e20d441d81072d921f54b698213019e426c9be809b013a500c825926d2ade596c70c537d9076084c08388391086206441b85b31e0651849be8e17053a3b647bd8d9d0f764adcad28db7207a13146ee565b9a22355c69290f8a2bf4fdca0693ad29a630f49f8915f28ba49148b3965b18995b6642095691069550e97c82890126025caa156d7908618dc40c905720ea52b4acd56d5906a20ec10d810725ce5182b69c29b073e425ab68c4d127b95b3e42088c5106a10141e69546ad9b0a24a554e6985125252af1c4612bc53b8e7718e68ad9720ec34b85372d395b2641a839d080a55b2b63c189030e5042b62c36f25c958a68a59628a3a7186481e56b7906a5adc8e956bb875e0eb4b5d56c38d9a1e8c99456c189a2366ab5fc6ad0bae479ca399498ad7b478484b56bb9076500ca7755a39ace568a7a5c5411e955ae65ed8e3aad6f030c09a909aad6b0a24a9c56b3907608bca3556b1a8ba38eaa67c8370d5a1e7ca674f7f906e1ab47bf54679076041ca3356afa8862de2b56cbdd1c755aa6b548836ad5720dc35485d90996386ab3ec5012cf93de64f38f7913c95aa68f38dd9099e1aa470d5569907a0a24ab456a78c46490432656a599e6375a9fec8370d5a20e47f385b31afe206428493fcad4716cc95b4e4d8512026c04e8f8f295555e640b95789cbf397c72656a1907618b434b929ead3f16a43da569d9076188c35490689ceb500ca635639a8063c6ab2fcb59107a58f4ac48b811706597c8b2554baa964f72921c7a30a2a1aac3a48e81248658e2ab1c4732ac639d2876d0ed1bb94f4e9e995faad37183c308884ead331a5c6ff56979c9e448ab4acb8f2b0d3bc61788ef0ad2758f4ac494a522ca4cec86c4e3989a21acc95e567f81f259fab0acc2d1876313c7fb8f2d1dc639a4b0a8e391dd63122a2fd16b28bd57ce7fe95f2ac9f2a3454a8e5d2c9d5a465e68bdea08331248205559951a445c86c956726ad58d6a4982d92c695406a8081df26114e9e6b58d65274d3fbe55b8ab91fde5562af5c3972bd558feb1f8a66a293299cad28a689e330e3478c55bb906a03ecadd54bd99ae333ca5e4e53907605e4a2b53bb99a633449dd513ba276394aa6dd4db1ca544f689d913c9caf536c89e4ee39dc6395a72fcee31cbd560eac191489ffb560c5dc5587ab062eda707ce0f2b0d455e8ab9586a9bb2b74a6e558594e65612ab0c81f08fa20e29e6d131279958beb178838aaf755ec41f53f982e24fe2a7dc27f29f554869379520aa6f54dc4205683ad06210aa23d4471085407680e883aabdb57b44214f439e8620f29e0d3c1107955feabf8834aa2b54544214ef59dea210a92fc17124bd53dea7b8840a9630e5ca58549b8a82526aa5fd4bf108151961179464a87b05aca1e51b9a95a46e2b23d64710754bb638e92ecab1713e4ac55175a2ea20ea71ac4d31c6959c6b389560a8bb517498a55519a1255426e5cdcb2ac13fd67fa8ffcac3f2ecc5e68bdf22d6587a76bc8390c6a144c3548ed6ac5f2a8c99f8dcb15b62b5ca6e962ead1f0ad415d9022ab1f563c623568d88ae41c2a63c0f9298d4d5e9ab8ffcad1701bc877562bac563112b44c7c3188d4bee9fb8bdf25f554f6a9e9020ad0f2b0488a5671ace2372ab42cd8721ed58d6b1a8f86ab4735a4ad14e6585e238aa88cd1191cc958a65e59628ad07115473690e6a8d720ec109946a9e1f2ed4787916aad032f347878bb2acff20ec109817920d9433e28590cea4ef115c93b5247a2b2491ab3ec751219959ee7a98e5ca9e330ac97e4ff5a23a3d447fa4f7f89963dfa7b7c57d1f5615fc2d48f6f29e159e67fb9040acef20e440e85150d6616cc8004defab2237bc813509da136218484e5469a8d25612ac4cb8d2b11591e29486ab2c8d59d613f92aaace359c45604f0fa8aa2ea2820cf2d1c723b8c8208e571e1e39a2815d3192055) (ReplayFast.packedGroup 6 0xe748738295084a3cbc742932d10525be4a7796312d19439e14a90e71e32150c1ce869911e60a54212964724aa41a4355925f107148867aa87a706d1439e21282fb21cd5be614a96f89d47210c31688291d455be6b7c8425076e488408a9092a44348848d596ff108614a482e871b0d321094b39966f0c825baab7fd6f907420e34696883d2dfe0454a01835f1d9638a41529408adff2f9c41e826117525bfc41c8f511546353c4e190bf225a455c91091ab2df20e54b1796fd151a2a645578ac5159a592c4218f6514aa2974921952d2bf6510c5ac8b611fd2561c8989137227640d48a18f1f2632309c1d98c45186e31fc62a94b92c7a3fec86c89d52ab63982b17d6f9074234b491088432cb6488442187210e3e475c38a8bbf107a09845d490352dfe2a8c41c8f511a9e270c85f912d22ae44c489b93192df2309c1d98c45072a30dc8d58c7f159a3d948af8a55151a297454c9243267e54b4b2595fb13aa44eca21955b2286398478f90d916c63fa45ac8ffb2c7a3154af94d279f0e06aa6a7d6f907425bfc41c8d2d1a9e20f28d5c38d2dfe20e47a88aa32df234b4a56922118fe210c21288291046209c5f38c55072a0e841dc83b707660ef4b3994bf188a309c08c811501fa5adc7148fa9159a28fc8c5905106d2396c4e1854319e6275418492c522ae4c6487c90bf23564c3c89891e92526372c89b8a9b267e537489d8d2706122ea461b87150fd22efc41e825d16b258bc9419391204e34943e787c12c45349e9ac8d27035206ac6aa81d5107a5bb412e8f87214e560423c954cadff1aac9108843084a59cca5f811521815bb6150829f21265bb41b456fd908618b4b7dc80d205134067c38d011bb55be68e2883cadef205c7d9510d82da4432b7ac57311be15b2b79c06b21dd5bc66eb8fa92219353e8c58d4f1bad5bbe42190570f621ebc92a947326255bb617e96b6a4ff1a6493f5425908618dca1256ebaa824f6ab74c11507f15b9e0af8ddaa1f3385c11790c09a234fc4b048bdaa5f72d847f48b7b2b0e44fc5e5958322a24bea860c6990a523b52692cddb1cd601241634dbda42e0de41b5509581fa4252b39ce0d1e6540ae2a0902a9f7b3834a5f502b8c461aac8e356b782325ada888ce070be2387aa2ec1e903ca376a921d293226b4bdcb224d2b98aa3fda883c17f220d4886212922121ce34ac1ce91350606490cac850e788ae0e74294869921ce41c441c92430d56438c7068f2ea1c7541c0bc90689a0301ac6805305a60a37626dbcdaf1b6e438a755c17108ee3aaaa7ac0fd29e9490e0be817f20b1542634a950921a14e2e0668ddaa79b2a549e8d3d12bf538262068e08a527398cb2292932b0938563558e149a4303347c18d21078d35260e88d48a4c7169493156479c1a3cbaac8c425265a5adc7975689ad123112910c39d052a488434c84251e5e38342948ed50d56497c41c56b78222375a6a4c0cd1f05353e025917eaab30e341b55619873a42028afc62d0d2a59ba814d075120241cab37d0d111be41e294ac697294b14dc868514196da45148a08b81170652945bc870726aa4a5479bcac129b959460648ddaadaf1ef447287b8ad9f5b3c4205665907a1ccc39883712cc95b7e2c080b4ad9f5b2442088392d9e5b7c20f88432dae20d4202888b0e365b4c0678c550e2a2efc5f3871f0e4210945b6863718fe4a145508a411cb6455c898965120ae20f45ac9569238a0a241d08529217e3cdc7318acd2cde59143558dcb152e2a6cafd8ab1205244e45b0964b227a2dd49aa8b791fd244fcac1915f22ca5864aac4f3785fe20e431b88350faa5b74109867f0ce6500c09b9051041a49b46ef93351e6e5314adc5651984e222c41a8405019e55fcb698c5517ce10945b6841f186e108c9428a411cb6455c89894ad0fda3dec8e2965107820f146a78d492d6e2d5c23293e52b222b345d49647151a2a6455791391cae42fc8a28e631e3e59148a593cd152a49ec9fb8c471556592c9aa8b79171e561c5e58bdf281a534c9f88bdb178e2eccb1e8b7516c257ec5608d9927155b5eb6b883ca7174c949c556b7853a20d4202888b2dba084c93681372d6e4f3c10656d7906a20e442196df083e20643ea96cf0c6e101406791c5295a41fc23483bf084a5b5c5df95790d9a1f3492156d7adbe20e4421841f10321f54b678637106a1014b6b882911165b4c8e283a128ba2b3421294ad019e41fc23483bf101a2a349988c5516da31fc9428aa116b2290472d915715322abc4e190bf1cc6591454a90292c964d54898913922762de489f8be7184e14a44ea966f0d564c647308dcb219257ec5b08fe916ea560c8af911122ca295486c85b3264a4e2c3dd561994aa04ec8f39618a8bb20d4202888b2dba084c9b09403026e51be936946ea84f210c4149426a2234d5c8b295891ffa2f2c8a8917927ee50349d6911118564fc4a2e916720562e045c1944b264a3ef2af2d40d20622f7a801d0032bc949c666e8cdb19be437a6cbcb8f2b055b3eb6796deaab3270c4ea95f5263240ce86c90332ab1457e6138c372b123ff45e5915122f2457ab67c8351076084c42080f9080a355cb6981371d7a56c470c4d57906a1014b6ec83504265b72a4bd497106d5b7e41c96df106e1f5c7ff56df907220dcb6f8d572d9e365ca8392710fae16cc8f396731b79)) (q (ReplayFast.packedGroup 6 0x380496290daa9cf20ec29494e6ae37041c2ed883aa8ff51fc84b563394a620dc41a8a3f209e58caae3c6a12b8d5c667858dd8ae2f1b3c3668330ae2b210c31388191d1d5c4e18e8bd2ac771744b1d5711ace257eab87cbdd27e154f680c953cac6b07440e9963505aa0b746ed4f8d907a103466d8cdd1f1944267468dd91d664422b86c1512e194b5e41f871b25ad5c3606a900e9ccf1014733570b907a436c8588e012cc53e9e6828fa6a3ef03f48fb8836a12b109484a54099076479c8824f61906e03f42128f60acf3033c7ca516f986e30b461d916f189e59e27edc3ad1fb53aa66eb8ea9269e50229d4c83f275242f2921d12d106e295452e9242a4f72a5499f8ab124f55c2670385b31fe55c1e28187890aa95c16296835eae0720d420280cf232a03f484e570184c20c6288cc6b30a5613449ee5671a17e44b452e9645152e444cb389118adcf31347fb96e69df3210407e84052da5444642188290e3641ca6f7cdef17a5409e42080fd08320ffc84955958832424a87ed18b2de14d5e5519356ab1f563c62252fb8f46142c3a4509da13a20d2a6ed4ad073a41faa5cc06527095bc682596f0abe721041ca841f213153c678e94f0adcf44ac8948e5ea52f01a4859536d94ce29a49b68835209e20dc94b96e6a82f50fc34c9416a6e7210c31b9372aab720d4a1f80cf20b53b3641e83712141599631b907aa9df541c3169626a977210c40b94baadf3541c87a565b86661e9c37b52e7906a088c9734f6182aa01247b053b19076500c93794d0aa9b101442055679032142432b56e1adc22102b05ca8d10722a8c7a8960aa23342fc8968a5d2c8a448c7a9964f151a445c88c956722293ef62a180991da9439e14a90e71f7a210caa6862d276252b41cf83a128421c84294965aa7633ef4421954d0c5a1a5487384252dfa1c7c39091d727623ef4421954d21ce5bf42a19338a76343449d896e8addf475c8af56ed9dba4702aa6cfbd10865534320863f21ce5bb4a56905710723d4454696ef138642fc896915715322a8c5578ac5226644e45ac913d107a40d4b7c85290d32574c46094ef072a30dc98c8c7f084a59947668817177e5bac5f389d518aa429c72c8acd1eca490cb258a552a5a4d54aad95fb228639845b090d91fd23fecac1963d184e57ca766d66521ce3ef4b7694ad20ae5534b7788431072190431f8f51151a270c85f912d22ae2a645518aaf158a44cc89c8b59227a20f481a96f90a521a64ae988c129de0e5461b931918fe109483b8c271d9a2ea462a90a7159a3d94b258a5526aa29748a192431e3e54b4afd8b611fd2561cb758be7297258f47fd90d91cc22754aad56659f7a210c87396ed295a415c41c8f51151a5bbc4e190bf225a455c54c8aa3155e2b14899913916b244f441e90352df214a434c95d3118253bc1ca8c37263231fc212871b2cca1c545f38ba9177e275472c92432a5a53749aa91431e3e31548538acd1eca57ec52a8b612ab63fa473090d91ff658f461395f2aa9b439c7de96ed295a415c41c8f51151a5bbc85f912d22ae2a645518aaf158a44cc89c8b59227a20f4b7c85290d32574c46094ef072a210c21291bb1a4a3ecc52a8817102a29745df92432a5a53749aa954d0ba6174499a90a720522b348f98c2710123b34afd8ba925f643f427d85612b294bee3528c55108617442e99335186e31fc8eb96eb0d962f9c97d8f8526b6409c3e080490f9e444477c554da1ce1a6421290a72cdd576eaed8ddca14f045484956eda38a20f2ac8ce070f7153be41e8fdd1e4e3d54677565b8e3e596c7b456efa1ce3ef4b7794ad20ae20e48c5839f2d6e23042129092addf3ef487396ef10725be4a77918b2b21588e6a48d009a4b1ab490255e3880208a4af15385819e4e12b7bc8431d1a5bda7ded4bf022204647398fbd08ae541c1ce90710c6e497c41c4d1b9a360f02a46ce8d291958ee3d890909f7b439c7de927f0d56497c41c54a58d3252927c1c5372375444670b9110a8bb20f480c945d1f0640e4066963a9bef118c6fb562f8d5618dc93f4d4f9f564fb2b39cedd20e553be17c94eeadff1e64aa08780a9073e3c8fc51ab871a0bec6de545d85920b3ca2e522bac6248aa6e5c6ab0c6a47ca69ad21706c1540694594a91bb948fe116923ea8bb5174a805255a542180a873c425052a439c92a8d3505fa5adc7995255a1ce0a54212932d1e5e04447145293a17e4a4a742cf6514a9439e873884311e620a47429255295a0a5429489c3217e44b48ab913118aa31fc42196f926323ef4a5f839f072a230408a80fd2d6e30dc56690c1147e27543559293261e2a8c54d8dcb22724cfca6e95fb2276510c41e9035228646ac81a8acd2632270c987884321821aac5518dcb2bf620e429486992ba62f9c63f90310e2a205c61394c120fe2a347a88e6121b22d8c7f495831d9a2ea4ac3914d27ee0e341b48f551e4e45649228c4d187a4eb4a068bdf2d0258f45ac8ffaa3570e341af836919f21a64ae98f551e4e40d48a1945517523c7c9628bbf1f7a43043558aa31072385c7b28a55147e2b341ca8c3711824c644e18be7052a5be47a891e9184e46ac546922716b212f4a419021059e4d6a8d5cbbf261e398486c8b6316f64bcc7fc928b275d3b3639c873706e250047665255a38a20f2742d0e7108620a414a92aaa1cf) (ReplayFast.packedGroup 6 0x17b47d64dfd907a1c0c37b82d11bfa5ca4aa28d8706e240846ee917b2cf949168da8fdeae3f2ecc5e6915127ee4564b8f9244aecf5d7c41e86e92ece210414492030faa5d9426694f71bfa12e441a5765a4061f4c41b87d50dd25d9c4208d5b1ab2357441d97652bcd480e266975f107a1ba4bb38841051236ec36687991bfa5ca420684b910695d9ebb3883b0f321b3441e97691aea36ec41e86e91082048420192030dee1c0c1688f390f1220fabb4c28910815d9e41e86e91082174c41a840d0bb220dc07e8d750d9a1e64908828921255d9641e84b92e9620d286dc83d107e098473890db1a0a01a48259388ae5320f437b87031bfa0b44b94575baa0e5d6a9dbc83d0dd252b48c096cd022a20d441b84cf276d5d8e40b942911de41eabb0d63d2d261c1c5c0575f9ab635749704ee58a1a3b943a4575da95a48ca971c2e725c55d6e21c907aad1701e4b45575982d63522978c843073a4bc2babd4872b1d5d563548f469d77558440e8ebb10714cb6420829926595d4e23d950e9a8b2104a7a90e710693a7e41b84d10fa63a7a69ecd3d1a8a0efaba8d6d328055d3ea1f81f71da93bee3e88efaae9b1c847e5574b851253d2a65d4cb1d655d2641e828928d93bee3d28efaae8f20f41448eccae8b1564ba1d54510793bce41e828f233d418e1c79062a533088c94c50e9906a032c0a8909ca843210c99a9420aa3b13dc283906aa0b3061c0c49058a5d342fc974530fa61e547441a568dad1a210a6cccf511b3220e2723c4571c8e210a905cdd90996482a8b7d43f0d2e3cf2707ce0f14ce455c72d8a41147e22345345671906e20d407f85dc9a5f14b40504e33906a12f47194e37907a551471b4d339a6634ba8d5c27f2355550eaa188409c933924b38548d9ab65232b88ce492e21527e377949eaac7558c4214fe582de3f92b98c6992e6151a6a34883eab8f571c41a563b8c7e58ea84ad09510815c36b868836a82f1a5ca0b555b8d32556a853d0a71081457e8af883a9a4b14a469254a5a94a20ea755ceab10854306860883aa52b4a5441d5699ad3220eaa7ad4f5108138261408e089de33bc4421567dacfa20fab69d6d310815ad6b5a8840ac2b58548b753a79ada4e9a78bc8431e2e43a2791cf2310853f6e1808fdaa21b0e84886524f852e493ab37d66f107539167228bd29b2320f41b8919ea85350a44214f5b9aba358c42188171eb5337e66f8cdb26d946d66728ce126d9434641d862d0d2e59baa6bd4d71081504601d9182ac6720fc12d833d216d48e63969238addb20a475996eca9af0a2441e55359d3654d27f2c07b1fc94aa61e392a92135589e6798cf92c4d372e0678413200d3cbe4208f2f110e420284fd09f10695cfeb9f8dcb10824f541cf94d7210133be2018cee9af3100c8404df7842e37dab9fcdcb2e7e372c4208d792c6620f26bccd790132372ca088545013602741ad83550faa1db486893ecae7f20dc41e8fa5908258ce1cf91c4a1a321041cf877327aa1344a6b883d2aee51fc7ec82571f5657248434dcb9af2026c04e93d529ae54da9f3c841080654da6bcc77d107635e49f394a4a05340a442153e790764f9c421863f0c8255026bcc83b0b9620dcb9c883b0ba235e49f38843108250443be876d0eea15141d0839f242e1b9caa093ed1dba41ac2b091f2a7cf20ec9f385cb106e546c41e53e790761df437386e927ce3b74a5253e790820e749f3883906b647e29f3c83b0efa15149f3877d0dce20ec2a28dcb23ad4f9e34c93e6accb599442154118efa504486888371076172c34c8eb6a5d34ba4b1950d1ae7243443228fa4a1a3504441d8fa50d2a15143be90d10ba213e4aa04fa59f4a15141aa877506b61df470094112a0e20f43738f691b1e5cfa7d2c6e90dce3e941dd91b5282220ec8eb8d910a8a363c700835b0eea0d54b9f883ca36b15143be9411236a20e441d835b294a3b74779574189f63da2b9fd47127d146d641d869927cd59ceb3988429f4b504441d877d0eea15143738fa5236a55047b4863f1186210a7d2ce01035250fc373941110761df41ad83550a8a3e9441e8e0109f64fa27d2d54123ae3dcc7d288431f5e11dc41c51b5a95a36448da84fb107d504604e809b2822412c4205411a82220dc9ea94d723615cf69a28f2eae7740a44215577908220f420190812a6e095cabb8fd6a823504441e8e0106b60d549f4c83f04c23d8aa08c8410136027482584fb0a065504a0884fb2a82378ca01825710795046373923d1c025ce41aa93d529ae50449f49080a82320dc2688de32806026c41e877306b60d549ea94d70fa650447eb825719de3eec0fa81fd0d9e421c41c90390df20b5c7c35739a7aa535c8d84d0f84a6343ab9bd43f0d3241bab9ac46504b259e2b99cf5d1bb95cc6a1f95aeae5f35b4b954e4597aa4a0c722572d8d8e1be43839086ae573eac6ee850b0ae54aa667692a8ae5355148415727907e09848c95725a6a23b52b91d3cf01360274a01904b2339542620693b29a5f09646978d36a8d301bc1a090ba9e1309ac7845243a48651a29d1c83b105218b49d19508ae43210408883af201137364208403073a46c275ac84310323ad297ec82928a93ce641e84031e714f8663f8e4b27c24bf2b35c84305f659aa6e1cdc31b9a1be2b8fcc4d187a4eb4a068f2917bd5c7687b85590aa6))) (q (q (ReplayFast.packedGroup 6 0x5eb626887d30bae479cbd5c79f0d96550437b57a98fa63ffa891d0bf22455e9e28a97a58f4615daa51d4a32bf55e8e0c7819520b55e8652e9644af3f0ecc622579d907e380c9ce4d0d9d86386c686579b88ca3522bcccddd0e1e3ce2aabd20d2aad3c367d58f0caf2f08ac118884caf2b20f41bc9474af2705ac10a906e99df33bc41e538d8a86088c9c6974eaf2320ec3568f46af1f210c8d08e789ae335c47c352eb85024baaabfcffb2afd342630490c2ad272abc56251199bf64462abfd57f2d2533f667e8d09066549562e59254ab3b52a4ace553585ce54d2bc6d4e12c79446e5468f51223556ae6b295aaa393574c8e48ddca6ef1e24281855aaf134f541409328ab57359cad5519fa33e2102675cf29107d436e34c93ed2e8a4b14841519f884a0a04a7a54f1a95a1f541e787bca2cf52b470383d10f6d41f6ab0847720f9391606a81511c895afe3cd88370d5a5b0cb6884d10dd21b9c28896bf1d3e376268ccd191a3a426abb1d763108536066c087009e2f210c23a8f16a19f1404867560b9eaa20f270fc4d30faa17d470f4f53a95a52ea88ac6ad2b45447688e8f5122295516aa2971c9fd3033c67652438e624e5aa3ed56128f9555641a80cf2aa9469641a8413234a20d29d4c83f1d364ea28e0d1c110820e7c1d09402a4035a7c1e450a5a89a42928e0c83d23820a2442051a5a34a466474d80392401533e41b84d1299d5d06700932ea817502c41b54a58faa4262975c40325d55e2e41e838300764642ab8d7452ae1573e41e83832b9d4cce1309010a11720fc17391fea38307fca07883c9f97349441b51879d1a5d8a867c5790ea2433aa74d4e910793a261c68368a79700e49e5552d9a064aa28cbc83d281f503c420556b818255aab23c7d51e5d38261409495106e10947049647106943b6a5390ec9eef37ec826c6ad0a825b426d9d5410f321bda6d8cdb11b6619327c1c1151f0620ea7a1c83d081a0a047a14d8b9b3615bc6c58ddca7471cac396883b23ae4e8ab3cc83f08d209849ae557faa5658f2bb0cb752c7a5d845c1578585024922b77d6ef1075593eb27883f0e365e1441b883b0a8220a4a83883d2afe0de41aa8dbb1f0659e4826905d1ac25baab3cc40302da05bc73f88352cf2033c7d495bb1e6555feb27883f0e3620f42019785106e05b40b78e7f112205c441d85411052541cabf816f1eee412cbc288371076593c41f879f1052150438d9197107a100c0b6816f1cfe3ddc6eb8257210e412cbc2883b0a8220a441b964f107e439c3cf950723e61a94357871b02e21db43c3952d100a487474487cf0e021b3c7148fd6aa5b20a4a83973aa32f5ce43c0557f906a4cc407e80cf1d3255fc3c496791f52377c01991972a5a42c469d90f32ab6461c8f582251bb6055c8db8fcb2dee3a348e08079211604d4099906325824ccc1ab835b066559e641a950704ae5dbcb3c4f77ac9e20fc3c4883d080605b40b78e7f2c9e20fcbc288371076439c7bb90b121062ea45ac8acd1ea2295470791310a8220a49898aa3226e395c85f978b2c964d545b68b79227e3c7c08c879f2a0e1c6c613817118fe1e04b9f92cb1076150441f871b10521e7c3c08c550dce45ec5ac8acd2f16592c9aa91f30d4a1abc9898ba914aa20f4a52869929da5d047b492431f163e6ca1a95fb101220142b08bbf16c248742ad8fe916ea2e0c25d85e50bc2561cb1e935b147e29a45e58bb3229a448c7a98bdf178e582c8aa8bdb22ca38ec8b393ad22d253c2826d1f310761a647e58f689eef1c6c41d8541105255140188f76ac9f20f4201816d02de39fc41d854110520984b27871b1d9a0dc4aa2904d107a05b40b78e7f2e6a467c7d4504d906a41349e08f76a09b20f41b8816d02de39fc201946d08ca09848259363032203348264f778f12417434c8f772dd5593e232883d04c2100cbc2883702da05bc73f883b0a8220a4a83964f23e6385c766946d06e2436c6758ce72f12404c1df80d51a3e3b12b27c83d02da05bc73f88352e6a36447d4552d906a10340a890f2adcf30f48ad96e6a487490ca96964f26ee2a8abc5ca551c1e490c54d9341267e2a5c9bbd31326ed5e260c8819326b95e160b6816f2f095e1e12b9678af0b20f441d88292a0e44142e58835081a150482f943f0bb639fc8f295fd906a103482580cf2bf95e0e9ea95411d955e063d3879f06c953aea75883ea04b1e8c70a50c784ae431aa08d41110693676085828f258143968728d9d20495dfe2a0879f1b355df642082892c315dee4208115297d463e178918eaef305ac7d85777a92e20e2bbad26d28ad5dce82591c4aee34be47d29216ac3321042019618aedf11a42328457107e1c6cb9d576d906e13143048e7cad3f1f34b4f4e45906e403c4338ec4ab3b4a2cace936ca5df05e497753eb8c6e4faa6f3c21d21a941868308de71c895dae70b86a91d795d9682592b0a4070a24b74567da2fa3b2a925c2892495361e20c842310995ca614a8f18aadf375c825956ea76f054406581309bfb385c3599088aecf37ec28a908eaebf1c8c3cc86cd0dd220f4baf976710821e041448829107637f441b93b71082100c41e53b7a14e13349084dfd899e1ba43cc86cd0fa61c0c37b975f0e465d9c3c08829107620f44208289102e100c7168dfd107a0a249db4dfdaaf238bca998daf1bfa) (ReplayFast.packedGroup 6 0x591497b8e4eacd3392cb3458059d8e5d8ab59c0f92d6551ee232947ab007134c7614f478d323d1a7bfc8370bb23dfa7f1d3510d323f8a822d04525416006699933eafff448cb0d54718a6251c2bfecaa12c355af6420840d2d795dde41d85411ed53cee42694931e75501e1e388a307854a9641c8aa31ea22aac79b53d196b220f4b4a95871fbe2dd48da952f16c258949e857e3ac625412a66c79f2999533e2a094cea12321041ce8289281d393e72796452b0a5214b4b524ba9662974ac2939714825a5abeace632c4a290482797d5147d44ce899924aa9b739746999139267e536a6dacdb5106d3966a598e58ab0f2e44ac34ffd97223ff2ac1cb912b0544fe5c78ffca887510c89f54c3a8862dea9aad355227d57ee56195fa9c1f383c54c57f19c1e2a6a898ce0f2261455e8ab8a989a67455c54d4e5da2ae44c2987d30f1cb939869878e609cc74c3c54b50bfa17e398a896d0bf2259393e7278e62a23b47f4aac51c98a824722724ce49223934c66988d32a79f4f3c4204dafa95a36ba718ce31108149fe2e8927ea30f461c42157cdaf9a21029ebd3d710755eae6b197aaa41751cc905562fac5e20eaa09c8292825407e80f883aa6ff1ec49bf5043a08621028f7c52b23dd4dbe14a936eadcb5b944205249a4922102bcac29b2f2939e673c8842af275e4c41d4d0799c2341aa8ec53b2a3959e64069678a18f09f48635785af0a2102a82d50510855d2eba588409c9b393442054d9a9b2210a964c72125915d6ea56975aae9f150cba74d239b3643b2b17c53327254f3e08a9180af534cd475a524ba272492aa10c21b2841536eb2594daa497492ca6d54b39c9e44b2b49c83915463d44b49548d8c46357c2e885a1291949d632d90cea7f3097480c53b788264edaaa6c46908ae3c8ab0cc7f30fee5864aa6933527f2546c41e53f9906e4584bf3883caa9b553499b951b10794cde41b85d7266d407e2eb901ea66f20dc3568e9ea96358f4ac48fdf236a3fd2aa6c8412c325534b5d94b1051220f2a58c83b020e425ab37c4152b01586641a87eb0fea1c8438f82ff2c3259bca58871b05fe4cdc805883ca96305e404e8de32806026c1d294b127f249d441c94b32f524f3c3d986cf1fae20f2bd4c837247a5ea29e7c7d5244a4f3c420533790820e74b0c93372c5e20d42e488371c1a59bc0bc8f3d042e348c1c7838b05fe210495a97f0a66f58bcb3796190fd61fd43fb82ff10824cdc0c6838f0716530c84880d1073a52c422b925f256a3cd441c97e31a463cf4952940707c60f1a99bc2ff0e365864b37962f10820e3c1c58de322fa0d840bc839d24be4ad441c97e3266e348c79e8fff254a35546c396e8a98716bc2d894c3106d58be390871f106a475c3f9962f1072497c420566f906a1fdc3f987210e3e20ec8eb86992cdd586699a883d0e3e210441a82890e425864a8d883cac3320dc91e961924be1f54bbb5357ab0259062359640a22f445c9ab57fb96da2dd49f152a785f64a9a6d7c3951b5e3ab29e0c8c12782412a718c40d1c6136be6d79578a6ff16bc9bf57f98fce1f949ec57f78b96176c9188834a94320dc3e994a11c4e37729c3c07108b64e1abfac83d107e09841788fa6a70f05f49c35381874e4e029abd03326ad4f0641e826127815fce12b8d369d0f0a2474354b999ae333cb1894b8a74b20fc19e93a4afe3361c9529098a5535fb495456a9906e1f4cb5457ef9d8620d2ab7d1e12add5fb669f83c0afd705c493a57e99c2e08bc8f95633907e0b9cb1957e790820e74b66522d99c6336c10a8f8700d605ac81c5375a9224dd2736c8431cda48b2bf2c83b23ce5a62bf1c11502425f86bd48836afbf210420f94f4afbb0e3480657dba382150c76a4f179e2e210a83cd07911c241a2821c40501fa410a6c0cd810ded5f6641d852926255f5e1b6883cafab4a1441b53e3a7c658f2b45c1d306825a2a8b2c5db208538ae66a8ccf1ce238aab9ed73d10815e3e66c8cd119aa210c7c7978eab1358f4ac4952b22c95c9e41f83832e4d488e12b83c0a13f0a8c152909e9b6b36d49118ddcafa720ec7b290e7106d5b4629d850f2da14b2631e92c8a9fb2074a7e4f63907e01a47b157d188d2115479150d588c608941b990d4a49303f492457cfa3825562be6d04b2461509e4218ea31202509abe5ce8d108549fe31f86ad24fd5f269ea82952d855f1e420828926193f2e8738fcaaf8b338466d883f06e24cbabe1c65f03ae20e2be0cbd30ebe2f5278bc3a91e2d5b2620280cf03523804a7456e7a75a5b9a755c4571d555ef6bde96c8a5df4bbc41d57bf898a430abd2c4d12f495ef68bd8f8aaf7703f42028f7aaf73549c6ed563b907a00ec2068379051234ea8f7c6b323dd422641d8edd281150860838f2a9c63478484951ef89a21e7c8f75397906e294c82797a0a49749ecb2550299082045433886730cda385c34b8843101a40a438f87210e360bfc92595bf08064e5c3558f7b24d612e441c907d1c6250848448e072c75422641c816b03ae42229ebc21327ad4bee3a892faac3b587441b551d8e5a5472ae8c63f1d9e574441d4d19906a032468c81ae9a0f336c6718d06af6f3b7469252e9a5d23982722ce45106d5ed6a569561086e3c8abd9c6930d3a213abd8c6cd0fa6486abd7c4031081450e1ba8d34a27f44fc8a1952b16f1)) (q (ReplayFast.packedGroup 6 0x5222b05c83f101a5bf433f8695258a20fc2818dc92c16603aa0fc39f2fae4b449a282952c2620fc1d0940320963abc99188371e824b147ac966b26720e7463f839530220e34a0f8e17045608c444b89d51ae63d5c88f9613107e0e7c1d094032fae4b449a29323106e1344b09883f1d5e0e7c1d094032fae4b449a28f2b01664b14a1f82953022412c7ac9323106e3d046aa941f1c2e08ac1188897071a59ac1ca839d18fe4ce44ea94ad1ae63d5c6f68d2726125d0c76084fb107a3e1c1b68ddf1e9e3b0c6ec8e070b664a6c37a8ed31bf6423c237941d1e654c267c3883d106e42bc81084d326123b0c237845d1c0e16cc8e7938b035535ce41b84d125713d5e529924b296634cc41b904f1e5602cc4e19319224258949a0913122722b3cb25913b1aaa50fc7a08c37175220fc7ab8fab14a6492ca598d33106e413c79580b313864c648909625268244c489c8acf2c9644ec6aa943f0c1213146b984bb218640f42818f0d22e216cc5468c5521262f9c5c08aa31ea24f5cc0584172c36436451f94432c9a2d8c78f94c31ff25a54b1e914d17662f345ef940d1c0a587c5ac8e229eaf4d6c6ee8f5729125d0c2958b59215e4d542698f1f1d8616cc5518c27155620f481a8be716b22b3c5d48f5127ae538c51f8b611fea530c7fd96952c7a45345d9968127ee3c847118a8d05824d64810541f873e0e84a0197d725a24d147814d73a87e02cc995c4bb1d814c8e11790e71e053abebbd8837073e0e84a0182951d965f5c968904b268a584c41f98111d5e172c795909326461e241cf83a128060a54765852b107a5f5c968904b1eb259acb09883f267260440b58217041e4cac41f82c91ae6349ca0f532ba10e09746934eaf906e13440b5966b2c2620fca56839f0742500cbeb92d1268a412c14a8ecb0f1220dc7a09453107a3d646ef93393022588c7a78eaf107a412c1cf934526564eec15e8f329d5f3a7429594892b9637b46939401210e3b0491382cd059613eca248dd91f0e085c94d8d0d0ee65e5c8ee846f2aad4c8e9a9883c9ae70b347c384211ae611bc22e81ab019a0ed46ed93231d5d4d4e99582bd2775349e1de83b926b2349abebd613107e0a541cf83a128065f5c765878907420a541cf94032fae5564714911d1c0260449a9943f042a3b04ba19083215e0af47995353ac2620fc1cf83a128060a54beb911d1d9605acb358f2b26a63f2c1cf83a128060a54beb911d23b620dc7a091a31e56172c7138ecb02d608341189613107e52b41ce94a11c0259ac99c83953022199c6df91c9245a0e7c1d09403052a55647148031107948b691683b9216152860d08ea31e555f5e0b58e01258a02bc1c68295073e0e84a0197d706be14ac9f69613107e5224a50822f2cd64ce41ca94ad1f861f4c41b4fc3ab2206845468f511c024b14057838d052a0e7c1d094032fae0d7c29593ed0afe15f42bd9613107e52244e19319294208bc41b904f13aa294c70b966b26720e7463f8395295a2ea4a1f81ef042607c40cb8ec11e8228fc567974316b25c4488b8b611ff64f8c5d98fc31752294c41b904f2e2252cc9258d33224258949a0967b1e6e2d84a6191171ff6561c898913922764d5478f8bcd22a220fc7ac90af26b6134c5ef8ec3257216cc6ee8aa31b92548c71188170fbe45ac6138bbf17b645548b48e3b18aa3c74b344fc3a09601ec7e18fab09a24ae2ac8c57f0afa08bc41b82310456385c962883f2b224d1c9a295cb00f63724a918fc3101207547a68df328b220f2ac8c83726a63cac6928dbf301d3f0e41f8dc91f86548c4049561103220547ae9591211d5f5ea5089d5296608bc529924b1a6620dc82780af13864c648909625268244c489c82310456385c9628e012cd6584c41f8295073e0e84a019339073a31fc1ca8c37175260441c6835323fa38a45f38e9d1e823d6476084bb2e865f5c9ad883d16b242bc81a8377227a134c76192b91c0e16cc5518aab1ea24a949aa8f1f1e76380441f880d26b206846e495751e553cee546961b2d0e2d84a619695229a3cec10981f1147e2b3c88b8e231ff24f8c5d9968117be50347028c271e413cee79d84171e65590e14a84171e653cee79d884d292622041da846f2c8552860578295071a0e7c1d09403258a3804b359613107e4ce41ca94ad2e6e52849628e0128065cdc760883d2e860a5417e91fd1c523aa475c820d215e20dc35685cb09a63d040cb8d0ca9430d7c29594890aaa43349298eb920de20dc9a3934500f65284a9195611032065c84654a19f56528441b88d10fa63f62866c29506be20fc99c90e720a220dc692927f0c825baa6dfcdc90fc2548ea918dbf219960561338d3d0671584eb099431074253ec41e5613b02250c4b0993451ef9604e14a84252dd16046201883cb01f20dc35685cb2b95588e70b86ad1d7159ae42184772cd53d6608f8f58a90b06149df4d79872a10741408d78a72b4e54b1a883c9ae3210c0b895049f27074c7c98d70ab6320ec83695b11e05551e1ca9546aab71a6441a84052ab54256a569094ab0b5d0c76051258f6a5a7c89250bfa17e5914ac2948522454d3e9a7821523b551769939556aeb300dc8e8522da45a085441e8de72eb25174735825d23a200dcb11580da1b24db4b0d580bacf6538cafd8f512ff9464e1ba9192b013275498c9120b00f) (q (ReplayFast.packedGroup 6 0x464ab64f6990821e2429b8f4b0e3250f47b45295908620a438d8f4aaadb0a1c8d04d29880a210c1ce97e31a5255b2957c841073a4aba8c6c2ff0f0220a417d8842a347210441e80fd234620a48488842a34720f48d187890a6e134c2b186ab20aa20e4a13840d051246348d3929523ca462c7c751a3907e0b9c8d14ef3907a09847798e66a34720fc8d18371107955f639688191d663a34abe56c7873a5b1c9df4d7b9af615628d1d1a31eda20a48fa883ea3471aac41c5199907e098422a90b8a16f025c9654f6d907a21047b6840d01fe20fc13090b72332468c06793e91ec6068482580330261468e6e5883e9edb4a5407c853723823db48d156f7959e47045664eab9d56210aa84d509107943ae41a8dd723c24b9abf1d7e31085491641e840d051255a4ab84e619cc243645ac883d2bc24914711570188ca5c02a7fc6ad26d13f8e6ad8d5d1fc5367e6e48d9f1bb94b3e4e193191cb147363649717239a4b3a78dcf1b29fe497c41c54ff823e20ec08588351c1a046441b86a91e3653fc41a839d107620dc35488e1105243aca838f46a1d7115c875565d90722a8c7a8965ca90f521c793858b2b1d4f367a893ccafdf2aacb6ccf5129c55b9e5e5914d17be4fdca0696e69d6f2a34c054f1b823e20ec7068f1b108620a408c8eb7106d3c6e08f883b02161a6441a54bba95a52ea76fd031177e2f1aa29d0b9273a42f470092c50d2e15427b8c84119aa334408197cca1d320d420290e89f130bac7c44e37880a38dabbbc8292eed464e8c9883e9c6f042c9855699907618b4b4c5111a222546c41e57f5907a20fc22a83712fe959c6b388e369f174b141b88f8a9dd32d8c7fd5671ace23ba42ef550da47e3c0ab9ec11510754446888973d2a1934d614483791a695cf6b9e883b1ee20ea40b88839106e1f4c26894531cd220f2b9ecf71106e1f4c6f284d122225cf4a83818b031a061476f940322fa20e446b8f1b0b665b64bf7573d906e1f4c2688f7107525cf47b883a92dee605411582311c2e358441b87d309a25eac7b896592db24f5441e88351d86381c2d98ed31bf6423c1d482fb254e3544bbe844f2cdd5cf641c85b30d663b0c41e96cd106944462398f70b02b20dc2688f7107523794c0a8dfb222259649ea92a700f65cf49a283d71da63b446fe819920d9605641b87d309a23dc41d49709302a1acc76188352dee5b62c0ac8371ee23fcc87d83d905f660547b883a9106e5f2441e84032101605619687a72cb24f54a7c883ca2230ea4b7b56d9acb24f54b6c57cf880a55b2770c8191dc13dc641b87d31aba1b2c92f8f70adef379441e82892c720474a075229907618b4a1c54df85da537a69ed3191cc15c6e90b92f89c1b383408d88352e3620da691c4d11a464da27a3cf47107533b641a840519d9442e41a80fd081a3a62a72d4e5107941466cb952b2b054bd629491bb106e1ab469291f7106939ae41e8ddb1cd65d629cbd0bf272e2902bacc3792eb147566eb91d52cc7031c803524b94a6492aac3d6952b0e54aea958b749fd320d41098fe8a76720f42018f39276636ecb314e679bae412c73353f9907a0b249fc58118faa4202bebc1070426083294bc07b05da4a5a757c295071a3abc8e097d7299220f2bebd66b1d5e470414a883f26725f5c41a975d020e604406795b525ea05ac92f8213041a416c67685292e86414417c82fd221634f441a92e7015a55bc0da90389a7b34f475791c1052a20fc97a925f2fae20d4c08816b020e084c10680cf20b633b482882fd05f206d4ab79361107934f681c8e010aa219ac3339072a2170a54c0897d7106a3abc92f816b020e4704109820d2cd6033c82d8ced20a20bf417c97430a5256d499c838d08d2442c0d481b5036e06e47c38e01015a55bc1338d3d0aa2377c197866b0cce48a4b7b5051ae86084c0b591c12b6a59ac06793392eba0e3482897cf06be02c48888469221606dc0dc98151f0d44460b591112852199c7608e01207251241339604a5eb6044beb8835020e59acbae8eaf238220fc14a93392b6a4d641c68295107a503c1d0839d1d46424c1af92f51c513abebeb8835020e3abc1098f2a9d5f5f5c41a8107013a026cbe6508d80f211bc0ed908cafaf6044beb8f7d2fae3abc8fe811d280609a47eb883cabcb4fdc9799247177e57949d64eaf9d5e105c86696129d5f0a54c0897d72101433623c82310842418ab09c38d052a47f41af911d2c2620fc86695b52cd605ac75798112fae604c41b92d123fa5f5c1348fd710794b469a28de125a23804ac881ef041e065c0cd819f1dda20f4a2c8e8d0a6a443aa2cc07b28b211bcb84908d103251dc1f294069ddb0a548405591a68a4b447008de1071a0a548fe835f223a20fcada816b30264d1c837852b27da5224840857f1c2e0a5441f95b5267205ac41b87d5083a572cac88dc912023a3440488051bf2132c77650cda19a0de441e50cdb0225f5c14a8099223a3df2757d66b2c2647041c68eaf23fa4332757d8111efa5f5e1cf83a128060a54beb92d12c2620fc9a28eaf264620dca0f8f41258a59ac99c839d2c1605acb219613107e0e7c1d094032fae4b449a2904b1d5e4c8c14a966b073a4ce47ac88371e82507c35685cb2c1605ac6f694491f0e07c42688d0cac87603c6b9837d06de46f410a82312072590ca494d738a52) (ReplayFast.packedGroup 6 0x36b29d7c843101a1c5440b8f23295a4712bfdd51b10795a96a018ecaafdf2a8cbf788389e3309fc8e08f18a487398c97b9624acf30e74a074d7ba17e2a8c41c8d7b21ad550e41e827f059e5d62816c9d51c9e4c64a8c94b3a96660049979285147e398c9524d75af4654c46ba902d214320f4420828906e20b9c2948e6f0c46471c421918104c247147d290a10806550c1d0974319d2375c67996791d6a490c7b1502daa3620f26bac529107a5e8c6ba94551072210c316884115462d64a988697238e56644ea931909a2131c26694b32382295452e8acd1daa434cc0394db104634cc99f964b26aa40b46ba88432a6220f442097a32b320dc414482e706d218b48e391810646205ca60883d10820a241b891c51f4a428477783a119d25a92816cbbf16b22db4a8b883d10820a244ea94b314ba601cacc837123822b347948843230231fc62a8be7186e309c7128261238a3e948508f39080633bc4e183a119d23f748168dd719e659e4bfd89c32242545ca598a5d300e210c3168c7f186e17449d78a3f250a589455594e316c241445ba914b25e64fdc5c19661248e1c349d6940d17be2f2cac38bab266a5954783907ea75f270ca8b8c7f108630dc7318aab29c62d848288b75275e4bcc99a96551706598483f870d1e0d5fee41a8a41250a398cafa8e491fea2aac5b08ffb2ff641447fe914b2e3e2f2ca5b54f1a9e2424a6bad51b107935166a28840af475e8c421951b10795e8e34b95310c5a14dc414868d107a5e8c2698d750bde3b1440c97af1e22045c68e862d2f46509c41f883d105254c434b8f110a6e1a3408b8d7509a617bc762837105ce098483e834123825ebc8db94d70f3e51b484394c92ab23a6c18f83212192035482991cd2866387c41a87012afa1744ac595409a3b482468e876f1d6621046d48da30512484c95b92cc9a3b5994a5691c49d8b18b4a1388290d2e3c4429b868d107246dc41c94d7107e0b9c41e8371022e5ebc130946d20fa0cec19f8e9b01aa3f847628d1d237e21047d88d8703e63fb2bd1d51b107941f677781a52171434636591d69d9b08bc8e0820c9f3753acafa532fac4a4a92a98cd770c5a188c41c95072a61435e55596d8a32358f47fe51a9850a46a26a0c83d06e2098486d919928da3504842554585e220f41b8826108aa5e2caa29190a1b7098422a8d04a0ab2d84710526590722d64a8b95872db22d826bdd3191cc55fd61ce883d08060a24bfa57efac4a5fba7c1c8291f0559eeb12967a9afb35f46bd4d45884a3512b8fcbab2db22d8471097612e3d4ebe5d58b6116ea3884b8f93e329624a2c7fa4e21a986561a852d05d2051389642084032a8535de2f98a5522622754a598a5d300e5fc489c86ab30022a8c41c85632632237c35286af18aa21046bb8be71c2e1a5c269883d16b20a24201951b227a210c63f8e250ce6208c8e28fa5159a52b41d083952c965c6c61b935513864484852928501fa414c8cf974b2c4a5d045b68aab2ae6545c130979f1752309c78f8e21177e4ebc93294e316c22dd49798b832baa1bcc40987c729e1429641e840305122f9c52a8697106a42944e189d529662974c039319147e398c5558835072a30dc41e840305122d64bf891310d2e140c82a957321ce574c86d878f22f60974130979f16da2ea461395171e3e4cec6b78d6d0d921c1c7ae8f851c7e435c3a6952ea14b20fc173837104c25d241b494012ae20e3cb8e8e0125a6117c852932e9c4b35dc41e951b1086210420186ab1072159c2b188df0be6385c34b84d325ea389482997410a063e6c06796fd101a491438f825d1d9a470486896ef1aea4614ad48e8d2e8a41f4bd18d129d9b1a5c6bb884111be158c26985f30ace389470b86ab10724bd482997411d9a20f2710c843102e5302a97cbbf275e54bc710533b9386275499d959d29c657d47fa8b612afe561c5d98bcd22a252dea5b95e8ab9f3b34acc883eae8320f42018289107e0dc4bc582612e925d04ab84ecd85124be4ada90549c4b385c3558839108220f4a8d884308060a2446f8697106a38948e0962f20ba40a441f82e706e20984ba48ecd2802573c67495712e3a38cc70084f908d238f49978e8d0146035483e8cf71a5d40a642193352df93896420883d2a363894421884105123e6cb7e871f20525bba712d599107d429606a90a4abe31c84b7e56c79d1a415a6bbc83d1aee210cb6393d51b995c7e41f8bab2e3d35de41e96c70a6e159c91c85630eea35dc746882910824f5429b869729da1b9ca8d95f12e7620fc234837126ba428470080ad2e895b1e41e85f32d8e210c41485371082406c26986ab1072158c712883f234620d48c684cd1e020b9c94a4f019082100c130828906e2500478093bb22c6412c8e25295907e20d470b918d0cde1abc42188290d2e4a543968eb31d1a378c75285a11d2a381c7628403107e098441a92c50f1a1e147ba90dd28023d8c73f5295880620fc130853705120dc48d990a128024a549a6518d8806098442188290a6e1a5c9d182892e760dc48d990a1280259e41739295815a5c72b63c6ab1072389441f82eb2d8e20a48fa56c79c4a20fc3558839107a210429b901b2d8d405642083a9202938963c491a3106a14dc2b185690ace4154712883d252a14dc3c4918d0d5620e423b8f6910522104848950b1b9a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x592c8a08b6120aa3c7c5ba8bcb2a56309c7b5cc37177e4fdca69963d2ae63f749ad96e6ac5f58bc41f8f29177e2eac5668b59138644b472e8f150c5a1a5cb4d8841107a0a241b8852920be295452e91351a6644e472b8f6b3002592c9aa8f1f22962a8c41c931921a6385c8dd8be708060984ba48f391a824294a8d8c5518fe5d8441f8f29177e2eac5ac912d1cba295452e91351a6644e472b93551e3e452c70b837105ce18b45f388412f5e2db44ea90d716c241545ba8bcb17be5034702966927e24c54b1e93e929c15d8651f89d521ae2d8482a8bcb17be5034702966927e24c54bb08425071a0ae41608fe12a695d865b68b752ec252c49458f9aa14b210441f85290d2e3ca45df8bab16b244b472e8a5514ba44d469991391cae6004b2593551e3e452c55188391c2e18b48dd8be7106a290494297af22462db4bf78b6120aa2f2c5ef940d1c0a4294201883f05125512852cc7f2bea5d8498a93f118aa59a29f4c06f27d158be56686971e2a14a47b589c3225a18b4a738a5514ba44d4a6d8b593002592c9aa8aa31072210497a93190a0620f4b4d8be7177e100cb17883514824a140679123230a5fbc5b094c320a254ac852884105124aba852cc7f2dfa3154ac28ba913aa3fd47fd93e322f22ecca068bc71c0a59a49f88bdb17aa4d6c3978d82ab0b5d1c3989584ac5f3c54316962f107a546c85250d7a25a297489a91212486435abd7c83f04c20a24bd78e451ec2404c84a947c9ec30b9c1c68f611c8a3ee292ac5a924a948869108d9a9e2b210ca8d883cad3714dc34b88412d363c5442188290c5a3c44a139531107e52fc9d1905d2e76202c403883d080609848428e010f3e3bec8cd8289276655c490e85611d2648e4aa054bf9e2a210c31694272d3652fc70084ff106a18b434b8f112a6220a43cf97c4a10b11a49a657c5907e20f413094d706e24d34be29085236650cc3ba8e92a97f3c544218835297e18b4a13883f107a098441486971e22385c4208f830a6e0b9c74892c520fa3e548d24e918aa25d0cba34f95907a098420288432e8e5d243b481231d365cec8d98f95077e3a447798cf51a2952fe78a8843105214dc34b8f6aa0370dc414487692e153c56a8d883cad372104b4d88430c5a3e0cbc2883cad372104b4d90e7107e109429b8f15105218b480d94bf1f1220e278ad69b1082439c41f9431073a0bac78a932d2c6152fe31188410a6e406ca5f569b906a210407e94bea93b4a2ca54949ca2f32efc8bc4cfd80f233f490657c1871a09fca645179a2f244fc5e5552b977e453c8a58bcb1e522ea482a513fa27e54ac7fe4fb79f6e5f04b4d56e7a8863f1478f96e6a9a730dc5df8bb322f22f1ca0693ad29a6491ca20d3f1188a311c5ed87cd07d24e42b4dd69b2881577e14295dea1b72db473057af84fe00e4167837104c25ebc15955df8076104c12b95de9a8315e427f9570aa8b20f41b88261210e3644a3682e708aa55146a090db2332422c2bc90532e1a0ceca198e351a960b8c720804eae2f5c5cb2d536596c62dd49f157c395725f0c55b54e599ca338ca7255739aca359c71f4d6f9ada35bc71f55cf99b63374a724f31872a4712777c3231ddd3f165ac9054a087210420f8395208544d689a90bea93b52749b6566d826a59b26a2c84105023512a78d4f1236142ae41e803b07060984bc588a9215535f62368446af47471c80a54c19086205ca604fcd8066412aaf8c375242e0a54aac5059a1ca37727c4c4771f124164799502dab122eca6bac7d5084a1c02766c1851d995feebfd88431aea20fc81687210c5a203441e86972a6221042978289238e460483f88131d6a2a8c6a28b6d2be2209c4118fcd1ab2357c9d78bbf18fe31542818ba92f462f9c61b8e250806270c6be89d5263213447e2855f1e624b3c52a8f272b9e55cc9b2980722424704bed825d0f1e52cc9218acd184e2aac9f785e52ce14fbe4e1912d1cba34cc89c8b59300244f49aa8f1f2a2e275498c8aa3107220d451f93ef1af649947fa933b16c22f2c7fd8d6f22a238fcaf2502d8a5240b4bfd8843107a1a5ca98862d10820a248e391811aea20fc4068eb50a065e8c7128f331afa1f5426688d3266a5314966859f2d4d40b661386972a625fec421862d1082471c41e8d75107e4ebcbd18e25138644b472e82891e661f542818d7d08062a8c41c8d4516da2efc63f8c5517522f9c5ac8c37205a4a1406789d52632133446984d1259e2954b2291211a6660049979243227244f4a8b93551e3e58a4896928513aa4b3cb228d3310863bec72e88390d2e18b414491c7230220fc9d7880d18fe140c5d48be7186e36b47528f851ac61c7c814907f2b3e208c40991c12fb62b342f185e50c9a15649638da1290e5754a97562994824614724935b1fba58a2816c6972a625fec421862d1082471c41e8d75107e4ebcbd18e25138644b472e82891e661f542818d7d154620e46a28b6d23022efc4068c7f18aa2ea45f38b59106a28fc85f8d33300244e489e89d5205a546498c84cd09a2545c9aa8a551e3e36b47c2914b27ee3a9438f959f23822b346bd93d116c22f2c5ba8bdf2962503470e5629a0aa58a2acfc289107e140cada959f2b9d3a9641c880d0c5a140c34b8dd923ae16847528ed521f25de673d8e072ef136b631685a30c9a36b486892632576) (ReplayFast.packedGroup 6 0x42be92c9778ac6b44a472f4f2d9e5a4d3e8ae93ad1dd630da810d3f31fee30ac94e51b9985646e2824cb5926a950b68a78bc727ee44dcbbcd159281a449ca9d915b9dc631348ad526ba2964b6692c948da7ee50347f1d1592a76406e8938c4d1cbe456e7fb91289e3b2f6c78e4e4b9c96456a814ce4b187d4eb69d6915aa3734eb461f5645979a2f828a7cbcb229d44de5e58be09cbb397489b51399cba44e2898d1312271449e63f9126a25731fc895512998fe44a26e7cc81224d57466409128a0d7380483557179052210aaedd5db1071348e6918836a73f4e7cb8b4cfd99fa20e29d7d3af266148ae9158842ad8f5b1c4215805b00a210a831c47920c55d56baa883aa6674ccc41f4e379c6e2102a5dc39d297548e62989238aeb35d6441e57ab9ac25eaa975c39525d5444e7319112aeef5ddc41d51a985de46a283cd079107542368468838a8e31c74a3856b3ad6620ea94bc16f252d4c2e98588409af335e4420530f9cc64c3a86ac40b21a95476319951c9cc742fc7314d639ac6356cae85203872a107c9014d819b02373c6ee57a78d5614a4bd34e599cb25912798cf1f22995e36bc68bb2afcb3bdcbf253a58a821aac8f95487a94a1bdabd3c4c70af65e9ababd7570b0a521a998c84126620e5442093a51e6246e4a28883ca74b4e9441f850310823cc48dc9029101a4cc4a568115073a470446083a10a52406c41e82892b6a3b2c9138fe306ee5d0ca468839045e4b6441c85031fc6489c34b880d0c5a1c8438f933524d65de4a1652d9af6a4b64824838f0f4e20e4420883d05124e9441f97fb205220349988f312dfa5ed496c8673204205ac8ee934ea0933ccc824902102d60d7cb1a8e291f6204f4857501b90823cc48e093a5107e140c34b8115106a033c41e82892b6a084c9a1534fac6a4832a46c80d291a5ea27dfc6f91b863efa8dcd331108240a431693a5107e0e74a1353a5a66221049d291b91e6247041cf9163269d46e64208f31238246e4814901b107252349988841073a1a54a56882926e61cb4395937923ae4faa8dcd59910794e964208f3123824e94acc883ca74b0b9c80d9029266221041ce97fb1e624e94757883d0c5a509c4608695295a04548dc872d0e5648548eb926306e220f413094d70ed21dd49098f0ca37320f4130879f0a6e20a446091b905120dc468291ff26ba484c79c8cef1bb63804ae48deb21d13c36a008f392b1a3c32874cfab2ae14e9679891c1108220e49d2959910794e96814901b291a4cc4420839d295a20a490a9372aabf470473755678b561f0479a501ba036210479891c12b3220f280dcf312036559c41a8099298d559e79888352036086c814862d2ace509c4148841266252b408a88392e2a2064234955f073e4e948e088c121d249c486f8e9b273a0ef49af904b24da495a80dd01b107220d479891c1298d406e34b90290c5a559ca139331295a20a442085292e2a20649b984692abe230441e82612035559e420839d266140a69988841073a210a8afc6f911f21bf2bb9d1c12e51576e5518e4919be46d494594a92bb542e641f8259233a0c7485c53db8e364f6a9dad5c91bb935de200845f070e379a90ac72d1052550429b862d0e5a1cac75992151aee174c9da5331a38a20f2901c40324055a6e201883ca0c708dc8314f319e625a6c420883d266220a497c809701265dca998c83d266253acb4d5331a6623cc48af85d30ba220f4420902905123732998d69b266220f2920d2412acd3cc641e884110860e748e2569b90825a6c798883cad37270c896969b108220f4144962f238e20fc4ea92cf226a34cc98c8f152e823d9452a912124864d0472e9139159a592c89d82e70a520dc47948bab18aa208c4138c3717ce1a5c5df8403238a546c1308c7f1a82500486b969b107a471c41f951b0d56428286bc8391546435c8c28c272dcd4616622948707625c72ba0c9c3225a5a6c420883d051258bc8e3883f13aa4b3c89a8d332632290473193411cba44e4566964b2276546441a840d250a14a478a8f29175631544118827186e2f9c34b8bbf2a36098463f8c271a825d04b4d883d238e20fca8d86ab21415d06bf796e7188a311ca4383e92e81471e78a962f2d3620f456691c7230a3d9452a8b591a8a2db44e1912d14ba44d4c00964b2a2e536c9aa8aa310724c6462a97fb17ce2efca8d8c7f13aa435c5b0905116ea54ac7b591c51082100c41c85291a8a20342818823051218b434b82e706e239bcba382612b0a0da479c974519d25374bda87a72ee63d3403d8cf90f9e4834ae48e7b0b4655d27b5cba920aa2f2c61393f71ed6534cae7963ca30b2b344e1912d238e290485f98012c96536cb4d8841107a3c546a2883501fa10349428b6d101a140c62a8be70d2e2efca8d80cf18fe2d648c2951926aa545cbf78b6120a22dd4a959621051253d4211840d204e5ad441c82e706e239bcac28d9106d25ed4bb9838b00f633e490690d5292558865d490551796309c7b551c79e2a20f4294880d108218b434b881925921aac76a91c723ae471438f94dca38f270c8968e5d148242fc69991392d36210441e8f151a8a2b34294862d0d56471c41a840d2d6a4a14964881926322db4406850318aa2f9c34b8bbf2a36033ca6e8c7f230a1c7c4ea97e51cc629545ac958526825884b888e571752)) (q (ReplayFast.packedGroup 6 0x20d48f7883d08060a2498590810fa620dc41c816b277250bc9a28de100f620dc26897ab21f6376484cce172889445ea068c27229a4fcc8aa8f2ca8bb20eca2e810704261014b6995b11c2e445c202883b020e5b4c1ca930b21320a74a30926d01360f5cab75117a3a607e49a5883ca8bb315441d8be7184e270c8968a8d22ae4e5c567913324f6592c82493d717523c7c9da8b6d152a294c41b8835147e413c891980b2d5e3f14a2e809b013a412c4ea84d12632445c5b18b7527c62eccbc8883d051250bc9f35791986e1f4c8f7883915463d4441e979108060a248b5947f24be59147ec9441281a40c4a9d914d27ee406aa2ed3d7175244b45469157272e49ec567964b152a294c51f9123106e20d4827980b1f8a2db4b578c5517ce309c89990491e3e4ed4a2e8c3723de20e4b2e8b6316ea4f8c5d9925f288240c438a88170d9a4534b48921516b24fdca068c45188e3cb43e693f326ce45aa8e9c83b106e1f4c10981071c863caca30950710723cfc6ef91ef103216cc74691d31aad51066138bbf22f2453c5e3940d27ee5234a208f2ca8bb20dc41d83950fa620f4201828926164204a3f811f082a106c268945d23de20d2a2ec83902d611eca178ecb27ce0ddc1b6807b292651729b3cb6d2bc24bec71f53d7a7ae2102803cb5916da294c8038836a7af20ec41e93d726ce20dcb9182892a6e4ed441d883d27ae4d9cb918289252e20dc3e984d12f5605ac130840308ca0b9c1b894c928023a7408f9345209646a468d831d2c4634daa9bc40301360274b9f904b2a6e53348d4562380de5c0274ec52b106e4ee474e96232b7a5114a79572382d6098420184652b320b9c1448371013602748259363281e346c063934503ea5c8c6838d30a6cf47bc41c53d7906a4f5c6e551d3a3a648da993c2f505ee4d12b9bce172e6d58ce29486ad2f494816414853727723b749024ecf85ce557abd2c50b0af25e92711d3191c4534f641c8f5115462a344e18d3d21b1401e71192691cc13bce5b68b752cbd456e08e934528064a5a814d0291c96456abc8cb591c455576aae8836aa235ae47f153b5908220fc9da95072a2220f4bc88841107e09841b88f631de55e469da97910c8218fc8039541106e20d42e587d3299d401e41f883d04c20dc47b190071de62102803c83f107a5e4441b883510823d94144837123823b2a779c46506e25cd47795791908220f441d93b52a0e5e448038e42a3ab4ae47d65791907a20ec8038837106a20f4201883f04c24ed4a8384652f2247543e9959927723b3c1b8828928da4044b1994c91f0e0c7c1909327211e1344aeb52019b5e4802767c63d1dc23b3abc8c837106a20f441d93b5107218f4bc893b91d9e4d9c7705791ab3220fa770c6cb1dc1390e41d82131c853b8674687d31dc14ed69da883d108220d441f846504c25cd41b88f631de53e9e8109128a76b4ed47d391c10a5a20dc34c97909f4f4ed441d883d1082401e41f8371013a026c130846508060a248259007018e39c47d355ebadb257aa796cc27185640a494e8ff722523cb472f53b5907e20f49da8841106e4c74421839d1b9620d434c826108064e04732853725e2210c1ce975510725454b4182f71e365b82732c2891cc94c76978883aa7af20d4201846526c252f482553b5a76a2102b08d3f32e1e4a0cb0891689ec720fc1798f62a76b20f441f8837276a372cb9a87d327ae20fc6e58465235a4c74b9a8371252e3bca9ebc465106e20ec9eb8107042652f441c94612bfa5dac2d998031b394ed641e93b5106a20fc41b9599105234929dac837107a4ed43e98835107605ac201883f04c2119414483711bee4044a64838f063e0c8426891ef28da3e6488c531d906e1f4ca5684031072206435485b31dc24c7491b86cb1c1a172c8f391d31bc23f348795119a11e4c9caeb51d5907620fc94b91d4a76b20dc41c93b51079598e1478e7f2096598a8f7c8370b661f4c26886b31d854d9e201883f106e0e549b39007018e47bc1478e7f29be49b40349119216547be1ca8403106e1f4ca3f84d10d6614ac8f7879f1f76552c8ec53b5880620fc1308465051251b41b890870fa65664a6490130f4e37ac26886b30a5647bc99e93b4a3ab100c1ca936723aa4d141479096a7af119441d816b297a4f5a8e9c8370992474ab0ad15d2c2957ae5508aab1072538caf5980aa72f44b49cb508da9c242349f24d05afe24cfa857cbbf1e5242ba98fc25f263d41868948e5ea037457480d9127188a311c72f83e920c244a2947c211251d42be8a590ae9e1b5ae48aa8fe2a59b1e7c29592cca36720f46e6828910815bf62278de6ab2b21041fe9594a08354ec6268ff7229a4fcc9fb8c2b1c9630ec82053eba7d642fa982d2e1260944fe08a9014add31064b744fc79f8e44fa9bccfc720a13bbe777933126f21c44b7e951b10795bf642188292df942be9fb90aea0c341848104eefa6623bbc9bc8723107e20a431691b3107a09841c188412976100c144938900da4d72bbcd14d2d224554bbc515ba24e456a90ad14d2d225232b56d14f22d24554b568fe2a7d74bdcbd04e59978e55ccb034e4f9c9e4bdc72c4eef90865fd4420501ba2ba406a9d7d04b23894de69bc93af2a3620f29d7d3af10794de69bc9331107e0dd4173836900e23bba9bcc841051220f273bce7724b5) (ReplayFast.packedGroup 6 0x5afc8b457a5906e4f5c29486ad2fb65e943d195a3276a40c45b68a8d13864e5c54a912d22ae49ec95288391ea22a8c555931913aa4ba4b4396af227244ec824937909a231545298c370fa65afc7938be716b2446c41b87d32fb61e8c26886cd0df24f5c77d85290d5a48d42be8841276a0a245b68a8d13864e5c54a912d22ae49ec95288391ea22a8c555931913aa4ba4b4396af227244ec82493792242208c4798dd3295a52ac9a84dd3902e1c5483f9579100a374a890c8370fa61e8c26886cd0df214a4b5f8be70d5a568cbd28f27102e30dc81889d518aa210461391212d9a52b46d79533245d446e41a8a3f209e475488d8d6f26ca57846138fc7176a4852890cb6d13864e5c54a8aab26324ba4b438b5916c22dd45299121106e2b347b2965f14823f1c8038bb52ef15f6e42093b527ae2db454689c3272e2a54896915724f64a9441c8f5115462aac98c89d525d25a1cb579139227641249bc88370d5a14a42688a53177e5f6c41a8a3f209e1a642e58f652ba6446c5b193651f8e45e493f88291d9e2ea45d98bc72d7949fe5df8b6d2d5e4d947e38b6322f2210441b8f650b961ab4268927f1a4a1904b878ecf17522ecc5e396bd97ce315441b91170fa636ac7c257db96da20e47a88a8d13864e5c54a8aa315564c644ea92e92d0e4ed49eb97db2f8e2b3486c936510820e546e58ba917663bac613912d22ae49ec95296af1f8e20dc7b28a41227244ec824937909a231543e993371c6e23cc320970f22d32d648038be722d138de067942f10820e5441b97c71eca103441c847b05121ab42948e371cd25af47d48e7d2b6e01ec7da8f932aad5f6e41b87d3186e21049da93d705122db454689c3272e2a54896915724f64a9441c8f5115462aac98c89d525d25a1cb579139227641249bc86ad0a52134462a8a53184e5f6c61393d71df64cdc41b87d3186e21049da828916da2a344e19397152a44b48ab927b254a20e47a88aa315564c644ea92e92d0e5abc89c913b20924de452991210d5a14a42688c5523d623cc320970f16b22f9c5b0952b16ea4fdcb44965f2c7a2b345c18d6f0cce470433a8d8d1eaa3b2ab44cc27177e14a48bc940d2a7645748938ee322523fdc626929d188a311cb448c2b07d21f243e587cd27223eb47d593f30f2e2f1cbd98bb321ee5e1c5d451eb984e4f5c77d9337186e2efc42093b505122db454689c3272e2a54896915724f64a9441c8f5115462aac98c89d525d25a1cb579139227641249bc88370d5a134462a91eb26ca4364566816b2562470410995ef29ee041cbeb823104565b7441488230cfa2f9c7678ecb1cfa2ea41bb836d1f6e3f147e9926aadbb470420182891a4a5b74afe8d4d1bc25c3c76551eba7ae3bec61b8bbf16da2a344e19397152a44b48ab927b254a20e47a88aa315564c644ea92e92d0e5abc89c913b20924de441b86ad0a52315442093b51f8e47ac414882317ce3bccb168ecf22ed3bce6138837159a3d1c5208bbf186e2db454689c3272e2a54896915724f64a945518aab10723d44a7196af227244ec8249379276a294c41b91231a7a2d8c7798fc722f240148a79021188a311cb448bc70f921f347bc90daa3d72db454689c3272e2a54896915724f64a9441c8f5115462aac98c89d525d25a1cb578fc7276a4f5c0678c37227244ec8249379106e1ab429484d118aa210469292f523d6428cad38ced08ca5dbc5d48be7176658b2bedc835147e413c34c85cb2ba6446cbed8b6326ca56d47e391cb1e4e40145f397ab24095e1eba1974699db100c82d80332e8633b414497871f52346468181af0352376c7008ded04ba3eac1df8f9f1a855ffe41a8a3f209e5ffab7fc5370f125bfa878d0f11fa14d469eb883710824ed4a568e6927b21f8c3e98dcb0e2a4dfc3d786cd26a213443d196c32f4a1be496a949e9fa31b343e984d10a521e8c97d86f92a663f446ea8fab1bba5eccb425565a2f22ecc5e39020aab74f642ed8835080a033c82f91eb2ab633b40198fa92aca340c6ed8d3904ba0bf4afe959a9be34d945d950dba1b62ed2802cbbf22f2453ca46558fad125d5cac790050f1e1c243ca8df0a083558423b8fb29e1b2f1c78650298ac2475295cc8370fa64ae2b87c71b2dd54f8641d811f013a3c0a9ebd3d7108145a68b59645281a45a4818914d27e64f828b4cbbf2a5645a49fb970f185640a2730cb59107a39848b59645208250346228c472a760fa49c88fdf229a4fcc89793f72c294f869fb93e0a0835914a06942d296a4102810d3f7281a54ec8ae948d224e31146238e5f07d21f34894939120414f5e9eb84051076084c083979128ba5b4cad88e1723a60d7404d809d2ec958b68a78c27178e591488b948d17a62f54941962ca8832d8c5ba93e3176651029ebc8372f221f4c9da945d0f1244b45469157272e2b3c899927b2c9641249eb8ba91e3e20ec54a8a53106a28fc82793b92246602c268852b2f5647bca4488392cba535c92f92dd1fb24ae4706923d1c2e3c0c6f0809d2096465a96ecb6316da2dd49f18c550fa61344bd5879f0a563f1461b87890e3638fc5ac95e12d624dfc36688171bb2457c27d851125ba496ab58cbb322d659146138bbf2a5645a4b5896ad22aa3d1479692831e395e46a2e883b072a5e4408392b1053a0a6c1ae9460af230e54a2e883b106e))) (q (q (ReplayFast.packedGroup 6 0x41545b08c551e1e20dca098f649e1f2b3c721965d147e3fec711963d176a3c3cb489116a3bf5d5c8ef8fdcaea3580c8f79750ad63415461b8d652ae65784b584d3d986e2ea441f8c271fba4d6c786cbbf176645e47865751aea23ebc42096031a7a504c5468acf154620e441b904f14a66024b2e89d5107a2efc5d489c3225a2a348ab939724f62b3cb259133152a2aac7a894e328863c7c5b18e21229e530c420925f1f5e0a5441f87890a56522498c8c5502d630dc41b904f184e294cb008a3f1ff24f8c5d99179178e4554a888c27175244b45469157272e49ecb259133152a2aac7a894e328863c7c8a791551082497c41f87890a56522462a816b186e20dc9a38f1b023a47f4679839f2096500c87f8e0100c64fb47a2857b1fc65ae47c287d32dd533ce42091fd023a20dc9a38c27175244b45469157272e49ecb259133152a2aac7a894e328863c7c8a7915508063ebc92f8295107e522462a816b186e431c840934528061f5487f8e0100c64fb47a2857b1fc65ae4b758f84aa234d2c799943f041e085c21084172ba659347939510add713447ec5601820e084c9a55751ac0647bc5f389c3225a2a348ab939724f63ebc420883f2c0634f4a098acf2c9644cc5df8837209e2ea454a8a5310722a8c7a8980902d6497c55594e32cba510c5b18f1f298638848a789d526323154ab2883d27c6100c7fc8a3f1ee2041cba88e42a82720dc2e591c11d5e20e440c85b30c6e1aa4a0990e5052a0e341af91fd1e8258048c0883c9a7b3ebc42096032fa620fabd2d35b2f49580e4208faf106a580c41b8d3d1c725baab01c395083a0a5479756eb9f5e210441f8835080a34f4b7581072eba355c067821320b6580c2958cf3103218dc41482951f660e7484b4cf3906e33cc3c485b310321acc9198295256d580e7d7975d020e20dc2d9881925921acc14a8f412c060a5441b85b30c6e3abc8e097731efe4ff499c867d1db5580eb018213020e05ac795946b19d2026c0de81bf03823954ab75603ac0648dcae08ce901365f3295bc835080a033c82d9743289e20dc7a09093256e1eecb0196cf2b4a48dc6ee83b9207a541c6db855f2d9133ce1098107019e05ac7958e1919d206ec0d88cf32f99580e41b86192c055bae7d78841052a20dc69e883b0b6620fc96496eb1c1a5f82b75cf411efe4f5a69ec841106a101469e883b0426033c083905b10723cac6748faf01365f3269ec83910823ebc7578d3d10525bac7d78841107220dc5668f7724be20fc69e96eb18aa20a438d89d50c8218fcb7f4f77a9765fdc88256eb9a7a21047d796eb295a0e741cf88391d5e20fc38d8829071a20dc356852b0f1220f47a593371eee1b9c37496ed2ce63b74234955aadd73ebc41c883710823abc69e883f0e3620a435697f727b2190431f96ea9a7b20e442088351f5e34f47d7884110723abc52089d526322f9c4208feb073a3154974883f20622ea456695ea9a7b20ec08382131e56026c04e97cca5d32ea454689c310723d44551883f10823ebc7578acd25d240d441e4feb906e1ab42948839106a20fc4208faf2fee3fac9198ed5287e34f4a9297cf02e25fe469f92772a524c1c7fb8f869a7b2ea44e1883913aa290498c8aa3106a3ebc9198acd107e210462a8d3d206257aa69ecbe71ea22ea441f8a8d24be34f27fbd2c51f193fae7d78841052a2f9c5d48a8d138620e47a889d514824c64551883f2c324ce438a96f718aa34f69749035107957ae5f395eaadff2ea441f90312bd65bfc5f355eb984e2a344e19397152a44b48ab927b254a44e489d8837106a2a8c5558a531482448caf594431e3e2d6482a914d1a7a2d847fd93e317665a447d7883d206a20e47a88c37291a311462387cb0f9a3fac7fb55d9900a5762bffca532ffe20da8b4c9c322d1388e4e189d51c45573613083710e725732ac7d58f1e4d3fde8a68c37148220d46138a53106e3fecb1e8bb3242a5a446228c471fee1f2c1f395ff22d560264e19808a35b11948d656ad9fc65ab4b5c95e1151a4a0cad697c330194b66b4a92d8a53b54acab24ff7984e30dca06953b1c0a45748938e5f22523fdc94e8c2b204233ac9f9544ba6b64b62be1d7c328964e42974d12d22ae4e5c93d964b22662a5455594e328864ba486c8b632986414461b8bbf184e294c41b8e21229e5594b1e8ff919be46d493e926927225e92ab2cc37177e309cab24faf9f5e4ed4421883b02f254144204d899b125b44bd65279a4f241628b4c9d526324ba27d7d3b5106e3ebc2e585db23e220d27d7cfff1f5d47c642088432a0a47c495757db9cd221027ffc8370fa63ffa7d7d3b51072210c23b817108ae0bec7d753d7906e3b849eb53b5a76a20f29ebd3372d514ed641b87d310824ed49eb82892fb6100c96497e12d56479c2ed930b1dc15e967ee92d89da34f648fd9056afb720e4420925f107a20dc9eb97db0f463b446fd97a522d220d47b28841051220e40b5884108060e54985908103f643ea8b4cb6d151a270c9cb8a95225a455c93d92a510723d445518aab2632275497496872d5e4ed4bed93d72f4a5f1c56690d926ca3f1c420840d051220dc2688c55184e0e547758dcb17522ecc8b488f3286e38da8b4c8371eca290456689c3263214a45b69397152a2aac4ea92e92d0e5abc896915724f644e489d904926f2) (ReplayFast.packedGroup 6 0xa2420190a7022a2d644e1912d151a44e48ab8a3f217e49ec89e9747106a3e9c5b68c55103230dc98c8acf257a3c0c7fd964b13aa385c11781371b8a311462393552a2e4c945508a672bea40ccb0b87cb1e3e3f14a2092cd17cd56765ac912d151a44e48ab8a3f217e49ec89e8a951e865d1c41a8fa716da315441e8d91073a52b41448403259230dc613826104ba5e7c5d4959d107a09845d48f432e8e3644bcf8b59138644b4546913922ae28fc85f927b227a20d47d38b6d18aa0e841cf839d0512100c61b8c27022a500c85392132b2a108c7fd852910521a645f38ecb2ba60db41bb829f1fde2e048a28f1f2f4e2efc4ea8edb2a2e5a548a7948d24b259349ad822d041e4b2ca37559d90762b347b2852910521aac31b86992c9629545f3908b20d2574c9aa95172246484c8eb8f1f2f4e1b2c5df8efd1f0a452ca4692592d2a41546b7959d30155e9e6d797a69ff73d0c41e82890806429c08a8ba916b2270c8968a8d2272455c51f90bf24f644f4ba388351f4e2db462a9319159e4af4781964b13aa546411781371b8a4d54a8b93251542299cafa90331e3e2d8482a8ffb27c65ac4a9591789b230a2420191b0ae8f210441e883f06e20984b728f4308060a24ba49747210e3644ba188351ece0a246c88835107e09841b88403210e5d1cba497f508ca5b9440c8ce7295a412c6749291051220fc1b8901310523b2a809c28908065b94825811924260e841cf883f06e20984232883b27c2385c1739013299253eca6a8cfb1bd65634adc5291afb24a44294863726e61a64a45970b0ed2557a948d6e52096100c41f826108ca4f8411a822d20264a440668ebc99cf51b441f4f6790723d9c8258ce919ce380c99988392dca412c701852902323c94201883f06e2098423282e7217a404cbc0971d1bd6033406a85791f560efca1986c91a3e47a47b2905d26f642b432097831ae93d9ea36883ea3d320e4117816b23d14cce4148eca9c0720ec11793e09d7b0f841df52dba5b63eaa9d4c06927514b068e28395108151b6144840306e251b2b72c83f04c25b9295ec841238a0e8414484031f4a20ec853811528061f547818e17045e4af441c56b5ad6a21041d080fd2e963e9441d92c10426500c09f8ebca5832104144883b2c02500c960926ca52320fc23292911c064cca95ec7a31b5e3ab436692bd258616c42668ec729fa3d9c740933308ca20fa864c52921915e9e3d186cd0e2a5e9ca4e56578af6595a864c6ab219134f65df9258a117045470690c0a93b3a04a7e4edba25a2a348ab8a3f217e49ec79b9319261d56b65ea92832b5a4d6c39a91951db6360aa86c83b25225432742d12d217e4fac7428a409b335674b2e560d86e258327d3c8412ef65f4aa16cc27229e4fdc5e3942d2c8a50347d35325951a28fc85f8a95106a4c3c7289324a523085c948573d90525e14b9e8840a64b538c9928a8d3016538c6cc949ca8d320fc173846528d2422c6ed5179977e2ea45d98bc7184e45e48aa8c371a7a573cb56501d8c6e4072a63d1c1298d4e26546963d27c653949b6965cac4f574c6ee4f63978e573cb0350bd907e1194037834105ce42f2b3fd67f1075364641f8d911ec5492692482951081350e42082811b993f9641e8413019e098423283711b9636447f283bf1a86589c82554298e2a50a27f2c83d1b9636447f2904a9ec720fc13083711b963d8c82557bf8af61824bdf55cd8e6e573276cc8390c6e20dc41c86a91db144e68ab9138a8db20f4232826128da4e2468d96489db750fc34c909a9f4f54ec6228c4722ba0fa43e6912727223e9c7714d5f9abe18ec76d56e586e23d8a761c83710721acc2d98ec3098a48da716c5cb1c1a3c0a7a1cf431c5a2104b72839f07423ebca7d883cadcb3ebc4208e2d1e8650c4b729403018e4d8c41e56e59f5e5f0441e4eff8a163bfa7a1c8411c5a3ebc41d8529106e3d0c421839d2dca20d434c975510823d0c6b857559072540cbaa56e5ae6a210c1ce96e51ee2042c9154f43908238b441b8f65106a3ebc14a8405019e20ec232883d1e8636441308dcb06e2412c1df82f300d25c04aa8941729de589c94f8e2a9c5b210471692f110823ebc7168fff10755f3e1ce88352f9e549469f8405019e115c0bc8107042654b2787d1e124613ffe41b8843073a5fdc6b88fff107138b641e8faf1c5a3c3a975c39525d6047414a838d23fa0d7c86394029e1f3c3c8f796029e1f3c3c41c925f10813c3e42088372c063d94787809d0136412c7d782952dee5d44abb883f206220e47a88a8d272e2a545518aab29c644b48ab927b254a2ea441b904f14a66024b2e8b631c422d647fd93e317665a44420904b227244eca218f1f1f5e2f9c62a9233222e28fc711557786b60d54abb4e239c4645aa787c8411e1e497c41c4f0f975244b45469157272e49ec89c8a95254a44ec5ac93551e3e3ebc41e903515462aac41b96031eca20e40b58f512ea220fc8188c37209e21046138a531e1e1e243cd852b291260248b4968720aa2d848a68c5528262b3c721965d147e3fec711963d176a45acb4896b922aa3f8c793933d2e6e574aa09c83728263d92787cba9225a2a348ab939724f644e454a92a522762d649aa8f1f1f5e20f481a8aa3155620dcb018f65107205ac7a8883f2ea240c4827884114a62f9cc0491692d0e)) (q (ReplayFast.packedGroup 6 0x2ea482a8b61233e2db45ba80fd0806484cbdd91c526ca3e9c5209139227a4d54a619051250a546c62a9747186e4c6461386cd102e1c5497d95791b5e576471f90f12c7a29544ea8bb31cc154ae5df952b2aca58f4ab997a4ace744b454691571b225a4c7a1883910824a9441e96b5298e2b34b258f5115463a1454a8aab29c62d641448fe5175241545b0919f16da2dd4bdd974b238a4d9407e84031f4e3a645209139227a4d54a6190510a52033c886951b18aa5d1c61b87890e363d2cb2786e90dce59cc76e95ad297641048a695bb1e86309c4e1835706b6546467e962b27123c32addd5bb1c52412c03d8f97241a59b40cb909aa6cb20f49528d91107221041448fe51752270c8968a8d22ae3644b498f4310722104952883d2d6a531c566964b1ea22a8c7428a951556538c5ac905524922db44148be701fa100c7d38e99148244e489e935516c2530c82892852a363154ba38c37184e5464b2e936517664a744148be710463bec29487a30d9a205c38a903125f648547ee958f0d4a56aa7d3cf432e8e3e9c5b68b591b2220e47a892a5107a5ad4a638acd15462a347428a951556538c5b08b75225a44e48ab9693227a592c9aa951726f239d47b28a55186e309cae9980927c5574e5ac8b6110761a6429495d31df6210414484032a3631548e294ad1ee61e243c88be723be40127b9c83b0d3214a47b995d31ae6434c793970f17ce401273acf43107a4a94b5a85292e8e1a64ae98fa716da3bec4208d911072443414484032a3631545ac912d151a44e48ab9693227a3d445518c37184e20a48e288231f4a5eec73a8be723be2b347428f652c962a5452a93552a2e2aaca718b6126f22dd4802980927c54a9641e88411e86546c62a8b59225a2a3489c91571b225a4c89e88391ea22a8cba38c37106a28fc7d390bf16da2a549528aab26aa545cb988fc71e86364441c8841022a20d441e93491e4a5d1c1178f030a52574c8ed8217041e0a2420190a7084610643ea91c5295a05acb988fa716da2d644e1912d151a455cb498a3f217e2a549529517227244f49aa951b18aa30dc98c8c272b6a524cb268d730e363d2c793908d0dd21b9c6cb96731dba5edcae69041297629545d48bbf2d2a452c92c91551fc65ae45e38bb32c7a2dd45b089d52bb53f1e41d8acd1eca14a434c94e314aa3dcc5b0937922462dd49f18fc72e922f9ca1657498f12434cb87542daba60a242018c27285a2ecc5d4974928da57347ee90af295a50a2a16cc27285a2efc36688170e2a40c497d8f272ef14f8e546963d27c653946b78d98a1a720ec29486412e9a434ab98cf432e8e20d47d38b6d16b236448968a8d22ae5a4c51f90bf152a4a94a8b9139227a4d545518aab107a210414484032a36315441c8f51186e309c8e29731295a54048e294ad10722104b9882890806546c62a90a7269208bc08a87d50832108c8ed8f03041e085c29488292ba6524aa80c83b159a3d942948efb1052208ca718a552ba62f9c5b0937922462dd48ef900526ca58f49c4965d1ade37a4a8050059f8e401440b871520623c8c90a95cd22ed477e14491df1e4e5d5cbcf910319dd524e5f3883902d60a2461b95b52c9a3b3c7658d7317520db4793908d1e3e524cb4a8fb1229a381ca468e2f1a7936466c89747107a3d0c420951b08060a2496480fd2d6a3dec82b52c9a59220f4420828908063d0ca8d8d912e8e4d2441d86ab0c6e3b42964c83d10820a247a1951b1b222064ba392c9106a5f6408a93cf20ae3ecc95e8f031ac65c3cacc534990824d248e24d919b222102ae2d5c5107536467a1883d2e8e36441ce94ad0512100c40c8c3726322d6461389c3225a2a3489c915718aa567406792852e96409cb5a919f0faa14a441486ab10462db4bd38be713aa43245df8e4f152a49ec89e96171b221f54bd38bbf219220a45f38b6d0c6e1aac294842301fa033c1d0839f073a52b414484032806531c109867d0cd63b3c7658aa127962ea41b6837715563fbc79b91412a2e3c7c84f8819259230dc93195d32d2a48dc9ad914f0b564b6284fd09f2d9d585e566964b26aa545cb0b8ba91e3e442c3558efb0a524b2434c95d3218217948eb90f70d9615fc2be8efd2e665b5a885ca412216546475b8b6120aa54ac5ba95652c7a55cc793944aab3b31547a1883d2e8e36441ce94ad0512100c9648c3716b244b4546913922ae20d451f8fa7217e2db493d913d2b3a422cace8b59138644b4546913922ae28fc85f927b227a3d0cba388351f4e2db462a883d1b220e841cf839d295a0a242018819259230dc98c8c27022a500c85392132b2a56d4211930f05120e7c1d094032b6a100c08a9213295a2064232837105ce3ce4acc94c928024b94a6a8cfb2b1a4ccc410882524c2513ca868ddd1bea0cfc2d583191e6a380496d93eca61f2ea495e85291df620a431b88230d3219f4bd38d7317ce3b2cae98bbf06da0ddc7938fef24c6451478f930f1bde559c7c2530fa296523492c96952a2e3cdc4ea930ea11720ec566852910521aac31b86992c962f9c84590692ba64d54a8b92130ba617448eb97a7266a1b2c5df8eb51dfa57347c28ba91e3e452c96c85792b85585e232826106e20b9c1df83692c2e3f5296ccc271e4e38fc96c5263970638fc77e92630d961bb43798fcf1bb14af65d48f43107a) (q (ReplayFast.packedGroup 6 0x539e41d862d29cd58d6893914f2c695416825940ea1c720f44208403073a0a04871947f2a0a419c420839d08ae3b9c181883d0806431c9a28f7ca0cf20ec29b86991052419a871c8412a0a438c41a883d10820a041ce94aaa1c75a846c857fd907a5ff48718dccaffb5ff49ac91ef10714d6692f8840affb5ff441e93591b995ff641a883d10820e74bfe8dcb107d5ff641b8841073a5ff441e961902fe05f40bc81711cfe20ec41c8d91292a5b2ab0cc83510820e7441e8dcb1082541441a80cf2ffa58646c8535990820a2441e5619ac321e2441e884108060e74281935927ea5ef2871c83d05122102b82c841107a103407e9212ae334ee4b8c53c7a81a54ec8a75729a8fe389a688c4bb1a215c6642091112e31393642091112921362641b86a90fa63622bfec83d2ffa515441f8e4d1a8a20dcb948e4d0d32172c41e97fd10824f1c14482fb071a5c1435690e32a095ca6420883d106a103441b8e4d278e0a2417d97fd071a5c14b9486ad218e54141ce97e32fee033ca83810b19d256dc82d4e4d90824f1c41e97fd2e520a2417d883b1c9a05e404d809d288e3e3c23b883923de0454b7495eca78f20f4bfe9455107e4f1c78c8d45106e3d94420839d107a210414497fd20124f1c41a925128aa20fc6a287ef1c12591c92f8ed8a78f2104bfe9729107a4f1ca2a883b0136027480487f328c63644420883d05124d647ed93e69c9b20ec41e8e4d10695ff6bfe95c526623642ae2c841073a5ff4420883b022a05e4ae282fb2c825ba441e8841051246c491284092b255ff6bfe9370a2635fc489855399c1e44c2bf8d3eb2fe15aee7d7883705f621041ce8e68a6e34dc4b5d93311b215aee420883d106a0a24b5d9538a6e3210480488351f5e4dc4a5382fb106e0e7473454a79f5e529c9105371906a210441e883b2d765b32734c697108220f490c8e691bfd48867d7869705f620f44208529106e0a24767867d0ce61344bf09221107211dcbc7817126e250ac1d69638a94f1f943f9883d108214a441b87d305123b3c083867d0ce65b3472694a7087213448b75009a01257ec9988d90abf721041ce8837201257ec6c856399f5e20fc281883709a21a5c3e9883d108214a414494032c7256d4ad593691f7e43b46ee86751b6157ee34b82fb107a210429492191cd21ab43465009a01257eaaf6c83b05f605e4af68f052b8a41c423884532b014026420839d10765ba4420883d022a0a2417d90972012102421181792b8a4d5ab74c83d10820a241fe96e8abf75ff4420839d107a20ecb668834affb21048f7925f10715e3692c913717a62f549418bc70ece5e32688c57b0ab13f7e7ef8d10acf759ecb6c97fd2bf540d65df8f29268240d46cb56db97525b6a6b2cd652e5d397655188391ea239729e3c2fb1d1136c66d893c6ae1316a485a57b18f325ec297bc535244d4d065b6934116b24a32ac4cb6d2c1e5622b12d12d1c9e34ccb1292f71cc53bfe2bc8efea8370a2ca0d56119dd240b2863c3a50602431a6a7c52b1a9d45368a694b52b055b6eb6d8d6b2c2137c65b68df0a8cb1344a32970921c15d3629286332e995b6e5d4883f27e65b6cb08cb6d2c213efe3648fbeab433724ad04e279fb223447134e8984fe3a22728ce51154620e472797ef1c922b3c9988a52ab132d64ac4501d9c1a045480e56278d424a24b13516f907e140cada916f1b06367a6dac67f1b6a20da6b6cd651ad945c625d9170a03b20ec414901c9abf210c6ad8d5e9ac335746b08ee0a7d744b49f593969a57313c695512b989a44aa8a7cc4d1a55373e62a8dcea24f31548935583ab06453a78fcf1f229d365e6cb914aa683560c8a5514dab064532731ce6326815896b129340ab1356247fe4f83ab122ed2b1ed63d17694126a5690969e8f3d1c41d5549aa9220e2a14d42910853aee40b8ebaa74b4e9441d4d219a423642aefd5df107948e63199238a27744ec8245133ac9644cc8244f539ea63e0c144940e9e8f2104294883d0d5a3d1c6ff85db2e2220d2944c6270cb24a22b52d42f2d4938ae04d8e2aa2e313148b852278972489a822c6070c164112727ce4f272d5c46206930aafab20dc8968a5527d65f54567971127a560169098daf212d3d0e41d96a11e853afe5df8f2924b1417641d852920b936d6356867d1b6940ee81d917cad3f1b3440b84050fa636bcb4f80cf1d7d4e4e95891e51da94846bfd9210addf210c77b8e8d298141764218ef720ba5bbc9c987af300945c62bd91711a11565e1c69596a9472a8c4e189d51cc6528a7cecf9d1d1d5c4656797112d6628fa6b6cd6d0c4e4902aa4c22f2a913c3e78788409e6b4b6c79a4e0b9072189c40c8e0b24113d0e9988836a48316cc3599240a9472aaca514d7d889635f2766c21301f23b328e7d1e70c05338eab08f3499b7336c41c8ce3239e220caee4d919b22210c41e951b1e854b6e7d587c725b536467a1883d25823642831c42320c54a961cf940e9b232d646c888391ea23d0c42092a5107a5ad4a638acd15462a347428a951556538c5b0919f16da2dd407e84031f4e3a64896913922ae5a4c89e964b26aa530c82882892a363154ba38c37184e3f945d490552ce62f9ca95967317ce270c8968a8d22ae3644b498f4310722104952883d2d6a531c566964b1ea22a8c7428a951556538c5ac82891fca) (ReplayFast.packedGroup 6 0x1c7cb545455a8aa20f442082892b060b9c6e5883b06e214a47948acd1386294cbf8933f2c962a8c41c9131106e2f9cbfe8843177e4bf4479836916da3ebc89d89d50f4e1a5c98c8f650d5a1344a7f8d9b1e8e20d45208581186e528cb4596af2c7e538481a8ff52b12583c75f940d1c0a5e349f98bc72c7a2d64af05455907a560c41b8dcb1dce51547d74e69907a11949a696e505ce20dc6e5883b2ffa210c42092fd1f5e06847b296991cd2176cafe5583ab06372c41c883710764cdc6c897fd1086372c7b2883510761ab4294838d107e20f4420840305121a5c40685032d324e4c2ed85d91ee20e7c8499335058a0afcbda950f2a7a00cc8bd8f8b23a1560e613883f1f5e140c6e5883b2ffa210c316869714a644c4bf8933f159a592c89d883d1082100c41b828926323d942948efb0d5a539c41a8a412726208ca518f47186e2ea441f8be72ffa2efc420883d16b2560cbcf97572489372e6e58e19266236426e5d7fd108638646e588411d5e20e431b8819106e3fc480588370d521f4c41e96d12d5635e49eb500baffa210c4208eaf107218dc40c91c1107a0a04a2a838d107e402c99c91fd281e364432494dc9c3338646e5883d10820454bc24e199b9638649b08839108250c441e828122b653ec1d0940e9c3321046e58e19084a20f42018281214d386670c936190825f84706883d080647bc9b088351b960a04952926d2c01386641c88370fa620fc6e597fd108620f42688d910a06203470c86a1225a1e2438d879f0a5637e49ed882125ae5c1c6e48d792b42475496d8fd90b525d346dc923ca25b2efc56789c3272e44b4a6d8a532fe25a4cb259809106e20e470c904f2fde510c5d4883f16b2415478f97fd184e134498c89d502d62a8c3e9883d1082100c6e5828117ce4bac72193f7186e28fc7fa8ee9205a2f1cb22940d2a764d3ca408e1727c238b47ec9282a90354ec9a7883709a220fc95c9283af1a449c9f98e5f17a62f5494191290ece52048a74e19906a21040838213107a05ac9a54e2da8fe38b404d904a9c8721040838e431c324a9404e809b1c2e575cab74dcb9b9620dc6c893312ffa210c7018841022a419c6fb86271032210441e880d0e360a2483050679b9620dc420811520ce372c41b8841107a480c61b81152ffa0a245f389c314aa44c44ea9319301258946c89331159e592c89d8403184e2efc41f8ba9254a2d648e290a70742108ca018f031d9608b409b836d06ee3f4c53397d52b0537de41f8465107a0984420811505124714b728df720225654825833b067e48fc9f04e039b9620dc41c822f02d6210408a883d1b22100c88693311c0641b49d8819d03460e7c9114dcb9b2221046e581072c1a20d26e5cdcb2c1b5ff44218f0b2c1a4ee43508fc9107a098442084030fa6134429597ab1bb2378479f951d09f248e48868e7f276655c42c0968b28664f7c3b68ec0a473210c78593b90fa61344bd58dd909f248e46f0879f0d4220f442084032cc614ac41e82611082100c9d995712b9240a26e5c8352c1a3f24bfe883d09a214ac3cf8dcb106a033c41e884108063fa46ab93611f921194130960d2ffa20e4a828d1e9b974dac6e591ad295a3a5a68fcdcb077e0e848258d1f29be4ea2a82c16b10861f4c6fc852b106a033c109883d1082100c7f4936108ca140c3c493db05122084a82934300d237b4afb560d9f92210441e828905ce0dc4b068e2b28364314232904b21724f9a862c83d10823f2426895990a5a0a24b0687a706e21f4c28190c50d42100c13090671e725004ab89347020e5724ae38faaa18b21047e48835020e419a7e4cd9109a220fc3e997fd1086210441e8503101a3f243c4871b27b614ac6fc97ab05123724862882126861a8478593b91a9e4fb48228dd92922382c94485a30b524b6ca38974d02d639ec81e8dfb2a9248349e78ce29f934c6441e8841080620fc3e997fd10860a247e4904f1e162d64b5297fd10863c2c3508841107a0a2441f880d0a0647042e585292b6a489c99a93311c4e5682b52d6a5103247bc6b681152be64f3cb5156a5ad4a30dc5f389d5138644b47278d33267e20e40b58e5d154621045d497fd177e20f4567964b2276580451f8e511f8a3c7c8a98ff514a604547d2910d1c064ec2952c841254a20f29a1c83d1082100c41a81070426033c6ab934329d2192c32385791f564b6cad29708ac032104b00883c9f93210441e8403107e20d49b081070426033c7e496d324da4d2a7e4c841106a041c41e82890a061a5c8e095b526854186a6e940eac6b46e4b1a52f78f124bda895d14f22564182b1ad78d2c6a3bac61b4ec1908220f4144837128023b02b51cd612d463f24b1356a5907a2104201883905120e54a17847b2616420408f811d268a47f41eb83d5082a49bcb52975300f60cc48478d4706ee3fcc6a997969d2f210c74b85b30fa62064b8a880b0afe15f47af8f349d2f1ad474b5281acce457489392811dc53b9ebfe94e710855b6e8a791289bf320546fc56359c9658d28a9cba91be22f1cb22940d22a65b6cbc6d66722ba449c72f9281a25234ae6958c272501560e5b69517251a3f14ac193f722b2449c72f9129229e54ecbc6940ca0cf20f442082891c56566404e95059082541441e56db975237c45e396daa7b7210c406871b27b65cec37486e72921))))) (q (q (q (ReplayFast.packedGroup 6 0x4ebe9d788409cf3210408f88392f62210c0c28e7923163e3abd8c84101325ec497c883caf6320e404c97b1042a3caabd8c83d06f220e4bd894d7236620dc4208099284220d47859347023e04748fe911d06d64b941c787d309a2458c41f880d08065e8441b87d31c4e2f4c5ea8f852e260c7c19087670c123f64a328de1265649babd0d7a1030a0e74b7e94f908ee4ad490f884d1a9640648bd8257268a54846f0807b1c023f64aa0939f0ece432abd0c841107a0de441c97b129ae0264a108835236620dc9a3911d0fa6389c5678a53147e396c82797a11a0a592c5df8b6d16b227549259163107e536c9aa96af251a2ea47e2914d23fa309cbc98841080620dc78587d309a25eac970811f268e20e41ca8f0921024d1493783d71bc2384495c8fd8af2730dc78584d12f564b841b587a72f262104201871b188a311c3e586a129da3eaca009376af2746cc567883910820264a1089d52496294c51f8e5b106e20d482797a11a0a592c7e28b6d251a5e4c8aa8d6f2c115e4e8d98acf1072210404c942113aa492c5b6928d106e13445298a3f1cb620d482797a11a0a592c7e29155178e581c5c197931b15458e04c8841107a0de488e883929ae46cc41b87d309a25eaca10883523fa0dac3d39163268a3e8c85c880d27824674367921b299942e641c94d71f4620f44209163268a46cc04c9421106e20d41bc911d0fa61344bd591fd06d61e9c9e0919d21721b3ca66846924355e4e70b9792a437486c3be8eb29f4720f44209163268a095404c837923fa0dac1c792e5023a047c0c284771f1e487c7d190171afa4204843845128455ec641e97b1281e210404c97b106f24472a07c841052a503c1d08f3306f20264aac93531c513e8e1f58d7d1f455ec68d988371072210404c9421106a3c2cbd888170e465b0c3be86e72a8220f4a489375286a20fc70091c32699447614a911cad7f1504b5f5055a0aa359c92c4eb3a9223aca994c79f106e1344b2c93290d924b847494eb39e163accb9d52b99c2e5b029bad3751bb13a4e74992b91b154c16ae490189c2301ec7084fd98f3e20dc2688f0b0fa63f64aa097ab0dee4c147894fdf8a2a206c92d5391a7223f7ab7ec389081e5bf2925caa31072492cb6c5259977e2ea441f9259226e3d8c9ad4e7f9cfe33c282acba920aa4a345d4883f24b244dc72c8f84a553101406792a924e55b063cf96c0a497492c5298837106a28fc82796972bf146ce42091b3287a20e297bc8430e365becbaf92f6a36746cc4218d77107e2034420883d05124f3cb8a9450a2ab44dc8aa5691ad223b7cb224d779aee50f44204d77908235dca28883c9aef210441c91b31aee04544218eef107a098404c82e7238a0a24a5694c92b2a5c541c78469101a4a3cbce56fb90861c6cb7d5131906e44c4871883f0f12372c3888843101a4e9c2818dc929ed4bde3199186a9ef210c6e587110f12140c2958ef729ee20d497b92a11a9e4fb4b7791870b52168c3218821104a4b6c85a50e382f2372c89888372cee438c6e58837226214ac3cd8eff107e1e2441e88410e220a2428186cd0fa613448af97f1106a1a84abd8403073a5ca2bf8c841020e4aba898c83d1082100c613883f292e210c4068dcb0e2a205c1448be72062140c5d489c314a644c4bf89397106e2754c0493192cee05ac7a892d51af230dc7318dcb1086205cb00975d1e45398e41a8a3f0d42413c731911316b23df489e8f37295a53749aa937d2ec6190ca898aa3219e5fbc7fa90552c223cc4b4893f7281a54ecbcf8f27097645c4bdf92bf258a421a96acdcb106e59dc7a8931914a660244ea883d1082100c613883f292e210c4068715102e0a245f390311752270c89897f1272e2db436687d31c721e8c2688b5925f62a8cb4986f9227a4b548a4932f26aa57d46e58715102e1b3497d87a3106e1f4cb3b816b108220f41448107261a5804a6c91811b6957d641a8a3f301e57d47248acf21b241546f88f312d224fdca06963527e645acaf08e3f300a383471354979b9620dcb3b925f108160462019811292d4556b5c9154acaf372c3d1852b2cae1b3439194fd1c7220dc28a883d1082100c40b91b129e2484cc028ead1ba23d242d88ddd0d4e55047728dd50e014dfe6e5937f2a825b0a7d2c83d108247147d283a12806566270acdcb2ff63852a14cdcb2ff64092a7bcdcb10863bdc4068817107a2104144852b020e52aca7b930d23021f54a1494c128323a8c41288212a0e36bcb9e88371f3a3dbcb83943f269536be6e588170f361c4442086cd2a8236bc97d8d809edf3dbc6e55679908259e441e532ba0963f5a9d7c39d281d494e6e5883f10861c5440688171082045441e8289230253049be8f232a0e20e4929809d013621049d7883c9efb20fc35088411b961c54406883d08060a0441b850330223df4a3f9081023a389c99591fd107a21042018281258a56fca9f825728054cae6e5932b1d0553666e58841107a205c38a9181255e5362ab5d1e12ad54eb69a28f2aa2ab4554a9dd53b275a44aabe0d7c1013a026c9f34dcb9b965ff442194551e8636429a0cb6d2d5e4d02a2acdcb107651549988d90a8ab372cbfe883728aa560c41f8d911cd23b9aac1c83b107a21041449337107620dc3548843108220f4ac18d9108061a5c4068eb50f5e47ecb9255838e42) (ReplayFast.packedGroup 6 0x100c13094011dee3bec40b86971a2255c42bf97d10e4e475c87c972b108220f41448dcb0d9a3d74a7891672d6e0cac67b572bae566014b7281192de15f46a56883f107a098473288431b96205cbe8832328a558ce8d891e5210220dc3ea86ad2c6613448235115906a20f4420840d1b965dec3d183711cca210c1448261222a20f41308841081a372cbbd87a306e2399442182890d9a5fec07e97051ad6495288ac8370fa64454b1984d12e5a5a7c6ee5047ae5a411a92ad8052f331be4b9697989ccb399492a91312ef65aea92ac841107a0a246e64f818fa6372c6b58f810d5a49526b5cdcb0f4635aa732c8412cf2372c41e8e6523824bdc41b967722da5dec6e58841222218b4bf252f7908220f41448dccacf3372cb3c883f25ee59e441e8841073a3d4c1448dcd22625b2c41c96a11ae14bde42192f7105220ec92991309ea7210441e82891b9a20dab3cc52b2cf220f47a991ad1ea6372cb3c87990d9a210441e96bf2f120e74a5551ad908646b49bf56bfaef6372c41d96bf10761a5cbbd8f530fa6372c3668ed710763d4cb5091a09daf20e476b969d0bae17bc6d94f53acf2210441b8f532cf2210441b80fd107a1034bbd8dcb25e24444baf8e4d2a62084c76681792cfe4c4470b88391d4e3bdc7505531aef6372cbaf8e4d2a625ce2978c84125e220ec77a88391c2a20da7a9cf531076084cad791869d9b59e47668e15107154c6a98883aae73372c3cc86cd10820e74b9c9486acf359e441e82611082100c6e587990d9a546c1ca9547079a5e24840551bacf2546c421937faef6372c77b937eaa3720d4a8d96792ef6372c420883d073a100c13093c32a36521442053c390724f0cb8c9381264e0a3c7365679aa3620dcb3c91872a3620f442094a5106e0454ad7816b221a53440ce9363073e500a8c3c83d1b962104bbd88432ebe1c8c08a88392786461c41288210512595ab3cc8412a3620dc08a883d051259e2a52c8371ea62104a8d8837022a5dec6e587990d9a20f41ce84032e72529437b913f2ff54686420839d1b961e64b9c91a0aa3720d4a8d91752d423bd441c551b906e20ec7a9951b106d3d4e6e58841107a210c3168f52aa63210441e95312f465feaa8dd51b1079468641e88411b9a0a1c14791a1073a372c36696831e2e4844b90577baef6350ca4b51159b9614a488a4d43aef6350c41e4e159b961e6c420883d1c2a40ac80a5327908220f41ce93af264e36126b5cdcb1ad63592bbdc843108220f4bbd97c10c5a4bf497a97851b962104a738eaf2ced5e16bc28836af835dec41d8841286220f414097c0aef7372c4218817108220f441f8715101a5dec34b862d1e4652b46a28e09106e44c46ff577b90765dec89857b1a55e20d28f6c835044600ec8f657f5873a20ec35697f722014aae8d9883b1dde20dc356884125565fd4bd8903f05f220f4144840d292a210c31692f92e36425c2a18d0b287256a2bfad1b31076525442197f50c5a509a955d495108646cc41d8841107a3bbc41b88350b961a5495591b310763bbc41b86ad1f7a4be2955d1b31076525442197f50c5a509abfac83f05ce5ec2a4ac2fb2f615b2e41d96cb05125252bd8c83d2f625fd413f92aaaf6346cc41d8eef106e5ec441c9175106a5fd431190ab107a5fd48d9883b1dde20dcbd8883922ea20d442082811f425424976938323ce37948d55383a36620ecbd88eef106e5b2c41c50aba84e42ac41f5509a36620ec41e97b11dde20dc41c91752fea2104140883500761aa4311883f2a124e0c12a8dbd1f4321041d78fa0a0ab3afc82a57f5a36620ec77788370fa65ec441c86a90c4620f442097f523665ec441c883b1dde3622bfad7f51d5650e441a95df1a6a210c4068fe70a1e4cdcb558e8d2f5134d642082891a6a0e747d057f5907a0a241bc91b310763bbc41b97b110721aa441f97f52f16210c8498834adb7449cb6d57b1908220f4bd89675107a5ec4bed8843236620ec777883709a21f4c14483790d5a424c41a840d0076420c755836906c21e9c04980972b92348c82591e2afb720f4bd88eab05120de48d9883b1dde20dc1b483610f4e024c04b8f8f0d5a5f6c90c803b081a591c79790832d1e1344bf55219a36620ec7778837107a5ec41bc828906c2024c04b8f8f0d5a3aac41a921928715faeae48d229d570a241bc91b31076150c1b056dbadb6397abd8c8412f62210c1ce8eaaadf720dc2ec9404af635ec48d9883b0c5a20a4b7d839d08ee5faa82ad28d177e4152849d1b310763bbc41b85cb0d2a3ef41b04dbd881a0a048d9883b1b7a0aec84986971c1a41e2bd8c841107a20fc8d9883b2f6239bc1448093012e150c91488432f1e3e3c90c8e78a45346cc41d8eef106e1ab4914978b10695ec6bd891b3107620fc4148ef4af6320fc77a91b310763bbca7388369cf320f48d9883b1dde20dc7378d350a8609543569569287220d29d0c4d32741553e41e8379007609fcaa74d859b0a210a8d9d1b31cf25ec48f78841020e086c41e95692d9a0ef49c757b19cf246cc8f788349cf339e4bd897e710795ec6bd8966b10715ec641e91b3106e39e4bd8883510820264144949b10824ebc08f811d1d0d39e641e8e79107e5ec4421862d10820264a1392f89cf35ec442091b3106e210c41e82891d9e526cbc58834af635ec44218e791ca5)) (q (ReplayFast.packedGroup 6 0x20a4a5696651072336c41b86ad0a82554ca6b8581016a01949398e30a3e347c482f8cdb106e1ab4a928843105215046c991f729ae20f42069096a0bf336c41b86ad0a825b043cf905f2df65494421882929ae4f7c82f8cdb106e134435697ad1b554f7e41e93df0dce52ac84453df89a21e7c9ef86f71b82362a82fccdb0fa620da80fc63f203d549666d88370d5a15048f894d71d925494b60905f073a56cc797883709a21e7c35685412f5a4764a05877d2a8236948324f2f8faa3cba82fd5250f3e336c41b86ad0a825b04aa98d911d9220a43e991112df63b742a6905eaa4b364495582231d92336c41b86ad0a82535ca92845729720e7406797f705f65a3488095071a0640dcaa755b38a1e56cc41c568d873a5a34bfb950720ca335c7874d1783a601ac68b4d95a3e236543ba87790ede336c41b8d910d5a482c8b9871b0e56532c41f91e726de1f4caae5173a416336c41b86ad23e236543bb877905fe36444218ec9255645cc80f94091c26379441f938723ea57c46c48838a417336c41b86ad2416369c74f520b9b22336c41b91f11b2a482c42192ab2a0e535c7788d9119b620dc8f88dfb1b2a482c42186ad05fe535c6ef85d90996520c41c8e1b2c8e0eb41d78f8f242e441a778cdd91c26379441f8375270e3bc403891f9242e0c7c971520b8d5a1dd43bc876f0e5618fc76e920b0996152c2b751f199b6413441b547b819e51eaa41d18b29054b2e04b92ca99b7336c07e91f099b7364466d883923163404aef96f0a99720a435691732995336e6c88cdb107e0dd49819193044603f40678405263e46bc84d51939b22336c31b8d012606464c9d24cdb90521c6c66d966525465eea66dcec90c6e36449d2883d044603f4aaa4d019b220a7404b92cb234e134c3cf85411a023b2466d936b0a9a5dda66dcd91107205c423b8cdb2c7659448ca4d019b220a740678d010a82469c3cf84d31bbe20a440c86370d564dac9ee850f2dbe3a347d956dfadbe20fa680d19510715b7e1ba8097005e088c03896dea6073644777822305fe0d641ad82fb108620a4bdd9665107250f498192cb2c76593c8ca80c91a02376c2349076a6070bfc17d884310520d64bdd96651072364471480c3232b20f401d963b2556088c206943d01fa04c48ca930302e24f2eb278842a4e720f420682890f3e364493980cf0446519c95583790076150484193cb057e033c3ea84d10d5a5b8cae48d2301fa04ec98053cb906e50f407e93cb276e593cbdc5273ac763642bf6c405019e5fb4939524f9b22462c8254f1b880a033c11182951e36493c01792e7012e20dc09885cb25be1ab49d04ebf9d7e496268bd039034e11a4a839074ae6b01c48d9883504265cd42328d17297a43aa990c83d06f2375c99080311a754c7e98f883ea3f320fc22d82eb217541ce42188192df341ecb3296f8a0ef210c83b90732a0e3c16ab0881919b539ce70685cb1e79335e879884319a6335c7c78cd91ce63c14ab091f91072558c84c883b1e5e1f549578e0d111620dc2d986a91afe5494a8190e524f21b2489252afa1e64abc4215099a1e63b2442150f3905220ec958c39f256143d687a90f321324b8287ac5450a8243d2c07c8370fa61344356977f301d3ebeb3c8fae9d9321046c891b31d925f3c92f91ef10713b261ce91c51079599642188192cc943ce2a2854120dd44ce93d91329cff55049944eef9dde59e294cc2e725595dd6bba883aa6bb20fc1ba935ca32746cc41f919325320964936503b907e09648c9500d813246cc10a883f00e20dd4173900d2636345c76583212075345e0ba94aea5970a7408c92caa74b20ec41493a4adc7172c2ed96e2a82320d4111883d00761034a088d171cfe43ca929c8352e6a43aaa5cc45729713646b3c8d909ddf46cc777883aa2630e74b464e659b2259e6b3c883f1cca14b46e588410a52149c3d1883b226204549298f031d92385c41c92c3103a145493a90010b6216ac73b56799cca14b4420883d2cf25662732c841107a399441d93af231e4ebc4208e65107620f41448403072a480c41b87d32ef651fcbe38e271069463e9019130a75f2104732883b107a0a249d7918f1086119441e82611082372c75d92012cf239947d2883aa40320dc900977aa75f44c408a93af24a5463e732883b107a59e41b888411b960a240bc82f1073a463c1958368aef720f4130884108065dec3e983710512372c36687a309a23bfcbcc5201907a210420187d31b961b349004e65908220f41448dcb1cca210c40b862d222a1c5440694dd080647948e288372cf2210441e96991d9e44c288ad1151cca210cbef8dcb2ef61e8c88a883d107e0dc442082890806098496088370fa61344b968f80afbf20d441e8841081a0a2498597df261a3834b4c8836a5834b0441e5115a22a20e46e594291c7220da88ac83f222a20fc41e82611082100c6e5977b0f460dc41449633107e20f4130884108063994421977b1df6372c3d183710c5a205c14486cd295a5fec3e9920727321344a7f972d10464b6abfdc841073e20fc41e82610806372cbbd87a306e2399442182890d9a20dcbfd94291ad639bc17996b724264952737c83f2cf2372c41e837110820a241b48e6f06464b4a737d679107a20fc1b8884105120da47378e65108618b46e58fa520ba208c3d1943b073e) (ReplayFast.packedGroup 6 0x1ab46d58e3f16b2294c9558a8d2a72383c6ad8d5d1ab25aa4b49913d10723d4473e8aa30a7a2104baf8d91177e462c6ec8b6d228a47b488893972eda2b3476a923b1e4e3e14b2585e90bce538c9a097ff2a2e579c94690d92a824644af08be71d7e3e0ca068bc71c0a4fcc72591271cbe44a48a78c27237147b641e883523da55a26eccd5d1bb221046c897d32a855d7e6ae8dd910823644baf97d32a855d7e9558d5d10821334baf8ddf1d164ffc36692fb0f4636446c6883d10825d7c6ef87a30d9a36449ff8e8b06f25da46729795099a14f4812579590724434bca8d910ea6210467287a3099a5da429e8ddf221a0de4af1918b20c61d1c87e8e292fe6412c9ca85731a1e01ac92e57958e92462c87e97f31c52412cbca8fd700d60c9419493c9014a0d9a6c6c8371bb21ab42ec87d32f921be441e8d8d0e0e0de42018ded2e5a420cbac8ecb1f0e095c9c680a71f5240e292ec07924ba43ba672ce8b19ca3384b8193ff0d9a4bec3d192f91bd6357c8e29717073e0e84b8d4d5f9abe496c6728ce12e064be49ff8d5f10723bbc06a81d119ca131c14487a327fe3a2c66e8d49098e35a43d193ff1d1637aca83975b20f63eacb7a4d499a925e6c2348e472a9a5584a12913128be423caee947323b9496e41c925b2c9e5d9ca838e46ac9f3a2c36693ff25f61e8c6f58eef1fbe20e48868d492c9e5dc26afd6651abe4c4ca2f9472aecf035477781d105125e6cbb39561907e558420191b0a0f7100c77780cd27fe41ec83a8e47262e348412b8fa91bbe1444be55561a7fe558406a8eef03a2338466e97b508d203342018d49073e3ea40b796b70d9a53c4799917f24ce04e485455d1a252397a9a2c83b268a515a8d9d1b32cf14aae9559678a25344a4bd895d0a7f35ec49fc57d3afa6210ab5cd7d3108544468888842a5f34be44214dd99bb2210a6e6d7b11b99593eb278842ad2320644214fdf9fbe210a6e7d7b11b9d35866b088429a535ec46945089a112210abdad7b510854e369c68842aeb75d6c421574fae9e210abafd75f108543068608842a66b4cd44215313a626210a97fd2ff10853d967b288429e7f3cfc4214ec79d8e210a76aced51085517e3d78842a8931c6c421520f91e6210a898c63f10854fe69fc913110854fe617d8842aa87550c41e828908064fe41bc92ab106a088c90791ed00ca05bca245301a3c24c028b5d16b28be5a44b5c9281237230dc9a78eeb2db55f4e42091112fa5577670b86ad2bba20da888c84125f34be46c891110a8220f41bc879f1f7a50f441b85cb0d5a1f4c2688eaf301e533ca2293dd0d9257246e1876d1b1e457c79c8dc71f813ef67de97b11072415ca5692f9222260449778d90b02320dc2e58f3f107a6044b635111907a51446c852f9851220f27decd91108220a4335867d0ce63ef497c883caf632104bd8839d238a20f2bd8d7b11d9220eabd8cec924be20e431b8d91106e5ec488897f5228d5ec692f8dd9a66e20dc41c8f3f2d51450e6688cd3053a450a954cd91106a088c9545499a8e652646ec506ba0d640e2b0ec8372c3a38342e597b0a88b511473f53bda0de4ef408e8f90a5df4bbc41c943d1076373480e863f0c82550441492cb0e363d2c6dd883d29ae14ac9858835080651d49778839287a20ec6e6901d0c7e1904aa0882925961c6c7a58dbb107a535c6ef8031216245ec8845475a1fa3794a3a8edd23ae400a965d01d2a0e3bbc9778839231620fc1ba82e708ca40ecb788d49259651a280ecdcd1dde4bbc41c943d107620a480e918b29ae5fa438d973b08d244347d994ad238a20f27d9cfb32c9e20f46a48f0508065fcc66992cb26415fa697788391b9a20fc1738eef00e20dd4a1e883b10524c2c41a852b2fd247cc831918b2bc64c7c98d976f20764a1c19f833b289a5bc4b5b92cb1bb63e1c35680cd01aa403c0d382211b0d4c869908ddaafe720f42018379221a462c71490fd20965fca80ed2ef24be20e2977cdcd10324bbc80e972705fe0d641ad82f9274a373480e882910763c0cbba8f33027e4eec41e53a5a74a5be2b93cdcd203a5c9c414883b278a02640ba81771e0645f4799813f23e24eec41e51f190764f140bb817522fa412c8f857279b9a4074295930b106a4c4cb93828910795c9e04c8dcd107a5c9c201871b1ef641ca9d2c83d08063dea977cdcd261620d476492ef0c6e4e926e6c843107a0a246e651f1ad3646c29d6c83b042a4eb2985d30b23e23644ae090d523e220ec6c8810728ae05d40bb917d1d92210ca33883901324accbdd907321e65dd496f813f2e9620f2ae0c8371076041ca2b817502ee45f4764884328ce20e440c80992b821014b698f412daa412476150d5a3e220ec6c8810728ae05d40bb917d1d92210ca33883901324acc17f871b107e0dd486a807108ca5b1485d833f2e6a409c91f5735a3de5cd2985d1f110763644083945702ea05dc8be8405261547c66c892ab044620f420694d706f200ec84191f11f1a58eca92884319b620dc3568f1b019e577cb7191f72a0e18dc41c9449249e549c0328e6b2ad6375a8fbc0cf044620a42a091f722025dbc980926d28b547c68f89525108620a466d88370d5a15046c8883d2ad2103401d8d2d1b2a02640499217203e47848c1973f265136566c8822323e255a4696883d00760de46ca95251086))) (q (q (ReplayFast.packedGroup 6 0x565c6c893ab0b96514435690c0a7573644668918b2756494abeed2ab2fba20fca1e947b106950f6acb943d0d5a134477c97dd241e3a7ca7587a31d165f2441e93b91d8e5264a2f902320fd53aea75883ca0474d746c8883f05ce408c191939aa9d75f74a75543d9b223344acb86ad1df250f48604ef9a556565c2e597dd107e51ec41a57ddafba20d46e5915d2b2d5f76bee8cd11b22462c8868ef901fa45f487e8f330286469abeed7dd1b223344acb918b1cf95f766688d91231647b2acbcd9126ba20ec42094511079515e9558a8c99ab2db492fccd126ba3644420829524be20ec66a816b0132515c08f9596a4bf3644420925f106a5f746c88cd124be20d49248841199e462c82592acafbb20fc81d97dd242e0e840819230afbb36449ae97dca4bf497c42094311b22439c90b8d9126ba5f72873d35d1b22334492488370b961ab48738d9126ba0dd492488370d5a210414a82e72cf1439e038816d295e5d3cbee503ba0763642924c84119a24d746c89249106a50f441d90e7253220faa60d4c119a1497e92f883ea8f73644a3d8cd0afc333446c897e110762104a0a88372816172c41a84051c1a47bc3ea85b325564b9c067822321365b4c7d4951f205e134481e540ba3de1f54a0a88370b66502a956d35d1b224ab481f9230a3df3644668918b282a20dc2d997e1107621043e991ef2816364441a84051c1a4594973904aa82b3644668935d10824434bb8883c9ddf33446c88eef106a505495457e199a236440b58841287a20dcbf08e0d28ae46f433e85d70cf617640dd93fb1b223344758816b042a46cc99a96c70a1e41aa9fdc83f00e211949fd57e199a23644420943d2fc14f9e5f3935d907a33446c8935d107646cc10a884127ce05ac95893bd275a019481c84031bce08c479e837927294f9e6c892b11e7a4d7441d809501224f9a958cd9126ba20ec04c8cd11b224d7441d8f3d256220d4420839f1bca0854988883709a21e7c0b5906f1ce6385c3e990f52d825a6cae59081107a095cb1b4f3d9b224d7441d884101323cf48be8d9119a24d7441d91b3042a02640b5906f00ca40e40db8359231158deb1b930499a321046c88cd12616514441e530b9b2220e498592ef23de20d26f3cd910712379a9e3cd91042a4f1a79ecd91042a05d408e8f3c99ab364466a8cd902ea4d12668cd9119a220d48218837108203f411195551079410e6c88839108220ec82197e12dc620f2821cd9119a220d406788391082101441d904301fa358484e81590fa620e42d986a909a23cfc8e74cd39b22334c66c829b249933466c8883b10722104355935d21823834712883ca6bb2104985935c999f36446678cd119a64444875535da6ba20d48ae852b28925ae441b9717209a603c80f8dab21125504be5929a9bcf11846f3504f906a413c5468acd1d1259729aecd91107e1194038935d107e098441e56539b22485cb299507295d5ae66c892ef108136ae6c8884125de36aa9b1c0c707424d8a92fd25f2d71444692f91111eca20daa60d25f298139f692f8e7ca0af497c82b51c5a4be47129c2d25f27093a2e92f8e8aa2bb497c888575fa4be5d7a8b5d25f22d5345e92f8d16a03f497c80f5691a4be5a42b3cd25f2cf13f7e92f8fde9ac3497c6b056c7a4be5b1a844d25f21115d3e92f974eaccb497cb324f5ba4be3d6a860d25f21814cd692f9334a5ff497c97f4dcba4be3d9279fd25f1e7d3b1e92f8ec6a8bf497ca2f57cba4be5f2a758d25f1d614ffe92f93fea893497ca24507fa4be41fa907d25f241d5c5e92f9716a9d753ac6e55667acce457469595d0a4bf210492f8ec91b9a20da764c8391d9220ec2d98dcd0fa6587441c954d106a0a74694554d9b9a47baa60ce8b1b225304aa694789cfb20dc35685cb222221046c8883d266e39f430685e926023b546f29472a0af444475890572626458429c97caa62320ec0b593111081471641e8d9100ca01ac4208403238a0e841cf904b2d6e339485b9320a70b3a2c9ff954d108236449c2910d231645f48245385906e2104be49048a82b01aca3c56e3adc6172ca0a5479819e088ca3c9384a16f0a2c85b4f1f9e3e52d47985043a08620d2954c83501fa4aa2826c5cb209a364c8824e7d906e13443568e7ca2b32efc5b68fc520aa3c7c8ac4e89947e448a9e6c83915464f3281dc83f05de40ea9d5c8350446030c9d553c7906a041caaa5159a7ee45649e395d0a773210441e8dab107e0dc417393b91d1253ac41e4e899d123eba9dcc83726164ee441a4dab906e36ac6e7853f1cca3b246ad883a9ccb3994420930b106a47bc41c93cb291e20dc35684cd2efd523e41d82150132523cb604dcf907a373c6d58de9106e1f4c2668ddf107a14f4b5586ad1ab620e44208d91051251441bc918b1b361e9c8118e291eca50426e7c83b1cca51444205411906a040ca084fdfa7fe1e8c7ef55d1aba2373c89353bda77a20eab3cd6792126210a958d2b11081407e41d901f1085494e9298d90a79705ac9e54f5ba8be3d6a9fdd1b327f5356e6ad8d5d1ab25aa441c817127f221026d5c8411b56364441d883d106e1f4c6ae8d5928a24c2c41a91ef247a20e40b5883b107a0854a2b945106f20264837911d0f3e385ca024dab908236ac6ad8d5d1ab25aa441c8ddf1cca0becbd894829b57133441b87d30bb2) (ReplayFast.packedGroup 4 0x44348be96972b2e5d3cbee9056ad2f2954bdd94572b2e5d3c5668a3f13aa5a5cb3d94a9251643247ef57bbae9e565c9ff97bb238a5302b48d4572b2e2b3441b97dd2d224e5c2e593cd1d621aa49ec5691ae9e33449558d9128ae565c41b97dd14a62b349ff88351482088c0679397279a5a4475896651a2e391ca5697ed26da448cb3d52179082485c9b1883ca42f3644232807106ea485c6c88cd126ba0dd48c5967ca42f024c04b921722fa39c4825919d04b20c9418c574fa6ba364466892ab24be565c420918b2e9e20fc1ba8ecb22fa4f54173914319a63ea4806978100e251ec88694af106a20dca1f96590b965f7435692fea01b4d746c8900d10815d3eacb974f2de2172c81d8836ade34aac41f947b10695d3eba795970d5a20dc81dcd9119a2025c049903b10815d3e6c88cd1012e024c420974f2fba20dc81dd03b2de15d3e6c892ab2b2e5d3c41f80712076594a9d5d35d19a23644acb93ab28a2462cb71942f1c4a478441a86ad218138969ae8e251b214eae668935d1b22515cacb8c27186e4eac5d4883f28a22b348c597dd16b247b472d8cd11b224d748c595df23c2389272dca3f1cb64a4c8ab927b2266592c8ac90572799456692f8cd527ce2efc7e29159251a3c7c82a8c45188e4fdca0687cd07d24e44b3353aba6ba)) (q (ReplayFast.packedGroup 3 0x294c70796f3272e44cc8c5927b2c963f1478f93f72fba40c49ff87a309a21ab4be492fb0df25f8441e8b5929c250cc1bc928d23a2581c01d916b209e5782b79cd912b2e5a4441b96f3016e1e8c29494feade73344ba78d912b2e5bcc1938cff03a637a4b4888372fba1e8c26886ad0fa65f84baf9337293220f47ad96e32a0e555ab79ccd103a601e4b798d90ad234d746c88cd1107a4434bb8518b9b22565cba78cd123165a4488690eb28ae2b349e69697217e33446c895971d62462cb48910d22fa5eea85fca3f217d4f369e693eb1b962952875c83521d6101407e839f270a3bbab4bd59719a23644758918b2d22) (q (ReplayFast.packedGroup 1 0x20f49d58837221a5dc2ba7d74f2b2e515c420883d22ba4f1aa2bc84128ae497c6c8974f27ce4aacacb8cd52d2220dc3e98e8b0d9a309c90b8ba9159a) (ReplayFast.packedGroup 0 0x19a236449ae88412e9e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4900000900000000000a000000004000020088000000020000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4900000900000000000a000000004000020088000000020000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4900000900000000000a000000004000020088000000020000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 87, 91, 101, 122, 157, 159, 204, 207, 228, 231, 234] 0x4900000900000000000a000000004000020088000000020000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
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
