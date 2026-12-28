import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17def42a6)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15226444809) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb956b236)) (.fork (leaf 0x1822c4578a9) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1422741081d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xd85a9248)) (.fork (leaf 0x1b633c658c3) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x5602c)) (.fork (leaf 0x1aa2d44c895) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x120890)) (.fork (leaf 0x1f62ec5583b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1be36c4f89b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0xe3dc024e)) (.fork (leaf 0x3d06c0d51a43104a054) (leaf 0x1626bd296))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 58 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 2 5 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 4 (by decide))⟩,⟨(up h 101 [103, 97, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 7 1 (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 14 6 (by decide))⟩,⟨(low h 106 [105, 108, 98, 122, 74, 42] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x18bf102ae)) (leaf 0x1d239454869)) (.fork (leaf 0x15e27c4788b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11e88c)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xee1cc2b853)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x110619430))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12689c)) (.fork (leaf 0x3b86f0d019e3286304e) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x18620c21803)) (.fork (leaf 0x1b22644a889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd159b244)) (.fork (leaf 0x1aa334648c5) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb155b2b4)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x1298a2)) (.fork (leaf 0x1f636c6989b) (leaf 0x14f8ee))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 62 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 5 1 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 13 1 (by decide))⟩,⟨(low h 103 [104, 101, 99, 111, 119, 39] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 9 4 (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 16 1 (by decide))⟩,⟨(up h 109 [105, 125, 77] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x184f022aa)) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2744888d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11d80a)) (.fork (leaf 0x1e22c456891) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xf61cc1d833)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xdbdb035e)) (.fork (leaf 0x3b06e0cd1943104604c) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xcd593242)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1d22e454889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe65c5388)) (.fork (leaf 0x1c23646b8d5) (leaf 0x14d8ea))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 60 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 4 0 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 12 4 (by decide))⟩,⟨(low h 102 [101, 98, 110, 118, 70, 38] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 8 3 (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 15 4 (by decide))⟩,⟨(up h 108 [107, 106, 112] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2bd)) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1a228448889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x11f88e)) (.fork (leaf 0x1722dc5a839) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xe0dba24c)) (.fork (leaf 0x1b6354698c3) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62744d81b) (leaf 0x107607262))) (.fork (.fork (leaf 0xce19431843) (leaf 0xd4da2246)) (.fork (leaf 0x1a232463889) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xb5563234)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0xecdd2254)) (.fork (leaf 0x1ba36c6a8cd) (leaf 0x176ee62a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(start h 6 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 6 1 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 13 7 (by decide))⟩,⟨(up h 105 [106, 109, 97] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 10 4 (by decide))⟩,⟨(up h 100 [99, 104, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 1 4 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(inc h 17 3 (by decide))⟩,⟨(up h 110 [109, 106, 102] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1816fb2a8)) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xbc5712e0)) (.fork (leaf 0x1e22c457891) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1622bc1882f)) (.fork (leaf 0x17a2744a88d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x12581a)) (.fork (leaf 0x1a23346584d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x6d05a)) (.fork (leaf 0x16e27c4c897) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcb58f240)) (.fork (leaf 0x17a2ec5689d) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1622bc568ab)) (.fork (leaf 0x1d22a453889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x128820)) (.fork (leaf 0x3d06e0d81aa34862094) (leaf 0x1656c3298))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 59 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 3 4 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 12 0 (by decide))⟩,⟨(up h 102 [101, 104, 38] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 7 6 (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩,⟨(low h 106 [105, 108, 110, 98, 122, 74] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2b5)) (leaf 0x1de33c5786f)) (.fork (leaf 0x1a224447889) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc3d802fe)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xf61cc35863)) (.fork (leaf 0x1c22844f821) (leaf 0x11161b434))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xdfdb824c)) (.fork (leaf 0x1a233464851) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x19222424809)) (.fork (leaf 0x13e2744d81b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd2d9e33a)) (.fork (leaf 0x1aa33462845) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb355f2bc)) (.fork (leaf 0x1622bc5388f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0xeadce252)) (.fork (leaf 0x3e86f0dc1b63484d05a) (leaf 0x1508f0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(start h 2 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 5 5 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 13 5 (by decide))⟩,⟨(up h 104 [102, 100, 40] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 9 7 (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 16 6 (by decide))⟩,⟨(low h 109 [110, 111, 105, 125, 77, 45] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1887092ac)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19a2b44680d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xc05792f0)) (.fork (leaf 0x1762dc598a3) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xda1ac2684b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdcdb2362)) (.fork (leaf 0x3b86f0cf1943184704e) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1422644b889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xcf597242)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1be36c678cb)) (.fork (leaf 0x15e2b45588b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfa1d439835) (leaf 0xe75c738c)) (.fork (leaf 0x1b235c6a859) (leaf 0x14e8ec))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 61 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 4 5 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 12 6 (by decide))⟩,⟨(low h 103 [101, 99, 111, 119, 71, 39] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 8 7 (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(prev h 15 6 (by decide))⟩,⟨(up h 108 [107, 106, 44] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x85)) (.fork (leaf 0x16a2744a893) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc758730c)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x114e22442))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xe2dbe24e)) (.fork (leaf 0x1b235462895) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xd65a5348)) (.fork (leaf 0x1d234464889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11b806)) (.fork (leaf 0x1822c4578ad) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xee5d53a8)) (.fork (leaf 0x1ba36c6689d) (leaf 0x17a6ed2a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 6 5 (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 4 (by decide))⟩,⟨(up h 106 [108, 98, 74] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 10 7 (by decide))⟩,⟨(up h 100 [104, 116, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 17 6 (by decide))⟩,⟨(up h 110 [109, 102, 78] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x154878)) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x11e23445883) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xba56d236)) (.fork (leaf 0x1622bc54831) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x15a29416825)) (.fork (leaf 0x1422744d895) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xd95ab248)) (.fork (leaf 0x1b633c6584b) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x6704e)) (.fork (leaf 0x1aa2744a815) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe615429843) (leaf 0xca58d240)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da394568a5)) (.fork (leaf 0x1622a453889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x108a0f) (leaf 0xe45c124e)) (.fork (leaf 0x3706c0d51a43104a054) (leaf 0x14c868))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 59 0 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 2 7 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 6 (by decide))⟩,⟨(up h 101 [103, 109, 37] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 4 (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 14 7 (by decide))⟩,⟨(low h 106 [105, 108, 110, 98, 74, 42] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x18ff1862e)) (leaf 0x1da394668ad)) (.fork (leaf 0x15e27c4780f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc357f23c)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xde1ac33863)) (.fork (leaf 0x14227c4e891) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xdf5b724c)) (.fork (leaf 0x1a233c66891) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1322240c809)) (.fork (leaf 0x1b22e44c889) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd1d9c336)) (.fork (leaf 0x1ca354648c5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb255d2b8)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1398c2))) (.fork (.fork (leaf 0xee1cc33857) (leaf 0xe9dcc252)) (.fork (leaf 0x3e86e0db1a43284d05a) (leaf 0x1706d929e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 63 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 5 4 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 13 4 (by decide))⟩,⟨(up h 104 [103, 102, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 9 5 (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 16 4 (by decide))⟩,⟨(low h 109 [110, 105, 101, 125, 77, 45] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15687c)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xbf57723a)) (.fork (leaf 0x16e2d4598a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x20230440841)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xdc5b1360)) (.fork (leaf 0x3b0680cd1943104604c) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x640a813024043084)) (.fork (leaf 0x16e27c4b817) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xce595242)) (.fork (leaf 0x17e2dc5789f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1a233c668cb)) (.fork (leaf 0x15e2b4558a3) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf21d439835) (leaf 0xe6dc638a)) (.fork (leaf 0x1f23646b8d5) (leaf 0x1696cb29a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 4 3 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 12 5 (by decide))⟩,⟨(low h 102 [101, 104, 98, 118, 70, 38] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 8 5 (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(prev h 15 5 (by decide))⟩,⟨(up h 108 [107, 106, 124] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x63e)) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x340580a012223846010) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc6d8623e)) (.fork (leaf 0x1722dc4c839) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da3345688d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x114621440))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x12781e)) (.fork (leaf 0x1b635469853) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x13a2540e815)) (.fork (leaf 0x1b627c4d893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd5da4246)) (.fork (leaf 0x1b232462889) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb6565234)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0xeddd4254)) (.fork (leaf 0x1ba36c6a89d) (leaf 0x152874))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(finish h)⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 6 4 (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 14 0 (by decide))⟩,⟨(up h 105 [106, 109, 41] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 6 (by decide))⟩,⟨(up h 100 [98, 108, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 1 6 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 17 5 (by decide))⟩,⟨(up h 110 [109, 106, 78] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15587a)) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19a2b44688b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xbd5732e4)) (.fork (leaf 0x1822c4568a9) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xea1cc1a833)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xdb5af24a)) (.fork (leaf 0x19a32c4684d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x79072)) (.fork (leaf 0x16e27c4b893) (leaf 0x130830))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x121812)) (.fork (leaf 0x17a2b44e83d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1722a452889) (leaf 0x1378be))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe5dc4250)) (.fork (leaf 0x1ee3646b8c7) (leaf 0x165ec4298))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 3 6 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 12 3 (by decide))⟩,⟨(up h 102 [101, 70, 38] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 8 0 (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 15 3 (by decide))⟩,⟨(up h 107 [108, 99, 123] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x2b9)) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16224446889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xc4d82302)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x2023e440879)) (.fork (leaf 0x1c62cc51883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xe05b924c)) (.fork (leaf 0x1b635c6a8d3) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b62744d893) (leaf 0x106605262))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x123896)) (.fork (leaf 0x1ae33c648c7) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb4561234)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x12a824)) (.fork (leaf 0x3e86f0dc1b63486505a) (leaf 0x173ee02a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(start h 4 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 5 7 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 13 6 (by decide))⟩,⟨(up h 105 [106, 107, 109] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 10 1 (by decide))⟩,⟨(up h 99 [100, 103, 107] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 1 2 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 17 0 (by decide))⟩,⟨(low h 109 [110, 111, 105, 101, 125, 45] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x15787e)) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc157b2f4)) (.fork (leaf 0x17a2d459895) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1a233c2884f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdd5b3364)) (.fork (leaf 0x3b8680cf1943184704e) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x12620c09803)) (.fork (leaf 0x1422644a889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x122894)) (.fork (leaf 0x1ca334628c3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0xe7dc838e)) (.fork (leaf 0x1b23544c859) (leaf 0x16ced229c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 4 7 (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 12 7 (by decide))⟩,⟨(low h 103 [104, 101, 99, 119, 71, 39] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 9 1 (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(prev h 15 7 (by decide))⟩,⟨(up h 108 [106, 76, 44] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x87)) (.fork (leaf 0x1aa2d44a893) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xc8589310)) (.fork (leaf 0x1762cc5583b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ca2b452825) (leaf 0x115623444))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xe35bf24e)) (.fork (leaf 0x3d06e0d81aa3104a054) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x17627c4d81b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x124898)) (.fork (leaf 0x1b6334658c3) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb8569236)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x15224444809) (leaf 0x12b826)) (.fork (leaf 0x1ba3546689d) (leaf 0x153876))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 6 7 (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 5 (by decide))⟩,⟨(low h 106 [108, 110, 98, 122, 74, 42] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 11 1 (by decide))⟩,⟨(up h 101 [102, 97, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 18 0 (by decide))⟩,⟨(up h 110 [106, 102, 78] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e6f52a6)) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19226444809) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb9d6c236)) (.fork (leaf 0x1e22c4578a9) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x14227c1081f)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xd8daa248)) (.fork (leaf 0x1b633c6588b) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x5702e)) (.fork (leaf 0x1aa2d44e895) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc9d8c240)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1f636c5d89b)) (.fork (leaf 0x16e2bc53827) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xe3dc037e)) (.fork (leaf 0x3d06e0d81aa3484a054) (leaf 0x1626bd578))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 58 7 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 2 6 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 5 (by decide))⟩,⟨(up h 101 [103, 109, 69] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 7 3 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 14 6 (by decide))⟩,⟨(low h 106 [105, 108, 110, 122, 74, 42] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x18c7112ae)) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc2d7e23c)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x20238440861)) (.fork (leaf 0x14227c4e899) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdedb624c)) (.fork (leaf 0x1a233c668c9) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x12222408809)) (.fork (leaf 0x1b22844c889) (leaf 0x131832))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xd1d9c244)) (.fork (leaf 0x1ca334648c5) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb1d5c2b6)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x139842))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0xe95cb252)) (.fork (leaf 0x3e86f0db1a43284d05a) (leaf 0x16fed829e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 62 7 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 5 3 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 13 3 (by decide))⟩,⟨(up h 104 [103, 102, 100] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 9 5 (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 0 4 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 16 3 (by decide))⟩,⟨(low h 109 [111, 105, 101, 125, 77, 45] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1857032aa)) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19a2b44888d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x11d88a)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1722dc1c837)) (.fork (leaf 0x14227c4d897) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xdc5b124a)) (.fork (leaf 0x3b06e0d019a3284604c) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xcdd94242)) (.fork (leaf 0x17e2ec5789f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1be35c678c7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe6dc6250)) (.fork (leaf 0x1b235c6a8c9) (leaf 0x168eca29a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 60 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 4 1 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 12 5 (by decide))⟩,⟨(low h 102 [101, 104, 110, 118, 70, 38] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 8 4 (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 15 5 (by decide))⟩,⟨(up h 108 [107, 106, 100] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2bf)) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1a22c448889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc658523e)) (.fork (leaf 0x1722dc54839) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xe0dba372)) (.fork (leaf 0x1b635469893) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xba1540e815)) (.fork (leaf 0x17627c4d893) (leaf 0x1328b4))) (.fork (.fork (leaf 0xce19431823) (leaf 0xd55a3246)) (.fork (leaf 0x1d232463889) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb5d64234)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x125643274))) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0xed5d3254)) (.fork (leaf 0x1fa3746d8d5) (leaf 0x1776e72a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(start h 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 6 3 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 13 7 (by decide))⟩,⟨(up h 105 [106, 109, 73] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 10 5 (by decide))⟩,⟨(up h 100 [99, 116, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 1 5 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 17 4 (by decide))⟩,⟨(up h 110 [109, 106, 126] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x181efc2a8)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19a2744688b) (leaf 0x12c828))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xbcd722e2)) (.fork (leaf 0x1622bc48831) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12589a)) (.fork (leaf 0x1da3346584d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x72064)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xcbd9031e)) (.fork (leaf 0x17a2d45689d) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622a452889) (leaf 0x13783e))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1288a0)) (.fork (leaf 0x1be3646b857) (leaf 0x1656c3584))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 59 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 3 5 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 12 1 (by decide))⟩,⟨(up h 102 [101, 118, 38] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 7 7 (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩,⟨(up h 107 [108, 111, 43] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x2b7)) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14224446889) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xc4581300)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023c440871)) (.fork (leaf 0x16629451883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xdfdb836e)) (.fork (leaf 0x1a233448851) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xba1340e80d)) (.fork (leaf 0x1762744d893) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x123816)) (.fork (leaf 0x1ca33462845) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x11a804)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xee19c2b837) (leaf 0xeb5cf252)) (.fork (leaf 0x3786e0db1a43284d05a) (leaf 0x1736df2a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(start h 3 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 5 6 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 13 5 (by decide))⟩,⟨(up h 104 [102, 72, 40] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 10 0 (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 16 7 (by decide))⟩,⟨(low h 109 [110, 111, 105, 101, 77, 45] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x188f0a2ac)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15e27c4888f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc0d7a2f2)) (.fork (leaf 0x1762dc59893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xde1ac2784b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x134838))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdd5b324a)) (.fork (leaf 0x3b86f0d019e3284704e) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x11620c05803)) (.fork (leaf 0x1b22644b889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x122814)) (.fork (leaf 0x1aa334628c3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1762bc558a3) (leaf 0x11e635270))) (.fork (.fork (leaf 0xea1cc32835) (leaf 0xe7dc8250)) (.fork (leaf 0x1b235464859) (leaf 0x16c6d129c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 61 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 12 7 (by decide))⟩,⟨(low h 103 [104, 101, 111, 119, 71, 39] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 9 0 (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 15 7 (by decide))⟩,⟨(up h 108 [106, 100, 44] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x7)) (.fork (leaf 0x1aa2744a893) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc7d8830e)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xe2dbe37a)) (.fork (leaf 0x1ea3646a895) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x124818)) (.fork (leaf 0x1b633c668cb) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb7d68236)) (.fork (leaf 0x1622bc56891) (leaf 0x13b846))) (.fork (.fork (leaf 0x13224444809) (leaf 0xeedd63aa)) (.fork (leaf 0x1ba36c6685d) (leaf 0x17aeee2a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 6 6 (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 14 4 (by decide))⟩,⟨(up h 106 [108, 122, 74] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 11 0 (by decide))⟩,⟨(up h 101 [102, 103, 109] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 17 7 (by decide))⟩,⟨(up h 110 [109, 102, 46] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1548f8)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13623445883) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xbbd702de)) (.fork (leaf 0x1822c457891) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1622b41882d)) (.fork (leaf 0x1422744a81d) (leaf 0x133836))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xd9dac248)) (.fork (leaf 0x1a23346588d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x6a054)) (.fork (leaf 0x1aa2d44a815) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcad8e240)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1722a453889) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe45c1380)) (.fork (leaf 0x3d06e0d81aa34862054) (leaf 0x14c8e8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 3 3 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 11 7 (by decide))⟩,⟨(up h 102 [101, 104, 70] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 5 (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩,⟨(low h 106 [105, 108, 110, 98, 122, 42] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2b3)) (leaf 0x1da3946686d)) (.fork (leaf 0x19e27c4780f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc357f2fc)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xee1cc33863)) (.fork (leaf 0x14227c4e821) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xdf5b736c)) (.fork (leaf 0x1a233c66851) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x15222414809)) (.fork (leaf 0x1b627c4e89b) (leaf 0x105603262))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd259d338)) (.fork (leaf 0x1ca354668c5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb2d5e2ba)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0xea5cd252)) (.fork (leaf 0x3e86f0dc1b63284d05a) (leaf 0x150870))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(start h 1 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 5 4 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 13 4 (by decide))⟩,⟨(up h 104 [103, 102, 40] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 9 6 (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 0 6 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 5 (by decide))⟩,⟨(low h 109 [110, 111, 101, 125, 77, 45] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1568fc)) (leaf 0x1d239471865)) (.fork (leaf 0x19a2744680d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xbfd782ee)) (.fork (leaf 0x16e2d459893) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xee19c2b847)) (.fork (leaf 0x1be27c4b88f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xdcdb224a)) (.fork (leaf 0x3b06e0d019a3286204c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13225c4a889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xced96242)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1762bc568ab) (leaf 0x138840))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xe75c7250)) (.fork (leaf 0x1b235c6a899) (leaf 0x14e86c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 4 4 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 12 6 (by decide))⟩,⟨(low h 102 [101, 104, 98, 110, 118, 38] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 8 6 (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 15 6 (by decide))⟩,⟨(up h 108 [107, 106, 76] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc758723e)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xe25bd24e)) (.fork (leaf 0x1b635c69853) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xbe15c0f817)) (.fork (leaf 0x17627c4d88b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xd5da4346)) (.fork (leaf 0x1b234464889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb6d66234)) (.fork (leaf 0x1622bc568a9) (leaf 0x126645274))) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0xee5d5254)) (.fork (leaf 0x1fa3746d8cd) (leaf 0x1528f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 6 5 (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 3 (by decide))⟩,⟨(up h 105 [107, 109, 41] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 10 6 (by decide))⟩,⟨(up h 100 [104, 108, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 1 7 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(inc h 17 6 (by decide))⟩,⟨(up h 110 [109, 102, 126] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1558fa)) (leaf 0x1be36c6789f)) (.fork (leaf 0x15a2744888d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xbdd742e6)) (.fork (leaf 0x1822c456891) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x10d613266))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xdbdb024a)) (.fork (leaf 0x3b06e0d019a3104604c) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2102202402803004)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x121892)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ba354668c5)) (.fork (leaf 0x1d22c454889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe65c5250)) (.fork (leaf 0x1b235c63897) (leaf 0x165ec4586))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 3 7 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 12 4 (by decide))⟩,⟨(low h 102 [104, 98, 110, 118, 70, 38] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 8 1 (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩,⟨(up h 107 [108, 99, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x2bb)) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1a224446889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11f80e)) (.fork (leaf 0x1722dc5a899) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023f44087d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xe05b9370)) (.fork (leaf 0x1ae35469893) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xd45a1246)) (.fork (leaf 0x19231c62889) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb4d62234)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13a844))) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x12a8a4)) (.fork (leaf 0x1c23746d8d5) (leaf 0x1518f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(start h 5 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 6 0 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 13 6 (by decide))⟩,⟨(up h 105 [106, 107, 73] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 10 3 (by decide))⟩,⟨(up h 100 [99, 98, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 1 3 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 17 1 (by decide))⟩,⟨(up h 110 [109, 112, 106] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1578fe)) (leaf 0x1d239464869)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11e80c)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xea1cc2a853)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x110619268))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12681c)) (.fork (leaf 0x378680cf1943184704e) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x14620c11803)) (.fork (leaf 0x1722644a889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xd0d9a244)) (.fork (leaf 0x1ca354628c3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb0d5a2b2)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x129822)) (.fork (leaf 0x1f637c6d8d3) (leaf 0x14f86e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 5 0 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 13 0 (by decide))⟩,⟨(low h 103 [104, 101, 99, 111, 71, 39] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 9 3 (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 16 0 (by decide))⟩,⟨(up h 109 [111, 105, 125] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x4e01c)) (.fork (leaf 0x1aa2744c895) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x120810)) (.fork (leaf 0x1f62ec5983b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x14227c4e89b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13683c))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xe35bf37c)) (.fork (leaf 0x3d06e0d51a43104a054) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b627c4d81b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xd7da8248)) (.fork (leaf 0x1b63346588b) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb8d6a236)) (.fork (leaf 0x1622bc56831) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19224444809) (leaf 0x12b8a6)) (.fork (leaf 0x1ba3546685d) (leaf 0x1538f6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 7 0 (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 14 5 (by decide))⟩,⟨(low h 106 [105, 110, 98, 122, 74, 42] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 3 (by decide))⟩,⟨(up h 101 [102, 109, 69] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 2 4 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 18 1 (by decide))⟩,⟨(up h 110 [106, 102, 46] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x2726443888f0535225e1de8446933b110c4ce889705dd271e0e6844c938b0b8422049c3876a11224e0c1df089926fe14e8885137b0a9445b49bb834a06b422b49b9852210fa4dbc05100a622c24dac185030622c24d9c1a7035e115a4d8c3a9075622da4d7c385025611124d6c447078613441e24885853a221414c49ab877e111a4d4c41b0895269e1f48448934b00dc03149a387b60f7445b49a188920fac26183ec933f0c1c22c499d85d6110a4cdc19f0936066a4a5c10112952666202840d08b1265e4638938932b0c44187845890b7216c45a499386fa22ca4c8c14d0892099c4c0498f8ca619a24c6c69b01a21a724c5c177131306dc0cc4987878e111a4c2c88311120a7a466c7e7119a1fa24c1c48f01c126061bd83ea92ff1db40ab876e92fb05040e5497b8ea21d724bcc79911961e6a4b9c80112e525de0bb81c692eb127c0e748cf919e202a4b9c8cf101125c6209816b088925be0e8848d038d25ae4b5829e92db038c24580de92d712dc1504969821a0dac225496783ba02bc0e6496585f20bf422c4963885206624b0c3a109720e7a4afc39109aa0e3a467c805119e201a4aec299097e0a6a4adc26d0515256622082df09920b7249ec93d088d255e0c784970321255609b844492a7022c15e844a92a3072c226494f86b60e424a6c30d061e24ea4a5c0e70922038a4a4c3a5074622da4a3c28f087d25160bb894383ce071a4a0c4030812116249dc3d3127524fe1f983ef08b124f645583c312770f5c45b493980e601d445a4937838e24d60a58149116124ce1ce84449157111c1df88ab078524c60a38145116124be412883491b7236c376492d91b61baa495c8db0dd124a646d86e691cf239c30b492791ce1852492c8e70c25248e47386109243239c30748e191c2182248fc8e10c0d2476470860492372384301491991c21802472c8e50bd5245e47285e8922b23942f3491391ca1792488c8e50bc5243e47b85da921b238c2c2490b91c6160a484c8e30b01241e471857e920b23bc2b148e991d2154a481c8e90aa123ae475854491bf23ac2a148738a6a21cc46f8526920321cc29148ff8876010247ec43b005523ee22483e509b20fa243ac44305ea12e417948db8dc622fc37248d58ab6157446bc2450076111a472c5df117a1782470c5fd0bfe23761618093088523662f684850bdd239e30588c50c1923d62e585c90b3e12042d048f980de16d247bc8f70b8a16d447688f711e2238c2e288f90aea16142cb88f711c623bc2e288f90b8e16b42d7859f0b42164c2c188f50ae523b62c4847f0b1523e62da856b08f215b247bc8f711f2238c2c388f10af223b42b488e90ab2239c46c88dd11c2239446b88d5106620c427448d591aa13da46bc8d70a092396472850e91c3238428e48dd91ba14b246cc8d90a79239e473854a91f3238c47888ef11d223ac2cd859d0b1616142ba85770ada15942a9854511f2237c46d85250a4e148428a88750a2523e629a82950a6123de47188f111de16c42d9859f0b4223cc2cb85850aee23d62b1855b08ea1572479c5a10b3e162423d858a90e721cc28888b90a2521ce46d851491c715ec461857c91e323bc476856691df23bc47888e311be236c29b85390a62149429385210a2a21cc28948f191d6151a477c8e90aa923b647688eb11ce1522476c8e90aad23ae29f88c10a8123a62a688bb0a9d239e46c88e30a75236646e88d90a55237647088dd0a35238647288e10a19239647288e7106220bc27348e791aa13d2472c8d70a05238e46c88df0a51236646e88d90a31237647088dd0a15238647088e3105e20b427248e391aa13ca470c8d70a01237e46c88db0a2d236646e88d90a11237646e88df105a20ac27148df91aa13c246ec8d709fd236e46c850711b62374414882709bd237646a84ec91b7235c27d48d991b2236c415882909c1236e46a84ee91b313f446bc43b09f1235621b84ea91a70024258800a91a30024257800a919f0024256800a919b0024255800a91970024251800a9193002424a800a918f00142348006918b00142338006918700142328006918300142318006917f00042308002917b000422f80029177000422e80029173000422d8002916f10f421c8454916b10ec21b8452916710e421e8450916310dc21d844e915f0de400348ad86ee001a455c375000d22a61b98006914f0dc400348a586de001a451c2d1000d22861678006913f0b34003489d8596001a44dc2c9000d22661638006912f0b140034895855a000a449c2ab000522461328006911f098c003488d84c2001a445c25f000d222612e8006910f096c003488584b2001a441c257000d2206119800690ff08c4003487d845e001a43dc22d000d21e6115800690ef08a40034875840e000a439c205000521c60038203000921be0038201000921b600381ff000921ae00381fd000921a600381fb0009219e08e800490cb046c0024863820e0022430c1050011217e04c800490bb025c002485b812a001242cc0810001215e024800490ab011c0024853808a0012428c0350001213e0198004909b00c4002484b805e0012424c01f0001211e002801d000d2116002801b000d210e0028019000d21060028017000d20fe0028015000d20f60008013000520ee0008011000520e6000800f000520de000800d0005) (ReplayFast.packedGroup 6 0xb248bc9171211274e48b85b913a627642e84921922e24844eb85ba919b23344824a878f821f3a542c7c30f992a0e3e087cc95031eac3db4a7f8f561ed253ec78113a929ee3b5877894f31da43bc4a778ed61dda53ac7690eed29ce3a8875e94e31d4c3ae4a6f8e6e1d12536c7390e8929ae39c874694d3277439448db8d76236a533c6bd11b5299634c86aa94c71a5c3554a618d321ab252fc6710d05278e4f1866093c3278c32f49098b72248248bc9171212164248bc58d0b4d24be407892e922b2034497491f901e204a493c80d10252406480864891d7240432349e39202278c3254923924618ba480c90111d6249c48f8915122e17e2480c9230c65276e4918630925f204449748cf9006233a482c7f3120927ee3f889fa919b1f54466491d8fa624724eac78d13a9277e3c589de92f31e244bc89db0f2525e64bc879c93bb1be44ee49258dee24924f5c6f513d5232637988c891b71b2446d492d8d8e24b2495c6c5125524a6361892891bf1a24481c67511ab199c489c651122318f448cc91b0c5124862e789d29237276448d8921123217c42e689109237186430d49d98b6e275e2c685a2920f148448348d38a3e241a497c92f11a6275c40d48d391a6208a497c92f13b2275c40c49d991a62082466c8cd0fca27643ee48cd919a1fb248ec91d0fc627643ed491d919a1faa4eac9d513b61e5a4eac9790f41277e4ef89db0f29277e4bc879e93bb27744ef89d50e09277e4ef871093bb277438e4925924a24744ea8702923b277c387492593ba1c6a4f5c9eb124a2754380492593be1c324f5c9dd0e31232646489eb13aa1bfa4f5c9df0e1523264ee871691b7236c46489eb0da9232646486e0925b24b449289eb0da5249646486de925724ac49289eb0da1249646486dc925324a449289eb0d9d249646486da9247248c49289150bea2472491c6190c3d274e4e989231236244c2f949d38c321872483c90713a6235448188df1202278252ec7df03761f824cfc3d507a2267c49d4937889a079449b487383ca21ca452c44105f6229252dc8bd011e020a4a2c945089929660aa847702a5295e22483e509820fb252ac44d03a212440e5496192c21112461c8c30095294e177844294a30bd42214a4f839e1132526c1c70899292e0e8844c94930bc42214a4785e6110a522c2e7088122fe45f835894870e6422248d191a207e2520c28d087d28fe1e0844691ff095447f4a3d917e042251dc3c3088d28e64608234946f232c20a4a3587421112519c39b088928c61f68448945f0f942244a2d87ce1122515c8bd010528a646282d2944f018421f4a2580d610fa511c063087d2886032843e943f01a421f4a1d87d6112250dc09f0881286645e82ae942f04cc2224a1585c61102509c2dd088128461728440941f0b7c2204a0d91a210d2504c1390889282e20c844a93cb072422648bb917608da4fcc0270432110248ac91513f2174c2ea85cb0b9223d44f289f90ba6172415385ca93cb10fc03c85b50b7216944f288ed8b12162c474c27f089127e64fc88e90b6a23b447485b5141627e450489e50b4e163448389d311aa240c46f89e11202147c2368520941723a42da89f9087e16842d28a0913c923b62cf85a511da2792504c589009e162a503c0ab01fe03a2502c09d0881280e22483f504de23ea500c127025222c24ffc44907c6135c4d349fd8c9a0bfc32749e193c214ca474c8e90b79241648287fa93f724143fc49f991d216fa46ac8d50abd274e4e9856e93ef0bb422149f58e7604ec39e49f38d360cc434e49f18eda0f643b749ef935e0f924f6c30b015222dc46388b493d71b341ab86ca93d31a9c34d84930d39279e39d83a70e7921ce08b8192939b25244e688b6921f067c24c819891f30f541e884589287250c22648f38486091c21f806b08d6019a471c20d072123c607980e091df038447bc0bd017622c243fc253053125be4b7844c90f321e443f838e9217088c112890d826a1112472c8b90411254e0448953088123861d983b11165239e39d813f0e79236622483e709b60f8a4f1c9e311b2239c47089170bf62394486890b11ee23bc47888e30bb617242ee858911e623e42c585890b9617242ad855d00b60a1421f48f98ac615dc47c858b0b960a4c2b648f98b0a15cc2c185990b5a23e42e0490b9216164c48788f50b51243648788f5121a16b42e188f70bb9236630c862293c718dc31a89e30c4a236431349e3922e17dc48f892711d718643104917922e23ac47485c313c624342d748eb8bb223a42de85b50bae172c24185c891d3278c2d585a911e62796484858e93c724244858594921324244f189e511d223ac4f0887293cb23542b049e393a615c24f0c9e10a5e089c29849e1888a278429882250a5d27862218531005214ba464c6d711921b624efc707118e1c224eec4490e2626bc38a49db8f1e25c43c849d993b2112c3ec84270fad27663eb81ab0fb124163fb89c10fe9275e40a88d1102d234e40e88d3103d24364858599121a274c47885749217242c4eb88d51209275e4e9857291ab156c46a843f007215724eac6fd02321bea4e9c56b04aa15b24e8c7350e821d0c39d873d0e62127439649cf86fe0fe41058390914b083c17348a9889622a44528418939b0d841cb49cb865e0cb44a4499d88860bbc4ce8881116d)) (q (ReplayFast.packedGroup 6 0x2d2607889b701c12d1e22082f7056e28425a2c03701892b961b28ae492bb10444ae49dd8d36034c34e49eb81c211f40724a61889a076c5964a6594ca298434d869d0d26124c34349b583e626d45264b13816203a248bc5b511da245a4eac9d5162524ae49589ea91d723ac32d4a8192021972589cb1315012afe58987b2924b249455f89dd0e552d0e4928726968324943924ac5838211142148ac4967f03dc22080f9069a10fa515c0851455239616c88e4947b05fc51e4b3d81660cf406f48d595a6235259dc17902f622c24dcc449143a2684071827100aa10fa4efc77f13bd292617d8a4892f3015c02c88b094ff0d9c54f4a7d94fa29fa488c91b1222263c5668638951f2a3c112844296730e041c18b38962b1dc458a877d12f127be1f889ee928f10fc4a384b313712b5e17d8ad696730c6c18c88b2966f279c2224b358e76127439e4b31876a2cc2599c8d9166305042234b2f8282111a4c9c37f13252cb622689e50942293a519c445081e088c5194aeb84960cd419384c7064923a647482710b16245c2da8b09009a167c49048e9887e1684474858b15d5280e2248141088e0ed45014b2b8d0e27cc34786a2964306e40c7849716412ca621f85a115d52bf648e8abd96262af24e8c9d115f92b9e5738446964f07740e94a4788860bdc15f8a46947b0514085811f147927a635489e90d0e1a3a4e9c9d3111622da592cb130f6128361a3842314192c8e11f88b6964306e40c84b1f85060a044594b1d92a6282a46bc03911ad230657788c111692c6e460815d11692c66047818c91bf021c07a80c4917f0df445f4a2b811a28aa4edc44513ce1cfa456c39710fa22b445b4a7b8c9a193c05380a9116926f615189bc90bf031442f80c891a7219c45a4a8f8052089c2224aeb922e248457585b4947f231445b4ae5888e2b9451f4a5d94ba2a3c46987430e9e1cfc53d4ab994ba2ae253eca8f14f925e6547897895a72b4c4ed4929957e24a24f5cabf13d5241e569890711be1ad2492cabf124929a655f8a6891d72b4c475492395a6248a480cad31201244e569890712252c5e4838ad311be1ac2488cad3120e244248dcad3120e246a490cad3120e248248bcad3120e245a52fc9e114bd233652e88cc923b297448e4a8191a62a0253fc8d314fd277e54789de93ab2a3c3c189d4962b234c3d34b1391a61ea2587c0911455229622088a5041e0bec5874b1188822914587c4c513892b9e1fa8ae6961b1a6c06a869c961703c40704b098b960a9c2e44b078f8a2bbc3e34b05920e2b4c48d898f122227f431d4b0383622c060cd84a50339278e01b80391355287e21f8a2108e2287a4d2c43f004a05944d24afd8e5e11143a0874313ea1cc438f872095ff0c8c266832093c32b4c4f08aff0c7225a457e89e295ff23ac4f14969959a1892469c7a302fa1e92569c5ed12a617ba483c90715a610fc10b88d2957f2afc4b48446951f1e1c3c28a8f080210fa57ec92312012bee13a824d11752be60db81a291cb09e411088e495ef27f43134af5822e2bce0db818c95e3111c12083dd112d2bbe210841f116d2bb60b1816708ad252e026894a933b26742254aeb8b9601e42e44ae988960d8c1cb88af141527de4fb844695cf090c4d54ae58976261a4dfc8b7043a26fa570c42715c12b8e220842505762562570c1ab089528f60898a3c92bb094c4ae4adf88860bdc15f887494f71d343ad876514f52b764a488b706c60e5a4b1c2bf12c52b6e0dd8a3295b304f445a4ad785ee22da444c88911060a6a56ac64d014a193a4e9c69b06661a7247ac9fd0c76240a48bc91711ea274a569c8d313f2241a568c7210e612b3e3e284210f8d2b3632680a10c9d2b2e3b681610edd267e4cf8a3708b12b26326830b0c9d28ee339867a91171a6c19a869c93471db44d1876e912322444458a3a91330c9c44c8320958f261c44689aa958b070c2214933888a28cc269893292d31bbc4b486f0951f1e145478786957f1bbc1b486f094f729ec5468a7d0efe29fc4ef8abe93ef0d841cb88ad130d258e22182f712c627da561c07d00fe22d243bc7650ee52206440887714a12b060db81a0946b11144a488b706da28d243dca0f10f6284255fca830f522ae455ec7b115771ef43e44ab9919a247446789fb124e25cc48a494b81e6252a55bc32f116d2ad616a82d911652ace33d868e95630e4c2678394955f06e40cc4aad84820f22555c41104a6088c14c4aa9857e0cb41944aa786ce21f61c8887d072d2a960d4899a9547113405881dd13c92a862238367085e26aa54fc215084a0e4254ec1bd03312a6e22382411525267615c84211415229e1a282d70685290e5218a33114e2672472c20d11c92a660b9817111612a5e043808f14552a56223823d085e2a4e2238367151522fe1ae88be91af235c21f49a5887e03d44d2496792ce1132548c18102fe22c2502c44101ea021c5024a8f82d20ffc2234a8d8ee61dd44bf87630eaa1d5a545c44707e226aa544c43f144a11cc51048c983d602440c6492992522322482c69f0d61275e34f86b493b319dc34549198cee1a42488c9110cd123563158644920718ac31f48df9226237c35049139226240c34649139226235433c49139222244c33549119236244432a491b92362464320491b9242246c31649ed860a029c4f64909838a) (q (ReplayFast.packedGroup 6 0x233c4974a8b86b62a2a4b9c44907ea099c4b94b8987ea2272554c34f06262aa25c3cac7115a261a5c2cb85089124ce0a08aa2910b11142218353081e22124d8cb430e652cd659a89b091a303ec4684aa9857e0cb45544aad87ae2ab251ac445129228d410f8932970b06dc222837b088207cc1f88b85081e2b625c2cabd16ff09fc5bf4b7d957a11f45be489d84ce22725c1c9c116592e0613f8b7f881e287248ac313156e0c7a493c927122926de0f289b7126d2aa619584bd155129ce180830308b1279625389e495931ccc55cc74115892cae5958ab90d46263c4638ac893b7276c3ab4a6983ba00dc0644b6f83c22dba4aec22306aa2572492c9250891219e433810f02a124962038ad8952319cc33d8919165520de3b38772962f19cc4898905112a2c5a591c86f10d22c8a45dc26b117527b64f6864c91831f1446087c6937319344dc864e907720ec41b8a9091b7236c4924a6794ce29a248fc8db14d1233e467891e924f233c4934a99953229ca494ca990eb52b1654c875891d723ac5624a8195022b12496c6b91259290e32c8a4293230fe44c84b0f815a2c3a4bec97d08992dc65b8844093a327442244b5981722d624a8c95108992bee1d98afa91db23b42244aa19542111a515c17b14552c5e58b892892031a8c4eb4907920e24025bec0ef016203925bdc98f12312d2e5a58a4293b71c845bc4a33929228ca42bc85702a12cd646288e6929703b40744917922e24844a5859e936b26d459a89da96f31cc45b94b2b965626343514b778eda1dbc0ad815f08ad2d7e5af844c96eb1adc49649d38cae290a564cac913a52c3e0438b0e92fb07744be49ed93da193a57dc23d15f52dce39f89b4916302d405b88b0935f26bc2244afb862e2bea4ecc98f13b12ae659586a3131e2c3453d4a3f8eda1dbc56583dd147d2dae39f89b50ead224644888c713a52cae33e868716561a3c5b548fd8d662402469c98f0cfa1a3a42ac15510aa234a547ca8f11f92aee5418b2515762ae256fc443069e2b7a5b8c2f7056e2852529ca530885281e02680f1140d2dbe0ea8a4e96db0c5418b88b2918700f403d8159118528661608a1894a30d9c44b48bb863622ea44ec40f143926fe47b8a4c9177094445d4aa184862a82436c86d137d2c6e3b6876f15962c6c4d1489f95ca2c8a46ec35f135526e6182830b116d224634d8b610d3922ae4558891116d2646207899092230d7c573497388920eb42038a1c93f727ec4b948ed87ea0eb44e8c26716c7102c50e4b4f969e2d8c4e84b5d96ba23b44884a5d969e2d8c52e4b0596ba23b45824ab996c62ae2483c8ed16ba241a539cb4f14e525ee5a7897a922723b45ae8912962f23b45ae8b16931f2d744c74a5f96ba297a4f0cb5d13c219c434248cf96c6233a4b9cb6312e526d65a7874c958b2d743374a4396ba19b254ccb4f0e9d2a861fe8aa0956f0cb455b4895931a1a1a449c893112a26a24dbc44d12de02d449a4b6981ba11245b489b7153226bc4c44a99936e2da408b8a99009a1124029805101b6036406e80d704fa290c19d8341067e2b142268937165a2b840f2898b1382062c0db89b5149a12642238a7107e20d9c4fb88c913722b1c43e88b715ea2374047819315de282c44f889d14a20caa521c9b700a6014406d80dd1485294614b8a5096d71a9433989d896d326dc06e80db00a601442248445081e11340f289b5149a111c5388ad893af275c4804a9980a2014c2258a9901b603745304b67881e2b62521c44d136a07945218446958b0cec1a0899b033e066c2228ac5037226bc2078443044622124dac44d03ca05044da4a4388920fc452b8b31149926de0bd8179136d22164428a4296330d9c58c4b658e5a2cd43974b638ffa07b43ff4b6181aa034c45a4b5f816229825aec663016619925adcb250f792416482892896b303fc079804d03e603a2594c37b135e2a74222491b91da16d4584891a924323b44908b2892cf2d04399495183d205040ee89510952259a558c17514c124865848920947705d40f98aa49633111c1f8898691cb0dfc4724a919522045c58c4abd81de02c40704a3f82ba0f6c51f492b92021a8c3594a1f887e287c51283fb13c52406480892a92532404494492d920224b2533c90114cd236e48088da947f28fc45a4adb836e2b6a521c445081e290a468c1d711a129c60a183b5088d21560aa8855029d2746390873513a229ac3a78a710eb229d43b28a7d0ee62a0c4ef8abd1571274639a89d093d31a9c4f489f3147527364a489cd04262ac2524c443043e2922460c19711812aae1aa8aaa94230eec1dc8a0a95b311241f8837b1341239e39d873d11ce2b62522ca45096a28425abc44907e22d4a529c21f05f6294a591cb23088d2d5617c82fd1281217646388b6963b2bbc58e48c1832a2302484c90900852bce57981b710ba064a49ec24f05312c8e591893c95cb111c1e98ae496a711242038980921b1114504846f121926c639d89b10e7928a615a832d05ee28a2480c6c1167e1afa540ca8112022d4432149019202196a5a8c64d0c9e18ec2448638969f1d2c3a481431386111a431c0c510c6031a425c0ad02f62c3a50dc44113f203d450d484d909a212c50d4ac182ee2b025a6c27304ee22ca45dc23b11752d2e31388d50882195c32c8acd0c72240a4c1c98301c5) (ReplayFast.packedGroup 6 0x103c4c04a5b82ee07cc52d48c582ee231252dc0b1164d2cee59d8af49493294c2638a48919f249c0fb88ce964f05045934bab82ee2eaa424c4430c7227f45384b8195aa2dd249bc1f5134d252e07e894a907306cc0da8456907b20f441c844d02fe24da42ac85503252a5e0c08a9694db076c0b78a4e94d729ac5368b650e65240e4908902969f2d3c4c54a718c86274a4bbc9c314ad261e22383ad130d20ee0df883a95ff0d541298afe922f1a4c3534a55889a07940a08a5494530afc5144933889a07cc0bb8933122d2de6222872d13ce2de243fc35510fd245e48b8977016211324bbc44708920fc40db844506f611340f9897714e22e025abc44904fe0eb45ab4917889a05dc0f98199121e067c48b844708920fc457089af089a05dc0f988490176023c52d895512ee2cb4590844b14e227041b38aa7158e2c72424c44d109205dc0f989b6922f113431c80b1089a07cc0bb890f0e3e1abc48b89e1033211244748ad30c8626543408a65123e111c1f8827f0ef6067c5708849135e1f444de876112ee2cb449b8a71143a103c4e08ad30c86265422383f10e3e1d543dc87ef089a111439788731192061c343844b0f5a1a4c1b38aa715262c644f48ac7170e2c1c5778a1116ea267415b8b410882189c52e8903156526f6223844907e209fc4d783ad08162872436c86910d621b2566c63b088611043138acc964f07945934ad992ee1132572c44d12ee270c5724975889a07944ba493392661132526c44912ea293422383b515b12a761d68447076e2a8a5b4c44916d2101c2228a9d088e26f4026843f07ea22ec1d688ed12ae298422580dd04fa28b44cd8ae1113e036c4ab80dd1705227e44f8a91154e2ca44c983670422110c1c782c105b62202548c1b117362a442214b69953a111c22483ad01ba11345b48ae5088d2da64928444937b036c06e8a610896255c4768a9d137a2da421f4ae59726262a4dec449088e0eb44de8b8315c92d4e22483f916a52a7606d80dd12ae11340f28974941f283c22049bd937a2e8a476c95701ba09f447684450892101c54e844717520cfc59c8b3308992ea606d8ba901ba255c54e8447138e2262599cb33154522661a8825311312a764768925088928b6224833b069e28b422189af153923b606d80dd12ae2ea45b4843f04fa094c1a881b7033226bc4768449088e0fe44e3898f14592ea65d48b69087d2ea606d80dd12ae2eac2238ba908920dec4b94bab889a079c4ba4ba99752255c06e80db089a079c4ba4ba9888a111c4ab80dd11da26bc0db819892af05dc226498f867e2262516ca2d09ba28ba566cacd131d29860b68a60910b111422182231109253e1fe894e92ab296c4aa81b9011e255a530c0dd01b62982507c215141d225e0f68a4e911310945054a19956a2862509c4cb142527264e48889112d2e9e0db817710e52816502844096fb07cc5be497783ca25da5a5c32b16960c8a571c441042a2b8a48bca8111d6248c5698639122e18925d2ca0103312e8e129840b06a209ec14f4ba186ae0d3c0714b9f95c206ec0cf49d795c2266a4e3c1ed12e9279622689e5138d2256226817503e62d7a47acb85033d2c4e0778b1296bb05ec0cc48c9822e2322582cb0516ba1102475c8eb0c9a2a0449186270c4a121c327493b927611025c0cb81089126de4db844c97332e642244b6f96de1132468c16711a12c8e4388b2296332c642234975889a25d45264b95972a111a42ec33510b922ee1d788ba932b265447a4a7b908620fc53d4a05804a2812483c9f91445255e0c48956969702cc0f68a4c928f0a8c4a348838546220c15048d9889209ec20788d8934b09fc13789a491eb23d45a54a9188820d2416b88a4913b11244d78121113a11124cac9d313fa2d2a519c44506f628ca42dca0113152d1607881dd01622d12579c11715e5213e427885a939b0dec4e64a3b86f628ea47acad3088618ec32188f495ab19ec34a89e8924b2494224495582da06e40cf4a17888a285c24d8954952b111c1d98a9494f719343278a7b088227f42218ad51329263e4908ad30c86274c481898f152219cc4898907112a275a5cec1b115f12e5e1098b10973711340bb8b9b025211340de81f3172d24961d68924973711340f98177037a06625ccc3ad13fd2d9e5b38448922b090448a4b97889a20ec4db4b95875a10ac1ea8b18972711244d783f113412e4617d8a1492770f5449d4a7f87fa29fa4afc3fd042a257a4cac0a3116924ee1e8893b04262652471c37f11c52e3e02f885e955b0eb455649ff8892102c13d89fe96df05dc5b74a97816a2a5a47ac8f512d2274a4e2c7d1123926564ca89c49377078c0f089ba953f264c54f48a39136228c19148c583ca2bd25a7c0b5016e28025c6cb3f0692288a47ac8d513a623d4521483b83ca20ea5b0c6a312592176199885d16c12b265a08ac894bb1ccc535897b0e421cc452e8b8d169e1cec39e88c50756268a5c6c73314d625ec3908b4f0e622b2c4738a5c948310fc10882a514812cae3a08a98962f24144f98b1693db07cc2264b0d95c206c41b38390947728ec2224aa582ea2a92445c88b161a27b25c2c44d03e612942268b8503ca270c4b74ab391fa19cc3438a4315662caa4fac4450e5e27d45bc4b8b92760c2447c4b85970a11325bfcb7f089124be124832a919f)))) (q (q (ReplayFast.packedGroup 6 0x240c33d8ad510822b3c5b08b7b13b2299c5a08901125120fe0bb8974925325ec4944ae5924a0f2c572844492531d54223876112522b1441f4a7f8d5e167c5698673150229fc313892115aa2dd438f8acb16fa16d421f8b091236235452d8755158a23e42238919123e2d043908b4315322c1455e82690fa211243bd89c3159e274456c8ab113221eb43dc8a749387111c1fe8abd04d2270c224844707fa0d9c0bb898b13ae26bc4e9888a938711144c089c315b1222e5c18b8691ab189c46a867311162b3253fc8f9087e296c2238a7f12be29024e8c17708922a744e88b53148326bc5c0c98b08892b2e0f98aca96c319cc2cf89210cf61a1c3478ad315022b545b08b81148229ec4484acb887e110447c8acb088e257c2228a7f135e262a565c1dd0282279247cc895089525364a688f894eb1d8438f872f088a29d43b6876f159625fc1ee8b35125624a25c0c67316f62e0248cca81123125fe4bf84471082277458d484b889a07cc2228443087e212c4ae884b12f211241d6843f07ea1f4422689ed01621114496844316de05dc396859f15a619cc5408a4315aa1abc5ba867b0c722df43128903088227f447e89b114be2a14538895f13e2225452d81e5107a2e0c59687ad0ef61d5459181d9157225b44f5890f14ee1a1c07580c1018629f44ec88390d36230c48288c113ea1d5c41b89df164a233449389fb123a1f243dc8b5a909724b42cf8ad30ce62a0452189ed0d5e297c56a8b75150a113405889790e5a111433d8639088610fc3b088950f5a11243bd83f51096110431289fd12be240c47e89b114e2220c221844512f211344f680b1125a212c396859f15a619cc5408a4315aa1abc5ba867b0c721894481844113fa23f44d88a5f150a29c421f895f0ef622543d687610fa2079441e817714b62cb43aa81d9157225b44f5890f0d0e03ac06081b3036a276434d8b77120a21dc4fa89df0eae1d8c58a8abe910716d4441822316120d54133840f122621b43dc89f50fa22c1c4e9817714d629d444e896313452afe3d78abf0f722a1a425c44d13da2af4499844292db00fc4b6492d889a02c4558844a93db27b4222844d03ca05dc473896e94e729cc4c34b8196c22e04496496d81fe02ac4b6495f86ce10944af49b3936620e40cf4979888e296c226496d93d625b44bc884b012202fc067488b911626345c58af716092c9e0bb8b26910710fc1118267081e220a4c6c98d1115220e21f8883128d222e343868f1256222c47e4a4395a6290a543ca77162a29f43d78a870f761f2c532483f907e28fc53a4aaf816207cc0bb8aaf15b2052c58b883b14012c5e0bb8b1703e602c42248b7307e22abc4d789d3088a2dfc5854b7394b6111a4b4c969124124a64d8872112521cc453e8b7315062a3457e4a6b93ce29aa538c9e7165522e645c89be92d325a45384a65919a299253aca7510ee29f455d4a6594ca249a57ec8cd13be2bf44934a65923a27ea57ecafd13f52a16396844513ce29ba55fcabf0f7d2c965928a8494f31d9453c4a638eca1dd24f0c9e114c5246648c8a64919b1fbc46649fb8fde27ea434c86910e129ce1e88a729283250422548d183de234256fcadf088525464a8844c960b2c1446ac92111a92a8e4bd8a7692830d9420f8a0a922b01e451b487190e224524dac9b508912de63908b790ead26d61f889b4962f2c5c0bb844c962f11340f28b171736111422688e712dd2cbe570819e91cf239c5974b1783e61132564c71f088a1cb44f38ac890ab22d4088885491cf270c5b349cd87e22732506c431141923460d788d095432cc45504b658c4a240a546c761151a2d943b249298ec229e453a876512fe1d545624b6594d62d944944ab98e5a11144d88ab893eb1c8c39889f490831a74199869a907f20fc42088e69573279c55c4a0d87ee2832497c32f125d2aee4ef87ef157526d622483ad13692e2e5bd898c96a327cc5b04ac58e422d0c5624a4b889a07940bb8a4a92a302bc4a84b37817a02ec500498d931a24aa5cbc441084a2d1c56b8b97116d245e48b867315a9284e2208ad7116e084c50949ef93de112247dca2f11f626bc4c58444911322242254adf85ae2b7a473c8e7166d2a665958b651531290e49088490c4d2b1655c8ac516cb2d94398494f9326253c45949d187f227424e9cb3115b1248649089d314862d4448148fd96f624ac47e8b81931a2e02539c3d514e62e2a4bec44d03ca25f2571c34b15c52a2e1b383f1072d28d6222840714692e0634389d8910b09ec4424a5f94be2e02562c743158924a63a1892895331d0c54c4a6b8e8224a25a1cb430e692d065a08a6a925b1a9449648fd8d4a23f2475c8eb0d01278647589e095032a0433f491995022782582cb0512312356582867c9243248446a4ad392422b4a50ccb6d143129465288446949329242214a6d94da1132506c42d14192ac6558844c91cb111c47288e1151622ca5c0ca651701236e079898297032e0446d49178d0e27cc48b4a1394261102489c913162d2916522844091bf00dc0ee80b511bd2e3e49c805d171d24fe224893f12822682498c44d12622a8a528c42f14a126d6224840b13412eae5d5844c937f26fc2264a35888a0dec51a49f593ea26d45b94b319662113250cc8b3056228624aac1f3033121fe205887e9427284c50a49818892) (q (ReplayFast.packedGroup 6 0x111c59b80b908920fc4435837b02ee25dc4a14ba5888a23140bb89430122052c5d24b37889a07cc59b8aaf088624cc55e4b378d5e2abc59b88ef112a1ee438f863913e61a1c4f0891f08821894491884911d6245c5ba8b41088627f43b08449088e1d543bd844b15c610bc1b384250b42240c469892b158a25ec57d87ad08961d84567899d13be111453189e713b61d8a57dc447089607cc57d4b37889a2cdc43588ef088e28c42228449075a0fc40f9817715f2112c4eb89c916ae2aa257cc44915f228ec5b14b3790d623bc2238a31088a06dc0bb8895088207cc2238449075a0fc4225842f06ce109459b899d170d2cde4d7819897232e442204b81935e0dec5c04af983e62be459b88f094631124203837b07e20eb451848ef94b611325abcb57088a11241d680f3155e110c205844d13162e4c4774b57924a2d5c46d486b90d611044e389d503ee26a455289c703ee2eaa552c447089a0d9c22483f1085e02e455289d3088a26045b3827f11b52eae22680b9175526a64358441138e27540fb844913522a6c5578443089a02e40bb8ad913a6052c4e48a0114652a6e22383f1085e2abc2218a9b04820f7c1f08a51089a221c4478b5912d526a64a889c694672e7c51949e5889a077405889e4938f21ac22089d50892271c4d4844d088e0eb455681f7155e110c57081f715512b864e48ae1156207dc0bb899a95632ac451a49a9889a21ac4d489d5138e111c47a844703ee05dc5c28b2e91eb10bc1b381f708822a94557844508860afc15c8367085e11040fb835502ee23d450588a110ea0d044998abc9393111c1b383f1085e2e1c4d7837b1316111247ac441035223d2552caa5133a05dc4eb499d933a2e9a4d4c44d10d611045578443089207dc4ea89c7088e10bc4d489c9009a25240798ba1088a21f40bb8b85165d21f61bd844706ce0fc42178b8710fa2a2c5988add13962bc41208a51110e079452c8b3106560b044708177022a22e24a4c1f701660cfc47849c9888a0dec223836707e20d542078223139225245458adb02ee2cba4d4c1f713aa11244e389a902ee275a4d4c44706ce0fc42178177131606dc4d788af13a62e1a4e3ca5b08992aa65578443155224cc4e348ef931624cc094812711dd21ae4358aaf088626a417b89d5084a0aec0fb8449089a258405c8447085e0fc41b38b5f133a282c5d3889b13a611141bd8b7f13060cec1a08874930703c44c14b5f83ee11340ba8b5e90d72abc22189a913aa1ee4435886f14522bbc31c88410d0e2784567842513fa07dc38f877b089211345378aa90d5e24cc48f89c70c4a2b8c49185a110922b4c481891711a62d444958b41152a2abc0fb89a9089a29bc221817715fd2a562238755152a10bc1f88367075a27c4562898711c62a4c55188bf057e0cb41e783cd11460c941ab831d167922fe45f84170f5a277c41b8ba716f12cf659e8b46938f02c44784aff857e2bfc05889c694df2abc22189a913aa11340bb87b910d621bc5148aef0c72210434389e1159e27f40fb871f0ef61d845d384450e5a279c56f86af1266247c537895f14b611324afc4470eaa257c2d08a4315a6245c5ba896715922cac5af87ad13be298c3b18b6b15a202c449588f116ca234a5d2c1b7174928065008988935326a44e6844d017227540fb844912a2111c21789d3153527364d489d503ee27342244b9184262e424e6c44d017210944b08447139a111446289450122052c42d4961889a02e45d5490d836e045c48648af817a02ec5d248a9916e0d8c4548a0b15de22bc5d38960955b10bc1f88367155926a622689a914b6111a4d4c895155e27540fb844915f70fc4212836711c60aec2178a0b089a110c1aa8afb13520df41bd8993156a2db422282c1174e24bc4a08aef15ae084c10d8879110228e24d4cafb084a10bc15d8367135205f41f8844d15d22a9c45b8ab704822d2c1608a5b11c92d2e1248355125e2d2c449814111c9275644a844a955f2abc2264b63889209fc5b149db8e5a276a569cad311d5277e4ef89d5150623345ad88ce909711344258177159604840db895496b72d6c4e289fa9097212c4b4844d03ba292e0a08a4a909707cc2264969887e11144b48449089a111c0f9884b02ee2254058844b13a62e0c5c48b0307062442425c44d02ee2b2c42581b9121d25a62218969037211340bb890f159525a60f9844c95a72b4c4b48a42938b1f244e248cd8fa22332595cb2b14f125ee4bd8a78920f241c21f4b9d83e62e725c4cb8908912376223842f11b9244621f844707ea1104121834b057624445b6831f065a22ac10788a512b62ad25cec17717392446223842f076224425cec12117392c0e565843f160611241fa889c95972b2c058844c917f22fc50c4af9835205b457c4acb95961132500c1eb025228040488b3a956305dc5cf4acb959607d4558844b087e23e456581f5089205dc56c897515412b2e0f98acb14fe112421f83fd13a623ea53fc44904ce10fa565ca5b088d2b8e571844092b710fc11c895a91f307cc47c843f159629fc41f844706ce1d540bb844907f209bc3e8877b0e3e167c569867312322a0456c8ab11706274c0a588e70f5a2b1c58c89ab088a1cbc11d8ae513ae216c4c589cf117a2a5c58789af0f722a7c4a784430c72290c34389f7170e2a9c31382891372) (ReplayFast.packedGroup 5 0x29542248937088e07cc4ff8b3113c924de5cc8a5497272e4c49b898a969f24942228449036e0eb444a81f7169e2e0c0cc8b2716320f2c5c94b4f83ee2d3a52ac0b114aa07dc0bb8b2d149a06dc4874b2d889205dc59681e512de22545c18a6d16622a4c4f188891499278e425844903ca24f40bb896f16620504223889517060fc41b389e30296110407a8b0b1702260450e844512e2045c5d388c515e6216c4cd808f10b22c340658a1b15ea214c42788b5109a285a444c895084a11240f2817712de2cc40a08b19088e0fc41b381b7174e222445689af12a92956425844914aa02c44e981f314b62b6441e8447166229345a489ef16b9274e52a80b1089209fc42580f103e6038252ac44904f62954223844907e202c40f98b8113a628ba52ac17703ba2952579c1e515e524364868444912b225422548b3816207c40f18a4e968b01d403f8ba291df23bc5a24889856e108444448ef91de212a593cb4f164d24f6477884a969b2d3449e88b2941f11041a48a0e944701b41538a22952727040ee8a93111a2c62575caeb10ae225a539ca73088d215e0bb844c961709fc13d80e0930326042244a4d81621114224840f03e605dc52684450892296c223884b016207cc585827f13a62602526c1e514992d760db8b5c90a7214c42b4af5888a2bd40db8865108a211c4218117142e282442a886700e204a442880cd11fe242454748d980ee058c036498187e22602477c8ef089a05dc0f9814103ca25ba477c44d03e623bc46c8a21166e2abc44a88690242262a434c441068a111c21782bb10d2110c2228adf116e11340bb81f30886110416b8a49173e21ea45bc4410576111c217834505ae113422488b706ca0dec2128a0d148a222445482fd05f210744cc4a21912a112a46ccb37036211340f9844711de112455788d9009a288459b81b1089a07cc01280f311de11245578177173a2c040f2819f088a049409189bf037623dc5988935145622f419c8341140a111c2178443069e0aec5238a5310d222dc463836512722b9c50f48bd966e04942268935117a1124598804d0376111c510802501e623bc5578a03170a2cdc0d88aaf08860b5c5024b85970a111c2178443069e0c4c1a288a70576291c5298b1f10d222dc4cb88f291b305dc5ce8b01033e11144d781bb11b20d044424a21912a112a479c44711e628841fd88dc91df11340f98aaf088624cc47780b1089923be07880e0966f11340f98449166e26bc1bd898b08892cde2268b37089223bc0f98177036e22bc4e948ef91de111c22483f110d6295a59bc8ef166e111c43588d908892cde2268b37017207cc5d281f311de))) (q (ReplayFast.packedGroup 4 0xa1c46b8b3f0552289a5c0ca55081611225cccb9914a9292e0ee81f7149524de224893703ee29545c08a5516d211245a3893703ee2c4c5038acb01e202c4261893d03ba00dc4778a6910c22aac5d181a70136288c0bb88b316de2bb2555ca55155611140bb899a9703111c5c089b4968f281c49b834106760cfc19c8acb01e229545b480b10892130c44a893d088210945a388ef14d2254c5228a0f12b227e45448b9112a22d1a5c8cb91168a21fc129885d05d20caa5a3c895126e0ce41a08441084a2d1c52a8449140e102c19d8acb01e22da405884330862130c49e8447172a0eb41f8893b136a2c644d689c111ae2614062885f172e254c4638a45141e25644b289f9070e28945618a36940f24dc56581f7140e24dc1a08339159603c452a8b69016211242198431112a24f44a58441084a2d1c5aa893703ee112452a817715392d565aa894b112a24dc19c8341088210945a3833f159603c452a8b69016207dc49e81dd006e23bc5348953141e25644fc890715122e3c4638aeb14252d562238b9507e224ec58c89ad1382235c0628953148a283c4ac82fd05f22d544b289f9127e28941c38914929729545b4893703ee2c4c08180b112962b2c078893d02ee2dbc5a7803711a2237c49889b3004223625a7ca55126e05dc5a78446926f) (q (ReplayFast.packedGroup 3 0x29541d683f1134224dc1c6838b173a2494222884b006e059444a8a3d134a11044ac8b8d116205dc4be4b8d8242008c5c680dd131522565ce844914aa0eb41f889a106fa24942228449126e29541d68895134a11041598b1f1496269a4d2c449134a2e4a5ceca55124a111449b8b9d0892295444a8b95126e2494222812106ce0fc41d6844105ae10945cc81f7098610c42198b81143a0e241bf838d06fa212c0db8ac1026204b40978b11089205dc22082d7112a2dc452a83ad126e24f417e82f9129a25944cf8a73135a232c4e088d7167e02c44ac8a4f12a6218c4dd4b119622285419b82b3121a045c4858b4c967f) (ReplayFast.packedGroup 1 0x1134425844317362932425c84b03e6295407880b101c224cc52ac0b114aa111c0bb897c94ab112452a840b0892)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4044000002000008000008000000000000880048000000820040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4044000002000008000008000000000000880048000000820040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4044000002000008000008000000000000880048000000820040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 53, 59, 87, 90, 103, 107, 159, 183, 205, 230, 234, 242] 0x4044000002000008000008000000000000880048000000820040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
