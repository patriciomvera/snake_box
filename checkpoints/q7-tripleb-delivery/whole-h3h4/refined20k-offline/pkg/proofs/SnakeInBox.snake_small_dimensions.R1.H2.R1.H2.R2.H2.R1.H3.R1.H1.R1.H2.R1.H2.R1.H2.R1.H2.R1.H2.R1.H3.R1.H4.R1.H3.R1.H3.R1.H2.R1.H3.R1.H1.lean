import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xee5d53a8)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x15e6b5294)) (leaf 0x1ee3cc738b7))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x122e3e272)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe61ac33863) (leaf 0xb6d66234)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x10960b264)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x2b7)) (leaf 0x7a0d416825))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x13de74282)) (leaf 0x1fe37c6789f)) (.fork (leaf 0xee1cc33837) (leaf 0xd5da4346))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xfcdf23e2)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x173ee02a0)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x13365f27c)) (leaf 0x1e2344678c9)) (.fork (leaf 0x1da1b42682d) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x11462126a)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1b616c2981b) (leaf 0x2023f44087d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x14968b288)) (leaf 0x1e23a4738e5)) (.fork (leaf 0x15e2444788b) (leaf 0xe2dbe24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 17 6 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 49 6 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 32 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 25 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(start h 3 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 40 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 21 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 55 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 37 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 28 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 43 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x12d82a)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x14d8ea)) (leaf 0x2023c470881))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x12a64d276)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xde1b43582b) (leaf 0xbfd782ee)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x10e615266)) (leaf 0x1622bc48831)) (.fork (leaf 0x1ae15c29817) (leaf 0x1722dc1c837))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1438d6)) (leaf 0x1ea394628a5)) (.fork (leaf 0x19224444809) (leaf 0xdcdb224a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x102dfe260)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x15587a)) (leaf 0xbe13c0f80f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x13866927e)) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61cc31833) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x11ae2e26e)) (leaf 0x1f62ec5589b)) (.fork (leaf 0xc217c2d81f) (leaf 0x1f63cc6d8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x15369f28e)) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x16a2744c895) (leaf 0xe75c738c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 34 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 26 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 23 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 38 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 30 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 46 5 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xf25dd256)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1626bd578)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x126645274)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1338b6)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xde1ac1782b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x14167b284)) (leaf 0x1e639c718c3)) (.fork (leaf 0x12622c41803) (leaf 0xd9dac248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xffdf825e)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x153876)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x13f84e)) (leaf 0x1b635c69893)) (.fork (leaf 0x1de1bc3584f) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x11762726c)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xba16c2a84d) (leaf 0x17e2ec578ab))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x14d693524)) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14224447889) (leaf 0x128820))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 18 7 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 50 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 33 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 41 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 22 6 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 29 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 44 7 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x12e8ac)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xa212422809) (leaf 0x16ced229c)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x13d84a)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1ac3284d) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x11161b268)) (leaf 0x1762d459893)) (.fork (leaf 0xc21642b855) (leaf 0xb215c2a853))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x146685286)) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x15623c45883) (leaf 0xdfdb824c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x105603262)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x188f0a2ac)) (leaf 0x4207c0e81b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x13ae6e4da)) (leaf 0x1c23746d89d)) (.fork (leaf 0x1ea1d439835) (leaf 0xd259d338)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x11ee36270)) (leaf 0x1822f45d89d)) (.fork (leaf 0xbe15c2781f) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x149862)) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722844c889) (leaf 0xeadce252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 27 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 42 7 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 24 3 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 39 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 31 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xf05d9256)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1021041e839) (leaf 0x14b866)) (leaf 0x1fe3ec798db))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x124e42274)) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe61ac31823) (leaf 0xb8d6a236)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x10a60d264)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2bf)) (leaf 0xee19c1b827))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x13f677282)) (leaf 0x1ce39471863)) (.fork (leaf 0xee19c2b837) (leaf 0xd7da8248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xfedf625e)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x152874)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x13466127c)) (leaf 0x1e234467851)) (.fork (leaf 0xde1ac3382f) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x115623444)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x17a2ec4e89b))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1458da)) (leaf 0x1d239c72869)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe3dc024e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 18 3 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 33 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 25 6 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(start h 7 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 40 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 22 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 37 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(prev h 28 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0xf85e925a)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1696cb594)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x12c651278)) (leaf 0x1ce33c63847)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x10fe18268)) (leaf 0x1622b448831)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0xea1942a845))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x145683286)) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x11e23445883) (leaf 0x12681c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x103e00260)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x185703604)) (leaf 0xea1541a815))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x139e6c280)) (leaf 0x1be36c6985b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd0d9a244)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x138840)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xfe17c2d84f) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1488e0)) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1298a2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 20 5 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 52 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 35 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 27 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 42 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 23 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 39 3 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xf45e1258)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xca15426845) (leaf 0x1656c3298)) (leaf 0x2023fc70881))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x128649276)) (leaf 0x1c632c61883)) (.fork (leaf 0x1ce1dc33847) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x10d613266)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x7a0ec1a833))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x14267d284)) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x18624c41803) (leaf 0xdbdb024a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1308b0)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x154878)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x136e664ca)) (leaf 0x1e636c69893)) (.fork (leaf 0x1021c428831) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x118e2a26c)) (leaf 0x1f22e45a839)) (.fork (leaf 0xba16c2681d) (leaf 0x1de39c678c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x15069928c)) (leaf 0x1de39c6786f)) (.fork (leaf 0x16625449883) (leaf 0xe65c5388))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 19 4 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 51 6 (by decide))⟩,(up h 128 [127, 112, 64] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 34 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 26 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 41 6 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 38 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 29 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 45 6 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xfbdf025c)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xda14426845) (leaf 0x1706d929e)) (leaf 0x7506a))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x130e5a27a)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xfa1b43582d) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x13583a)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b21642b855) (leaf 0xda1ac32863))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x148689288)) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13a2444688b) (leaf 0xe0dba24c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x106e06262)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xb615429813) (leaf 0x18c7112ae)) (leaf 0xbe16c0f81b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x13be704de)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ea1d432855) (leaf 0xd45a1246)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1398c2)) (leaf 0x17a2ec5683d)) (.fork (leaf 0xe61ac32863) (leaf 0xb4d62234))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x15b6af292)) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62744d893) (leaf 0xecdd2254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 21 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 52 (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 36 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 43 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 24 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x12b826)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x15eeb6294)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x13a844)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xd619c31823) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x109e0c264)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x2bb)) (leaf 0x15a29416825))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x13e675282)) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1dc33837) (leaf 0x124818))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x12f8ae)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x176ee62a2)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x133e6027c)) (leaf 0x1c234467891)) (.fork (leaf 0xfe1bc35867) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x114e22442)) (leaf 0x1e62ec59893)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x17a2b44e88d))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x149e8c288)) (leaf 0x1d239c728c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xe35bf24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 18 0 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 49 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 25 5 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(start h 5 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 40 5 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 56 6 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 37 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 28 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 43 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xf75e725a)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xce13c23843) (leaf 0x168eca592)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x13c8c8)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x134838)) (leaf 0x1622b454831)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x144e82286)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19226444809) (leaf 0xdd5b324a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1035ff260)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x184f022aa)) (leaf 0xba1540e815))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x140850)) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x11be3026e)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2d857) (leaf 0x1ea3cc728e3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1546a128e)) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2644b893) (leaf 0xe7dc838e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 20 3 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 52 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(inc h 42 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 23 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 30 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 46 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x12c8a8)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xca15422843) (leaf 0x14c8e8)) (leaf 0x2023fc7e881))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x13b846)) (leaf 0x19631461883)) (.fork (leaf 0x1ce1dc33863) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x10ce12266)) (leaf 0x1822c4578ad)) (.fork (leaf 0xee1642b847) (leaf 0x1622bc1882f))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x141e7c284)) (leaf 0x1e639c71863)) (.fork (leaf 0x18622c41803) (leaf 0x12589a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1005f93f0)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x17def42a6)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x13666527e)) (leaf 0x1e635c69893)) (.fork (leaf 0x1021c43786d) (leaf 0xcbd9031e)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x117e2826c)) (leaf 0x1ee2fc5b837)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1468dc)) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16228448889) (leaf 0xe5dc4250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 128 [127, 126, 64] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 26 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(inc h 41 5 (by decide))⟩,(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 22 7 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 38 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 29 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0xfb5ef25c)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xb214424809) (leaf 0x14f8ee)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x12fe5827a)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1da1b435865) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x111e1c268)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xf21642b855) (leaf 0x20238440861))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x144858)) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1962ac45883) (leaf 0xe05b924c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x105e04406)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xb615429843) (leaf 0x1578fe)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x13b66f4dc)) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1d42a835) (leaf 0x123816)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x11fe38270)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1be17c2b81f) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x15a6ad292)) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12a824))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(inc h 21 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 36 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(inc h 27 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 24 4 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 31 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xf15db256)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xc611c21803) (leaf 0x161ebc296)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x125643484)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xb9d6c236)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x10ae0e264)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7a0ec1682b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1428d4)) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xd8daa248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xff5f725e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x17a6ed2a4)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x134e6227c)) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1368bc)) (leaf 0x17e2dc53897)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1de39c578a7))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x14ce9228a)) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19e2bc4780f) (leaf 0xe45c124e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 18 5 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 50 6 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 33 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 25 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 22 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 37 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xf95eb25a)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xa212423809) (leaf 0x14e8ec)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x12d653278)) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x110619430)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xde19c27847))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x145e84286)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15623445883) (leaf 0xdf5b724c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x131832)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1568fc)) (leaf 0x13e25c0f817))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x13a66d4d8)) (leaf 0x1f636c6585b)) (.fork (leaf 0xea1cc32855) (leaf 0xd1d9c244)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x11de34270)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1576a7290)) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422644b889) (leaf 0xe9dcc252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 20 7 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 35 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(prev h 27 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 42 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 39 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 31 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xf55e3258)) (leaf 0x1be2fc4f897)) (.fork (.fork (leaf 0x9e12423843) (leaf 0x165ec4298)) (leaf 0x2023f470881))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x12964b276)) (leaf 0x1ca31461845)) (.fork (leaf 0x1d21a432829) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x10de14266)) (leaf 0x1622bc54831)) (.fork (leaf 0xee15c29847) (leaf 0xee1cc1b833))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x142e7e284)) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x13224444809) (leaf 0xdc5b124a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1025fd260)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xc214426849) (leaf 0x1816fb2a8)) (leaf 0xda1341680d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x137e6827e)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc31833) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1378be)) (leaf 0x17e2ec5583b)) (.fork (leaf 0xba1542681d) (leaf 0x1be36c678cb))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x14785e)) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a2644a893) (leaf 0xe6dc638a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 19 6 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 51 7 (by decide))⟩,(up h 128 [126, 112, 64] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 34 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 26 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 41 7 (by decide))⟩,(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 23 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 38 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xfc5f13e0)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1508f0)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x13e8cc)) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1da1b43584d) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x113e2026a)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b617c2d853) (leaf 0x2023c440871))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x148e8a288)) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15a2744888d) (leaf 0x12789e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1328b4)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe615429813) (leaf 0x2b3)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1418d2)) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf21dc39837) (leaf 0xd55a3246)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x121e3c272)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xd619431823) (leaf 0xb5d64234))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x14a8e4)) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1b62744d88b) (leaf 0xeddd4254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 21 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 55 1 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(inc h 28 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 43 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(start h 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 32 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xeedd63aa)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x15e6b5568)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x12363f272)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xd619c31843) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x10960b414)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2b9)) (leaf 0xda19416825))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x13de744e6)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xee1cc2b837) (leaf 0xd65a5348))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x12f82e)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x151872)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13365f4bc)) (leaf 0x1a233c64851)) (.fork (leaf 0xe21bc3582f) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x114e2226a)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x2023fc4087f))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x14968b514)) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19e2444788b) (leaf 0xe2dbe37a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 17 7 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 49 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 32 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 25 4 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(start h 4 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 40 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 37 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 28 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 43 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x12d8aa)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xae13c23843) (leaf 0x168eca29a)) (leaf 0x20238460881))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x13c848)) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc05792f0)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x10e615428)) (leaf 0x1e22c457831)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x17e2ec1f83b))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x144681286)) (leaf 0x1ea39452865)) (.fork (leaf 0x15226444809) (leaf 0xdcdb2362))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x102dfe3fa)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xc214426811) (leaf 0x1558fa)) (leaf 0xde13c1780f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1386694d0)) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x11b62f26e)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xbe16c2b84f) (leaf 0x1d239c728e3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x153ea028e)) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2644b893) (leaf 0xe7dc8250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 52 6 (by decide))⟩,(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 26 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 42 3 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(prev h 23 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 38 7 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 30 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 46 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x12c828)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xca13422843) (leaf 0x14c868)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x126e46274)) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ce1bc33863) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x10c611266)) (leaf 0x1622bc568a9)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1622b41882d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x14167b4f4)) (leaf 0x1e639c718a3)) (.fork (leaf 0x14622c41803) (leaf 0x12581a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xffdf83ee)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1538f6)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x13f8ce)) (leaf 0x1e635c698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x11762744c)) (leaf 0x17e2dc4b837)) (.fork (leaf 0xfa1742d855) (leaf 0x17e2ec5b8b3))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x14685c)) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14224446889) (leaf 0x1288a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 33 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 26 3 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 41 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 22 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(prev h 29 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xfadee25c)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xb212422809) (leaf 0x14f86e)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x12f65727a)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xda1ac3282d) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x11161b434)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xb215c2a849) (leaf 0xba16c2a853))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x146685508)) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19623c45883) (leaf 0xdfdb836e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x105e04262)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xae15429813) (leaf 0x15787e)) (leaf 0xba16c0e81b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x13b66f280)) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf21d42a835) (leaf 0xd2d9e33a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x11f637270)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1498e2)) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17627c4e89b) (leaf 0xeb5cf252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 21 3 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 36 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(prev h 27 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 42 7 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 24 4 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 39 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 31 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xf0dda256)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xc611421803) (leaf 0x1616bb296)) (leaf 0x1fe3ec798bb))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x125643274)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xb956b236)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x10a60d418)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x63e)) (leaf 0x620bc1682b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x142854)) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xd85a9248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xfedf63ea)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1528f4)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1346614c0)) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1bc3584f) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x13683c)) (leaf 0x17e2e45b897)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1da394568a5))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x14c691520)) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe3dc037e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 18 4 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 50 5 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 33 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 25 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(finish h)⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 22 4 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 37 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 44 5 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xf8dea25a)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x14e86c)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x12ce52278)) (leaf 0x1b633c658c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x110619268)) (leaf 0x1e22c456831)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xbe15c27847))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x145683504)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13623445883) (leaf 0xdedb624c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x103e003fe)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x15687c)) (leaf 0x7e0dc0f817))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x13a66d280)) (leaf 0x1b634c6585b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd159b244)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1388c0)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xbe16c2781f) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x156ea6290)) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xe95cb252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 20 6 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 53 0 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 35 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 27 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 42 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 23 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 39 4 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xf4de2258)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1656c3584)) (leaf 0x2023fc60881))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x128e4a276)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ce19c23827) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x10d613424)) (leaf 0x1622bc56831)) (.fork (leaf 0x1ae17c2b853) (leaf 0xea1cc1a833))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x14267d4f8)) (leaf 0x1ea3a472865)) (.fork (leaf 0x18628c41803) (leaf 0xdbdb035e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x101dfc260)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1548f8)) (leaf 0x13a2340e80d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x13766727e)) (leaf 0x1be35c63857)) (.fork (leaf 0x1e61dc3a873) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x13783e)) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x150e9a28c)) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xe6dc6250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 19 5 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 51 6 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 34 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(prev h 26 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 41 6 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 23 3 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 38 5 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 45 7 (by decide))⟩,(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xfbdf03de)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x150870)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x13165b27a)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xda1ac2682d) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x11361f26a)) (leaf 0x1762dc59893)) (.fork (leaf 0x1b61742d81b) (leaf 0xde1ac33863))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x148689510)) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15a2744688b) (leaf 0xe0dba372))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x107607262)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe615429843) (leaf 0x18ff1862e)) (leaf 0x13e26c0f81b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x141852)) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ea1d432835) (leaf 0xd4da2246)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x12163b272)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xd619431843) (leaf 0xb5563234))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x14a864)) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762744d88b) (leaf 0xed5d3254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 21 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 36 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 28 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 43 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 24 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 32 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x12b8a6)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x15eeb656a)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x13a8c4)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe61ac31843) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x109e0c416)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2bd)) (leaf 0x7e0dc17827))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x13ee76282)) (leaf 0x1ce394718c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x124898))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xfe5f525e)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1776e72a2)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x133e604be)) (leaf 0x1c234467851)) (.fork (leaf 0xde1ac3384f) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x11562326a)) (leaf 0x16a2cc4a835)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1be33c4f88f))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x149e8c516)) (leaf 0x1d239c728a9)) (.fork (leaf 0x19e27c4788b) (leaf 0xe35bf37c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 18 1 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 49 7 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 25 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(start h 6 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 40 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 22 3 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 56 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 37 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 28 7 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 43 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0xf7de825a)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1696cb29a)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x12be50278)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1348b8)) (leaf 0x1822c456831)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xba15426845))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x144e82502)) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1922a444809) (leaf 0xdd5b3364))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1035ff3fc)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xe214426811) (leaf 0x1857032aa)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1408d0)) (leaf 0x1f63746d85b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x122894)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x11c63126e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1ee3cc738e3))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x148860)) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae2644b893) (leaf 0x129822))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 20 4 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 52 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 35 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 42 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 23 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 30 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xf3de0258)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xaa13424845) (leaf 0x164ec2298)) (leaf 0x2023fc78881))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x13b8c6)) (leaf 0x19631c61883)) (.fork (leaf 0x1ce19c31827) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x10ce12422)) (leaf 0x1622bc56891)) (.fork (leaf 0x1ae1642b847) (leaf 0x720dc1a833))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x141e7c4f6)) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x14624c41803) (leaf 0xdb5af24a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x130830)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x17e6f52a6)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x136e6627e)) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021c437831) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x11862926c)) (leaf 0x1722dc5a839)) (.fork (leaf 0xfa1742d84d) (leaf 0x1f63cc5d8b3))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x14fe9828c)) (leaf 0x1de39c678af)) (.fork (leaf 0x12e25449883) (leaf 0xe65c5250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 19 3 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 51 5 (by decide))⟩,(up h 128 [127, 120, 64] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 26 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(prev h 41 5 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 38 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 29 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 45 5 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xfb5ef3dc)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xd214424809) (leaf 0x16fed829e)) (leaf 0x72064))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x13065927a)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xfa1b43584d) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x111e1c436)) (leaf 0x1e62d459893)) (.fork (leaf 0xb215c2a819) (leaf 0xd219c32863))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1448d8)) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xe05b9370))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x106605262)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x18bf102ae)) (leaf 0x7e0ec0f81b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x13be70280)) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xea1942a835) (leaf 0x123896)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x139842)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1021842c821) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x15aeae292)) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762744d893) (leaf 0x12a8a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 21 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 49 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 36 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 27 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 24 5 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xf1ddc256)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1626bd296)) (leaf 0x1f63cc6d8bb))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x125e44274)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x10ae0e41a)) (leaf 0x1de2fc5782f)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xda1ac1682b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x140e7a284)) (leaf 0x1e639471863)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xd95ab248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xff5f73ec)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x17aeee2a4)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x134e624c2)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac2782f) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x116e2626c)) (leaf 0x17e2dc53837)) (.fork (leaf 0xc21742d855) (leaf 0x17a2ec568ab))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x14ce92522)) (leaf 0x1da3945686d)) (.fork (leaf 0x12223c46889) (leaf 0xe45c1380))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 18 6 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 50 7 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 33 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 25 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 41 3 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 22 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 37 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 29 3 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 44 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x12e82c)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xb212423809) (leaf 0x16c6d129c)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x12de54278)) (leaf 0x1de33c4784f)) (.fork (leaf 0xe21b43584d) (leaf 0xc357f23c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x110e1a268)) (leaf 0x1762d4598a3)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1a233c2884f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x145e84506)) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19623445883) (leaf 0xdf5b736c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1318b2)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xae15429843) (leaf 0x1887092ac)) (leaf 0xee15c1b817))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x13ae6e280)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xea1cc2a835) (leaf 0xd1d9c336)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x11e635270)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x157ea8290)) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1422644a889) (leaf 0xea5cd252))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 35 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 27 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 42 6 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 39 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 31 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xf5de4258)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xae13c24847) (leaf 0x165ec4586)) (leaf 0x2023e470881))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x129e4c276)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1b435863) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x10de14426)) (leaf 0x1822c457831)) (.fork (leaf 0x1ae15c29847) (leaf 0x1722d41c835))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x142e7e4fa)) (leaf 0x1ea3b472865)) (.fork (leaf 0x15224444809) (leaf 0xdc5b1360))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1025fd3f8)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe214426849) (leaf 0x181efc2a8)) (leaf 0x7e0bc0f80f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x137e684ce)) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61dc39863) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x11a62d26e)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1478de)) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2744a893) (leaf 0xe75c7250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 19 7 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 51 7 (by decide))⟩,(up h 128 [124, 112, 64] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 34 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 26 6 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 41 7 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(prev h 23 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 38 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 30 3 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xfcdf225c)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1736df2a0)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x132e5e27c)) (leaf 0x1c2344678c9)) (.fork (leaf 0xda1942682d) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x113e2043e)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b617c2d81b) (leaf 0x2023e440879))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x148e8a512)) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x15a2744680d) (leaf 0xe25bd24e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x108e0a264)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x2b5)) (leaf 0x14227c1081f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x13d673282)) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21dc2b837) (leaf 0xd5da4246)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x12263d272)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1c61ac32863) (leaf 0xb6565234))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x15deb4294)) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xee5d5254))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 21 7 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 55 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 37 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(prev h 28 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 43 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 25 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(start h 2 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 40 3 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 32 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x304e31884ff182530be6018bb6985b07643184c2b8ab213041fc83da9853142c2734c278aae2d6a612c63318461ab41244c23849a18ca610c4bd0c75307e07a84450c6d3076317810506922e9260dcb65096a10ec21a4c1981f606fa60bc45316b5305631784510921304e0bd81e298230adc1598b5c981f055c3174c0d96f618242e985fd0c25302e31d85ed0bf23012604c5350db214e2603c5f70511301631d85e50dc21782601c5910b262d6a600c5ff0c752ffe2ba857b0c8d2ff61c1808103692fee34f84c897f30e0c1b14bf7837e1a240dd4bf585fe163c31b4bf38a6e18ca5f8c083036a0d7c1c585950bb92fbe13c827516b12fb613e827b16b12fae129825916b92fa653d8a8a974f2e9c4814be7974e24025f2cba711fd2f8e5d388fc97c32e9c47d4b819702207a5efcb8110392f765c0881a97b72e0440c4bd99702205a5becb7d10212f5e5be880e97ab2df44064bd396fa202a5e8cb7d10112e0e5c187f2979f2e0c3f84bcd97061fba5e5cb830fd92f265c187ea978f2e7c3f14bc597161e3a5e1cb8b0f192f065c5878a977f2e2c3c44bbd972e1db25c8cb910eb92eee5c8875a97272e4c3a74b8797261d3258ec73f163a2e1c3984bb9963a1cb25dbc5ff0a4e16d25dac08305e203025d9c5ff0bb92ec616882c4975f101c30784ee975b0a0c5ac4bab922a245c5d4c529045618ca5d3c8f716ce23e25d2c1530c5d2abe0608aaf01892ad611d8ab504852e8e3b28767163f01cc31a4b838fce2d943f44b7d900a201c5bfc457020e18ba5c6c7f50d0a1fda5c4c82110462e1609481330c5a11843174b8190262db440a4b8f880202ac3184b9d8fa61f4433e87a8974302e43de4b9f973e1f343de8b95173e2e645c587cd17421dfc3c787a1173e2e2c5cb87cd17421f3c3da87b70f521e743c68b9d0ef92e563c9867b0f292e863de87750cda1dda5cfcb9f17422e2c3c88b990f062e543b98b910ec62e3c5c08b8517122e345bf8b7d15122a1c3794b7d96fa1c025bfcb7f0e1d2e365c6871897132e243934b85970a1cda5c0cb810e8d2e3e5c7875497432e2c5cc8b9717222e4c3d287a70f261e543c7877f0f021dd43b7875d0e9e2e845c38b830e5e1cc4395871f163e1c725d0c73f01761ce25cfcb8b17322e5c3dc87bb0f522e6c3d0878f0f022e763b687650cce1d9a5cdc7a90f2619d43ca4b1d963a1c6c5b0871c963b2e0c38f4b8b8f0a2dac3c34b99972e2e543b84b97972e2e645c58b8717061d043a1873b0e5e1cc4395871f163a1c725cccb930ea12e5e5c8875e972b2e545c98b8f0ea52e565c8876097271d245b4874a97231d5c5b18758971f2e045c5874497032e145c08734970b2e245c2872497132e345c48716971b2e345c78a87150a1bc25c7cb7d0dfd2e365bf870c97172e045c3873297032e145c08722970b2e245c2871497132e245c58a8515061bba5c5cb7d0df92e265bf870a970f2e045c1872097032e145c08712970b2e145c38a8315021bb25c3cb7d0df52e165bf870897072e043888b83170a29fc53e86e8970b2df437b4b8396fe1c125c0cb8117062a0453f86ea97072df437c4b818e0e2dfe314870296fb189437a4b7b80121b0c0054b7980121b040054b7780121afc0054b7580121af40054b7380121ad40054b7180121a940054b6f800a195c0034b6d800a19540034b6b800a194c0034b69800a19440034b678002193c0014b65800219340014b638002192c0014b61800219240014b5f8c56189c3214b5d8c5218943204b5b8c4e18ac31f4b598c4a18a431e4b578016188c0044b55801618840044b538016187c0044b51801618740044b4f8016186c0044b4d801618640044b4b8016185c0044b49801618540044b478a32000a5a2c51700052d0e28a80029683144c0054b3f8866000a59ec43100052cee1f8800696730fbc0034b3787da001a59ac3d900052cce1eb800296630f540034b2f87a6001a596c3d1000d2cae1e7800696530ed40014b278766000a592c3b100052c8e1d7800296430eb40014b1f8756000a58ec3a900052c6e00383a700092c6600383a500092c5e00383a300092c5600383a100092c4e003839f00092c46003839d00092c3e001839b00012c36001839900012c2e001839700012c26001839500012c1e001839300012c16001839100012c0e1ac800896030d5c0044aff86aa002257ec2f700112bee11b800495f308d40024af78466001257ac23100092bce117800495e308b40024aef841a0002576c20b00012bae104800895d304640024ae7822e0012572c11500092b8e089800495c304440024adf821e001256ec10d00092b6e085800495b304240024ad781b6000256ac0d900012b4e06b800095a303540004acf81220012566c08f00092b2e04680049593022c0024ac781120012562c08700092b0e03280009583018c0004abf80c2000255ec05f00012aee02e80049573016c0024ab780b2001255ac05700092ace02a80049563014c0024aaf80a20012556c04f00092aae0158000955300a40004aa7804e0002552c02500012a8e0028023000d2a860028021000d2a7e002801f000d2a76002801d000d2a6e002801b000d2a660028019000d2a5e000801700052a56000801500052a4e000801300052a46000801100052a3e000800f00052a36000800d0005) (ReplayFast.packedGroup 6 0x35de18786369aeb05543174d73829218b26b8c1430c5935be09f862c9adb051c3164d6b864a18e26b4c3290c71359e19386389acb2d9421a4d63865618e26b0c5a90c6d357e2d586369abb11e43164d5b88fe18b26acc47b0c59355e2d686369aab2de43084d53849e18ca6a8c2470c65353e2f2863a9a9b2dec3094d4b8bba18ea6a4c4eb0c61351e2f3863a9a8b178c31d4d438bbe18ea6a0c3650c7534fe0ef86309a7b07843184d3b96c60f6a5cac4ed0c612e4627386309a03138c3184d1d96f60e3a5e6cbcd1a3a1f6c5ce87d10fa61f7421187bd0f821eb46808793171e1e5268ecd1d17221ef45ca8d1d1a7634043d78797177e33c45d18bbb170e33f45dc87290cb61caa5cac7a90f5a2e546804d3b8f26025c3ca4d3982f607e40f24c87936a321c4db4d378c62139436884e89a6b18c427b8c8e9a6705043164d31814e028c5ac4d2f98a218b2696c62f025e04045d24d2b8c5e03ec0b08c309a53080402280c09a4f215c24d88589a4b09b460882929a470bf45ac4d2196f60e3a67eccfd0e792e465c887c4988331045274d1f9882293268ecb910f8d2e8e5d1876899e333c43bc4d1b824a04ac5d64d1980722aec11e4d17810608040da4ceb815a06146754d1592ca096c4b34ceb96c609e46754d13914a135c4534af584762bd411e4d11894205e45af8b6f16b9343e46e8b8311b5343645888b3114a229c44c86a11121342e16186730595342620384e29a0f13cc2724d0586a217643194d038486196411f4b1d8c720c145e3c34906452e8631a8c11173718d413682d105212e2e0ad862e973317c42f68646999f18cc1758cce972f18dc10c837706192e7e1c481b49787070c0de4bc5869e04841964b839706081c287862e970707fc3184c5598aa18ea64dc62f08aa326a5bec24b0c652e065b083b6983f03cc60f862c971b0ad4158864499ff33fc5c68b8116fa2f3c4018b83178a2f0c5cf8b9717322e2c3f187d10fca1e4c5cd8ba10f2a1f4c205876697431db43c08ba10f261f4405b877497431e3c3be878d0f461ed45d087c897872f0c3ce8bc7173a1ec25e2cbc7173a2f143da87cb173e1f925c6ccf5105933fe420883f19fe20bc5c6883099ff2f3c3ff8bd717be2e4e67a882a979f2f3c5c98b910f9633fc5e287b697271f845c887c50f7a1f7c3e9867f0fa12e4667f87b30f622e6c680cbc10f3133fe5e08bc30f3d2f065e08cff1a022e445c98cfd163934065d1876a99ff33c43bd4cfd8e72325c39d4cfb91d22dc44754cf992462dbc4924c9d93be0bd44ee4cf799ee327431b8a2b0b9e28b267bc62d14560d045164c9d945632745164c419882292c6648a489883310431b4bbd94d62de45364b8994e62dec53a4bc597861e8c5e28cf117321dfa5e1cbc317122e8c5de4b8999e21df267ac82119ea20845c4863108ce208a67ac62d104604b431c4cf380de18d261bc63b186e309c2ee4cf18eea02143bb4cef8fa21f4c217842916bd33b64af897312ea25944b3895b0d5e2542675c06d00cd33a631a826f04220a4256dc62f02a62b6c0ab4ce796be2dac5ae4ce58446083a671c6330a6214ec1e28ce316be15043234ce38a7e15145af4ce184d609845ae4cdf807209ac11e4cd98712336466ecadd19b701ec5ae4cd981fe329a5d6c27f1759335e5678acb0359335631c83470655334e664863699a30d9c31d4ccf8c662fac5ae804118492bce1528af30555333623e862c9997011c1234b85970a119c3184cc98bea0dc431d4cc782fa05fc5ac4afb84862ad431b8311061a2bec5718b5c998b13e40f9862c99870cbc19b8644998318e419d8125064932fe33481b0997b18b40908cbb8c5a03ac0b081469973071407581b2996f040c0da4cb582fe019a64bcc97009618ba659c63706660bec1864cb1813202745ac4caf86120c1c5ac4cad97d608f2655c1db03ca1a8c2774ca98b4a18da653c1c503792b760da81bb15ba32960e38b5c994710ac21686469943171c2e185c10b8a2d7c21284270c8d327e50985c91429327619a8638993712443174c99864a18e264bc04d079a18ca61fc383187d2fd65fa8324992b129c2558646992718bc3198c5d069e3114123815315e2324656d8b5c984f15646134c8f8c62118c26184e4991b29441c58a52990b18c427b8c849883310431a4c8b8c62141c25e84e8991313dc2724c878ac2157c5af4c858c6211741f9850b1871320e1bb828899031a1c0ac4c7f849218ca63ec85d10e531ee45281cb114d31e6318845d09d931de1ee8c2a98eb076c3184c738b721b642de4c718c720c8c35c832698df0c8c31c4b7594762dd451e4c6d8a4a16d2635c9b5057226da609c4f70c6207dc6094c698bc21b5c2f34c67858e1acc1614c6593122672631c9e716e627a262dca5518b5318617c836498bf18c41ff860f09d13176319834f049130f661e8a5e98b730f452e4c47988e18d262cc5c30b82191a62bc5fd0bf2191a62ac3690d360d8a629c63103ba1a646164c5189ee0fcc2074c4f8c1617f42888612989b16dc37385ba98970dbc624c18106cd311e14686a9051d3116317834f181d310e24a84990c8d31065248379149530fe0c0836a987b29645bb8a5a987713142618b5a986715546194c3989ce1b5c2764c37898212fc5ad4c3589ee0fcc2064c338aa62d6a618c15d0c5d)) (q (ReplayFast.packedGroup 6 0x1a3469f4e6786de3502727c4f71c9d334e1bd8cd29ccb0e240828d169cc715242a386469cc310841f084109cbf026c04f8b589cbb34146b34e5b843618d272cc5710ae6316272bcd05069e367a6aec51d19712cc631b8d5f1c522cbc5988d5c9cab0cec01d823a9ca706e434381ba9ca32d6c71d8b809c9f11742774e4d9a0a359a664c36d1991392e3168d710d0635ca724cdb91c71391e31d838318a9391623681271a01390e31d83831895390668086cf1b35331666281e91b3538fe0e280fb1c3538f655a8c109c7711ac2348b5a9c73385c317846d1ad538de0928b589c6b0b9c04a82cc9c6707dc0f24e3188ca118c5ad4e019a623802717c3311c2d38b61c1838b1a9538ae0b4816f182138a62e285c716bd389e09881210c5a2e146444e258be6350a711cb8303ee366a710c6350c6e08646c88d7b15c62e8270fc62d02ca00e46d74e1d8cd2361270dc1bd0cde06fa640c62f1902303a70cc36f199333246a14e179ad61a446b14d2385f6348a70ac63701e20cfc10c8b970d6e35e2709c2111b2d38460768d6c9c1f18d41b7806d1b49312e625863a9c1b063c6cc4dff806637fa705c16102ca3042704c11d02463402703cd6f0d1634ca702c16102ca2d72701c0a91c030b9c1664dff84320cfc11d4cc999920de431b4dfd83e607a46454bf58b0a2fd419886369bf7162c2c68b5a9bf30b7c31a4c419382270c63589a91316265267ec63108ba13cc6a44dbb932226aa6dfc991134937064b589809a1f343c4ab4cf99282255a67dccfb19f12f8645588bc97bb220444a4be39102226a5e4cbc910e5371e41a884e99eb33d44244dc9906a21226e5cdc51b9626ea6e2cdc51b92269a6e2cdc51b8e264a6e2cdc31b8a260a6e1cbab1b8625b25d5cd0f17562562687cd0f17c62f745f0890c9a1f343c4a14be39b7a2f8c6e088d29b7b36f46df88be9b7b2ee46de88ac97732ee46dd889697732ee467e888297732f245dc887497932f445e4885e97a333d45e8884a99eb2f6467a88369a0f04c43188121026e341c3164bbd96c2011c0164cf796c60264035818d00cd339e13585430a9609846734d11893a05dc6884bc18c6211ac285840509c531de5b183e518ed2f3e5e78bc099e32f3c3e08cf119ee1f625eccbcf17b22ef43e14b7596ea31026e6cdcd188137de5078a1e9beb284450e4df3941e28726f8c9f9140d37be4fc8a049bdb26cc4e34deb936627126f4c9b11389379e4c4899e9bcb25844bb4de392c625da6f0c96312f1377e5e5894c974f231c5d34ddd91922e9a6edc8a31169376645088b49baf228c45b4dd590f6223267fccff10d5374e67f886897831f045ec4bcf979e2f043cd4bcf8f2e1eba5f4ca6317d12f365308be897af298c5334bdf94c2299a6e8cdd110a52e4e6e8885099ff374467f885497b72f6c41c4dd19ba22e4c5ef8bd7179a2f3c4004dd197b620f26e7cbdb10752fa65328be8987b295c61e4c41948e310268fca451a3d2dd65148b749b9b289c5ba4b87944a2e1a64eca23170d2eee4ed8bba974727645d14c6393ae318c64e89e098c7318c4f54dcb934637264c78dc792fe37164b48dc392aa2eae687893e9797244c5e54bd392222f4a5eac90f17a933e64858bdc9a1f2f846878cf912122eac48c4cf999f2249a687c93112652e9e46c8ba697cf235c5f34be591aa2f9267dc8d117c52f866e08be119f6233c68788de99f733ec4764dc1917636fe4548dbd912636ee43f8cfd90e22ee642d8bc9908e2f4667a883297b31f5c6784cf599ee33d45ec8bd10ff21f545e44cf599ea209267bc7bf177b1e5c3d54bbf8e562efa5c4c729177d2fa65f48b89177a29c25c4cb8914f12fa65f48cf7177a29ba67bcb8914ed2dd65ba8a3919ee28c25bacb7514812e1e5c38a3719ee28ba5c3cb75147d2eee5dd8c9d13c92eee63189ee97472e8c64e89e29747318c4f64bcb97962e8c5d58920974733e44974bcb926224ea5e9cbd317962eac48f4bcb99f224b25e9c93112712f565ea8bd3175624725e9ccf912552f56498893697bb2f745ea8bab12352f5667c892897bb24c449a4ba7974e2f7468788e697bb33ec47a4be797ce2f7468788e497bb33ec4794be597ca2f7468788e297bb33ec4784be397c62f7468788e097bb33ec4774bdb97b62f745e687fd17a92f6e67a882899e333c45ed8bd317961fea678ccf5104d2efe5df8cf117462eec5c38bb919f936e617f85890c6d36de5198d05146936d62c6843f096a3592627c9d505b6274a65acb6300fa32d2697c031006600d46974ca196ca04bc08080dc99732d9c29585230a353426318850b1a1133965b38ce4997f07140758cbf1971329e07d8ca6994717042e18ca3194130ae5b18c2a96f72dec6274db3864618e26d8c34b16f60ba41c74b7985ae2de419b838c9b5f18b40a18681028930e661c86309b5b2dac0494dab86c618ea6d4c3690c75369e240862c9b4b0a2431a4da396ce146a6d0c5a70c6d2dde5bb86069b3f14c43194d9d96f20e326cdc4e90c6136662728630981b15f46064d9796ce083a5b9cb730b05302660486329b2b14ec3194d938a6618ca6c8c30d0c6d363e5b280dc9b1b0a1c31a4d8b851618d26c4c28d0c69361e14886349b0b0a3c31a4d8396da11626c0cb6300cd35fe5b0802c9afb05643174d7b862218da6bcc30b0c6d) (ReplayFast.packedGroup 6 0x2ad27b4c26d05c63d8a743c8311b8e18b443088631d0e210c6e44e3382f638ca7b3c62d092611046ad4f65807a2e027b1c2d105953d860d8866903653d7e31880a91d293d760b581711821375e31a8d850cd2361a69ec3751b3931d63188c750cee34f26edcddb1bae2294453889d0d422242654c6370be632a259cc40f167210325eaca91152e2eb411182e305493b3e31d8d430daa351a752ccc31d4932ae6558d9897772eec7674def977637ba5f2cbe517a92e4e5c98864971337444334ecf9d9e2e227adcecf14052f2e62789b913952f4e5e98e731796253a649cbd312953b465e98948989f313c7684ba3939e2e8a7a5c0ad1e953c160f984ff0c5930966128f04988b31146494e119c2218b26aec5871ab93d6619886389c7338e431c4e2f9c5e18e2709c3031c25318e2a18ce10a96318a672c2fb04de08546724d759aea18ba720ce410c61371e6e78dc698570fac6154f578bfe351a7aac6031a893d4e2598d429a8318ec6578d409c9f0ffc28284bd1c9d3d4631c8f4f866235aa749c3031d253d364e68ba29e9702bc5ac4f49877e08ea6b2c43f1ac93d1e0fb8101037d2f2617582cc9e6f02840528b589e6b3cd479b864497a32f445e48c7d1d0e210a563cac5158e06ba7a2c63115422a645c88d9917061b4c03b8adc9e8713dc79c4f4190ae325442c4acd9ca618ba567cacb159e06ba564cac9159a06ba79fc4110d8a104a79ec4bb09722d6a79dc7d301961f4279ccb910da6366279bc96504d2259a79ac96704ca2592799c9650d5e259a6a4c63108ba14146a44f318c622e446cc8b830da606ea78bc62f02623c5a6b9c62d1ae619746b64f2f85a218d2680c6311a021b246a44ea3913222ba676cced1d4532960e28ca49e5b09dc1b7836a9e5715342a88b5a996304ec546803119613ca62c28e290b793c9e3198b7d0d5631fa792c1f903920dfc04181ba99632d646588d7e9e470f24790c45f1e3f0eec5c04f1d9bf2090265bc389196d30a661486309e3708fc353823c95eb2bd468c8b5c9e333b3c5004f0f81063c3a78bc34f17493c5610b8b5c9e271a9c6c44f11818219c40614d578c6210246ab4f0f85561aac1544f0d8c6a361c3328d8a991318c47188c889aaf2c245828d570c613c2e0248c5c9b43368431b4f098b7e1b342dc4f0781060aaa77cc62f1df23116319862f00860d3c63f8abb18893c1663f8c231a0a2ea42da4d5789e638c46cc4da19b421b2c6ab4f03897a18042f44f018c6e086457d4eff8a4a368a77ec5f30bd13bee0de866b037135f63178d7d0cbe2e2a77cc0491925395616e8e549def18c425984f31a6d3bc65c185051de13bd62eb8bb69de711746144ef1810606d2777c5850bfe17a2776c08301853bae62f8e6f1706303a774cd891b0e01b41088b589dcf25444b8893d19f13b963008d4a97f318ec0c78bf89dc7215c42c817702f22d72770c2f101060a9270ec26f042238746744edf8be6301c76ec2190c6d3b6e10c833104753b666998ae11ae13b5e10b82429c2709bc1138e129dab173c6b34c618c760db46304ed38c6e0cc45cb4d8d8c6a36343588da49be318d4138836f1b4930a62038c2898c72db45af4b9581522e3c5ca4e6f8c620ffc3078d369b6f36dc7374c4f989e318a6e7cbbf1b9d33ee7398cfa97ab39cc5ea4bd39ce62f4a6efce731bbd2e4e5df8b9297b72efc5ed4dd1977e37425d5cbbf1ce63a7c5d54d0f9d3e2efc7398d0e97732efc74f8bb89b8b3a7c7398bbf1b89370e74f8bbf1ce6370c4c04cf59d3e2efc67a4dbd977e3a7c6de4bc9977e3a7c5e44bd1977e3a7c5e84bd9977e3a7c5ec4bcf977e3a7c5e74dd59ba637526e6cdb71b992dd66db8b74970f36dc5c34c9d9b6e32725c4cb891be137be5c48dee9747313c5d14bbb989e27445dd4ed1971227d2767cb8913ed3b361fb83fb16b53b2e1c2834505da081468e4ec98206363a763cb59175a089c1524ec58c6a0864168826d1b493b0e09c813b16b13b0663d88b09d7f2d7c714851f0b753af63168da70d9633326bacd750d2230c275dc63504da30446234ce792ca339c4b34eb98c720d3c09a8c6e9d6f096401b82409d6b18ec25e86031a95312631d838318913ace3e984230fa133c631a898d18d633c2758c389020a06da757cc1f088606ca756c631097a18c464585070d9e138a755c631026207dc69e4ea99d3e2efc5e88c7d1792349c4224ea79ad61aec6b34ea5847a33fe12a82570c893a6e3188b911a92101461d4ea38c6634544b94e9d987a347c62d8e9c9ba72efc6e98ea310863a8474d8cfe9d472e4c67f4ea19d0e20ba5c4c63913e236e44f94bbf8fea307c3fb4db79b6e18e274fce9f177e0efc5c44e9f8c5a2e2401e8bbe9d3b29a45f44e9b97b6374274ccd27106138460b08e109d2f0b541664e958c6204c4629c1fb18a53a4e1128d969d230b7c31a4d0b85c6342a747c85702e62162746cd27108a3722678c995173b26a44de4bcf979e2e746784e8b928a256a744c857094a2162743c85702ce2162742c9ff14153a0e04180c09d0321f44424e7f90ae127442c4e7d886e359273dcd6516b539e65c2862c9cef07ec0604e75935a2702739c9051cb6241a738ca0d143139be6e68c9d187a347c5ef8c5b179939b622d845f16b539ae44288989c2f385c31c4e6987be34ea69fc631185a))) (q (q (ReplayFast.packedGroup 6 0x417603e80c0996b01b465a501b80ea406a719c11d1c65370e08f8dc29b5b01bc6d6505b89f613c462c5059830206840de4d4d8c0a3532819d0331949415e652902aa0ab09dc5d85053997e0dbc5644be38c662fac5ae821d184539c6504863713f6327c7384c7d98fa2f8a5cecb9d17453a1e7439000a00b25c480250518a0a3402827c26d05a20b22826c7d3019e1f4267dc1fb03c940663e880d120312f865f08cfaa097171428f85be9f930b9c7e44f0785ce3c1a824c2010181411e04182011e212c5658d8b1516323afa822cf5b1419410e7ea840ca083150c1308cfb203a2f868138be09dcf24f431989531a2a37027e1ce7f19cd3e464b289671f223f0a597cb2f08193cce8028f331dcd40fe4ad9034a07b2db45ae4bc383ea2f0a81dc8c317cd34960378d24a0732184800503784a63b5a688cd1110b140d64b79004976b08045da503384ba3e12818cdc918f940be34b81b6a05b05f468bc1011a2d40ae0d68681035d40a663e8886a04f31f45ee502584da336e6088cda99d702046755023928e256a810cbdd1fad2c064b7900513292bfe57f8b011ad9407e31681e9023a35ca80ec85710b23b8c5b5900699b70abc155821f19b52f964608be4a03701a46c0501981a6191280bc2430cba09026decdbd19f54056051807f018132366f78ba31ce337cc78c8e711919314e31880a918a53bc65c185051de21a5c04181b69edf3dbc5ad83c71701404e0418f109b8333e46e04d4d8a1a35326a4c631097a3522808ce3f19b9403e0fc80a91859403614082d91c6933363168497077a3332805c183031e366274cc8431d3218ba597cb2f082140265798adc9d3333d474c4b7587922e025c3cb8716e93aae318817b1d553a6663e8e991fcd401e24e84a116bd3b260728ec89b8b3c1427b8ae49fd322947f488a69b6f38a42df8c730a3e11345af4e678c7609dc7334c4f96d62d7a5e8c26d176136563198bf30d8e36527e1c54316bd316e1e48f649a3f347c62d4fe79fce3f0c5e84f799ef23f9c7e18c4e9d533f9c7e18ea8991b32346db4dc19ef237026f3cf791bcd31967bc8c649a1f3f0c7f38d0e97733f0c7f38bb89ba33de47f38fc31ba2371267acfc319e936f67e18fe71b792f3e7e18bce98fb3f9c63e4dd59fce37526e9cfe71ba621ec4474c3d991a30f262dcc8d18b540167bc8984a0073f9c43c50019fce21da7ffcf79130d3ff60f681631ad93fee29385be9ff30b1433c82ca9fef112c2e38fb6977b2d64698803317793fd601980a717793a765c780a91b35370e0198f9a9b1f03e46c74bab9fce3de47e18bab1b823fb46e14b75991a2dd474e4ae58c5a03ac6b98ae50361340e72d8d029fe701c431a4f538c7617cc7a94ff19a8a1b947bf4fef85de34727f6c9511e66254a785cf0b0c653d765c181d71b3538ae7158f5d171933261b6863b19a633243738d449fd72e3c1758c669fd307440e78b5c9fcf21b40c1886e9fcb18e419d8e169d83224444e8ec098c318ec13b8c609fc700e411e4f8b9f1618c274dc50b1d353f8601c82591e353f7e01c8cac9fbb3c645064fdb8a5614b45ad4fd99faa08ea7c5cef11f162e4271bc12b1c6d3f3e65f8fce9faf2f8467d4fd5877e00f43164cf7810209cc67b4ae995be2ba470d4fd38432090a7e8c3fd0a5a3c8a7e7cca516ba01bc0d94fcd855a19bc1574fcb90fa31ec4428ea29a7f18c40fc80a91a7d3f2604a82c89f8f18cc17880491f8d368e31c82f91c5d3ef61ff8fbc9e572d6c7958da29f8f18cc1a78d509e5f0a142a78f2f059132860748ca09f8b32940df4bd997b23f0e3c98b8f0f293e2e0418f8a9b530db417c8c610d3a36a27e0c50d0baa35327dfc38304e2312a759c4af09622d6a5eccbd9179e3acc3de4fbd89ee2e427a5cf4b05c63e5a7ddc1271f730cec6b34fb78b761b6c2de4fb5843218d27d9c22907123b827d8c631096634da670c96519c2259a7d7c0831d3d3eb65f288af11813eae4b28c6312cd3ea655b8ab101853e9e1378b589f4b2b945ae4fa381f206e27d0cb7f1899372e56981b49d3f0a9435882a69ce7039c6c84bbf9b4a2b2c6c34c4f9ba2313c5df8e731d3e372c4e54be59ba22f9267dcdd119f52f9e6e88be69bbb37446ee4ba79ba22e9a5d5cdd11755343e6e88d0e9b8737446e14f9f84da0a9415482e51719361631a8b5d1822085c6c24f9d866218e27cdc0a7008a35fa7ccc63108d234227cbc2d104da0b32719c1e91c6531c61a78c7099db257c6764e818c76183c2a78d4a9a2722c46868d131d0136e66dc86389f2b18e419d81271ad53e4e42b84a910b13e464b2854b12cd3e1e31c845d1f0e38e27c7c52d0792367a7c6c5b50dc616da6bdc451185d2b8e5718d7a9f1707e40da4f89960e2c2c22d843d089e3dda7c3c33b0c593c0e3078f029f0b07240e1864496fb18cc6a9866116f93e0e25a84b716b53e063198353009235427bfc2851a953df604182e7054937464668f0511952e265c48dd11ef621326e8cdd110c93dee42b8859108a1a544214f7992fa0a144bd4f779bf639ea69cc1e90152049c69c4f7599a63622575c1ab15d606b27b9ccd306b6353a764c17d060a3b227b8cd05068e16f27b7c403080a2d6a563c63300920bac6a84acf85ea15e41654ac996ba32940378ac9159e2b1c6d64f6d85ce2aba7b5c2d10432) (ReplayFast.packedGroup 6 0x2bb469850b9a17218ea767c6350c660d3c6dc856d0ad60afc669836f06e60dd46a38ecf071642345f8c63303ea080c67f804918b92b561c58633069e4232549cdb9015218c42b6856b171e2a4c5478ad715a62b5431c834f195e18cc31d8ee50a5614b461d8e4117062fc256ac0a905820aec5c7856b0ada2b543198d2d0c7131064d08c4119e239c2648c6350c6636940d68217047232446524ad595a62b4456b8ad5151e2a4c5b28db9163e3f6c31c8b35195e350c7208cd31eea2e0c6d281ad19ae2bdc5c58ab11f494216842863a9aab13f46aa4f839b7232bc31d8f831a85441631a821919053e767ce8e169d6718c47188eb29d373a6c3184e7b888e10e473d4ac58c6e0ddc31b82151589344e2288d130b3216f25c3ca1714862e1a69ec3391a79427671f82e3052e0acc15b909ca1b313dc6e290d8a20712cc2f98d4ea20318b427b8f491ab12be67ea823c9daf18d410b8ed715f2375a87fc2111b492b1e319834f158d43f603781ac9e370cec78d50fb8c5e04c41a781f7190142c631a836f04ee369280dcd312035427e175909e990332045c5804321612ac65c58ab1174943e603782b71b113d567aa863a9d0f42647434f678c5a11747b34d578c62183c2598d571d6543de31d860f0a9e3d567aa86e51d6943d63078f68a1e7110c2f98d5e9fa70cc47e950f180de40aa877ccd306de353a876c639067a35aa875c415081e2c7c7488da4a1d340e46938e86a1cf049c2368630a063210c317862d105e349c81850e58c7612b43008c04a1c7161431b4cfd8bae3e32729c0831ca53bf62598efca137071484d4d498c6213cc2598d4919fa2e0c0dd4f158a4e18ca556cab3155a030a648c04318b92aee55d8c909bcf07140e38de704be099c5ae4fdf86762a6454d8fde99e737e431a8c111e26361c6798f14a1c30c6c77d50df9a6e366c5c18c44a1bb18bc7028b5d01fa35f286dcc971b3d32a62218ca89ffb300c5ad8c27197141fe70f907f1ff9436670f8b5c959718d415b8acb1b1142be07d90aea1af058407d8b8a9ce718dc1998e730c6d410e6d2823b163e410a57dcbbf15f539160908e450c5d43562f98eef8a9e3bba869c5091819428e3188e3b1a11344e2288e7a958b18dc0788cb29a5b18bc1a780491a592b2e5658ac505553c4e31a8f131b1542666e7862f108a213484c4ec1910a3b0444f8d129d1f2a7c54c807918220aaa828ce3b20a1388e07d81c5037206dc0c18e229b030d0c6b3504980fa4122646c99719193e6e7cd8b58a14f348c8534bed87ce34ea646d0031bd63232546ca8d17da01b46c04ee390ae2164771862d1a4e18bc74790a2a1a32d6466381030379433e0c0835f03753b9631d84bd1dc92b8656c8ae11af943361688edaa1970e2c0418af2a19309b470050c78c7617fc7404b7784ee3dfa5cccb9916ed343e43e889118f6343a810c87d112231ec81050c595322a6c54e8ccea187060c0c38e40a18330ec716508d9c7e42b48464b9f820a2e7a85fcee71b7d2b8e5718d90a10313dc84050bd87fe389a6bac0fb1ae942ee0c1817b191142e661d8d42a15b094c85650b798ca37a285ac18106fa07240dd50b395262a5c184908ea16303ec5ae50af824238140af50ad843e354a696c2011a5942ae6428844956f2ea42938ac6a0bb0bc4024834f010608045da80c320ba34c45698ad7037e057c55b8ca49fdf0e1c7f750a982fa3282853cb59198e3282852c4f721493d5631d84bd1ea942967668d98a14705b45ae50a1808631fa84fcd3105913abe6528eaea13b2d745f5804304a12dde5bb8646a0bf2e1482f5089826a422284dc0fb038142667468ea12071425e5108c9c9aeb05b46ba50958c6e11042e38d60a1270a7c14d8d509f7304847dc4eb389e63acc6cc4ea3910a3a8c5f24bc586762f12746cdc720723a348004eff98063bfa73ec4491cf942465c28c6ea11f0d3c75c908918dd423666e908b80860964793505d826a04bc5ac8d3120b942260978b58a10f0b8c16650859a8a1b9c6a1508389ea42061ff8d9897cf22bc5f3507f81d62d72682cd050c7141f64b98ffe98db11ac71d8c0318d940fe31989531a2a40fa83dcbef20c92fa680d8b58987b30f45f4507983023cb280cd0190fa53df65d485271ef92e8e4de8ba2a0ef33c45d150759926257264dcc9b0c5d39ee71d8e7aa0e734c45e44e719bde39c2764c1251d9141c682d85ba979b0dbc1388c3e9a2f0e0c0c88d16993738ec5ad83c90a0a326a7fdc5ff1ff52f7e5ef8bcca0df18c425984f51cdd41b60198cae9ce32e8c7385041927a40d4802896512ce410467c4cfb9e6e33ea835cbcf1b9141a64b99002a0cf09dc832c2d11ff132364d78dbb19193c0e2c28f029b07360c5af5063935e27025dcc87d177231ec7eb4de79f0a098c8194bd3954201dc56e4d119a22215a803c857200e21627c4cb0f097e3e22658ca91151e32c26eecddd17a52e9e5d38bd29bbf37746ef4bd7974e377a61ecc3d17ad2f7e61e8bde9fff3ffc6f350619ffe266a801cfff13312e4e5c9900297132e248014be7918a2f9a800c863200138360c18e0c9fd70ffc7f54ffd9ffa18b27f8cff10c7536a66d4863a9f7f3efc31d4fbb9f7618e27c7cf8f0c65417e63886389c3b387431a4f5d971e3d72646c9c1137a32325b9cca316e631626cbc21d1b2d)) (q (ReplayFast.packedGroup 6 0x18dc04a8f3f09ee2e442068b2318762d9c5a290990c6213dc5c88b831b62321456a862ea133351c2f78d311a5a0c142868ca31e1131064fd8c409d1b373c31c8e8d213243a4417884d10860d3c7dc4b298c62417c2b28b8f1652025483c4b298c62117431786cf08c62e145948f3d0c762cd431c905f0ada0b042b2856b057e2e3c7ce863915960bf417d8d30959736e431886cf1e7a18ec59a905f0ada15ac15f8b8f15962cd482f86311e7a18ec31b856d0ad636e422e862f08c62e1459486390582159415f82bb171e131461d8fdb168618cc1a78ed51ace0cdc22e862f0c6618d41a781830c6e3d4c6b08c1f158201c46488cd306e6351c1c58bf121193586319834f030618dc6b08e2916d6422c8568b5d040238fa565cf5d1a960e2c31a8acb1a76021456b8d3115de17fc74f4acb9e7a2cd42b58db90ada352c1c58d4319a618c43678f5d08ba18bc2318b850c720b0415f82bb171e38c47ed8b670c660d3c8638acb211a2aac86f4f9d9c724244682834f06920d341a186330a563e747ed8c3b0c6e34ec7ae833717ea021431a8d4b218e0e2c15582a505622ea47c281b716fe05442dd8e2907c62cdc8098f3e95af2b5c6e54aab9556331a83cc4f7165d3cf631c8f3d070641e431a4f3d860e0c246984b358c6215b45c78b350c6218e482f856d0aca15ac594845d0c5e3cf45b38b470a5618cc5b190b31a612d8e77286309e7b18c436784630c722e3c7188f3d16c634ec72084cd07ca13442658095014e2b04597840d08de360c6dc8caf186d360e22e862f0c7242447178d05069e0d2431b86331f1a38a428f8d82966b13dc79c4fd38c6a4414037821906623f4c76b8f6b20862fac6528f0501de06c2560c47108e6103282fd05f0c762b0459a863895830b042b680a9158218bc678905f030636ac1c1863a966b0c241838d309d333a64818505fa0be2b0431780a9171e15b46788631097a2cd42618fdb0c72060c22e8b1f058215ac15f82bb09ee32146d88f451ece15b40548ac10c5e33c431884bd171e3bdc0e282bb057e0b0422e8183166a130c7ed863909ee32146d88c3917063b8482f8b1f0ad6386c0e28adf15b203e40d68d3119a6351c2c286370662084c6bb4f679ece18cc2c28d470c6a334c7ba90f918220a545f58c229ecf441431b4c238082308a666ca430c5e0cf419d83312062333431b89fb2042327c7b38ee7131a321c6464cd58c6618e466a8347218a3b2c18c832f066e35446a980bb20662fda7a2cb8f05760afc160856d015218c4560862f08ba33c40c184bd166a130c7ed863909ee32146d88c3917063d1454d8aa301062b727a2c62f0c62117427b8f4518722e0c6428b1f1f16020c5bf8d850c662fac0208aad18fe3094656832117e936c661c8b830c660e2c7a28db10bfe3c3c04190091e622ab454d80410386072465680c315fa330a770d05f0ada02a4560862f19e22cd431884c31fb618cc31c84bd171e3bdc0c1845d163e0b042b582bf057636e405180a709ee30e47708d230c6e36e4319818319a6176c7ba8da515ee2bb45ac8ad1035a335c0e28ca517d601047ef8c7f184a0c7c2418cad1faa3af2770cd47071617fc7708f8b15de2b4c5ac505f8c72417c18483071a61417e5e68634958318e42b680a91582060c82f8631166618d4858856d1582060c58f82c10ad60aec3488bf51c32369410880a7198d2cce8489080a1632b0458f82bb0c7606246988635042242c2614d00519192b0682f86351cce417c31c8635158202a43188b1f0ada0b042b582bb171e30a482f8639158202a4318856d0ad62e3c2798d07191e31bc1a786331fb62ccc7344c29985242047138d351c724244682834f06920d341a186331f3a3f6c300863718ee0cdc5fa8f031c323b946db8f751be22da45c68c1104222bac07090c8985330a456080a90ada2e3c295909516c6322284ad05f1f3a18dc31a856d158215ac84a85851c31425631c905f1c2e0cdc197833d1f3a18dc2958635171e02a42b68ac11c822e0c58f82c10ad60aec6d28f131cb608448448c6f1a0a0d241a68bf5212a32241ee8e2d21f238fc6c28b8d16d23afc5e14c29a0be18e4054856d158218c4319834f2122420275fcb7f1d7d2b0631c82c10ada02a482f8b350c622c7c2b582bf057618d473384c3097a3f6c70b863306620cdc1a78eb90c6e31bc62e90b11b4a16145494c5d825e18cc108821704722d6462e8ac1008605340a78fc4952718cc1a7863519a60dcc6a3838b17e2423282fd05f098e2a4a82fc0a90c622a4c2798b8f0c7215b46cc84631b7215ac1ef8c891fb62d9c319905f0c6e3d4c8598d30952702a4318856d057e2e3c549845d19e22cd431c84f718523ce405180a7195e18ec2618fdb0c662b1c7858aef15e24172678c63108ba4202549ca9319e218e45c780a90ada060c7208b83158636e43188b1f058215ac15f82bb1ce231142968ecf15da34c2767cecf19a60d7485c4ecf963e3692678ca9319e22a4c31c8b1f05820aec2968ecf1b4a2bb46984cf199e22d9c6984cf1952618e46dc80a90c6215b42b58cf119a642e41838d3099e32a4c58f82c1057633c2622cac3030636e431a8e191b4a2bb48448b59155643e46224e71963e15b4160856b057e0aec5b3852b21122d643198aab069e31746b38635047238646d24cf19b4a) (ReplayFast.packedGroup 6 0x313e7448c4f1dc52ae631c83091c2d2c96173904e9a430bcc6904d3f86860d343224af981063f127c0c63305e208a47c04c538a9e15e4629863907fa14b42b7860f0c622be431780a91d292be631c8af906763f443164af9879214b42bc85270bae0ff457c852d0af20ff42a78c530ade183c318845f0c5a05ec69f4af995f20b4431a4c538ace314a673cd0f19cd314e6298b251b72161431b8ab9079238bc3174c5394420ff42968b251bf2314c6828e871cee3eec5c083bb0c593a1e62985d70c5e34142968b25160e2c1458486311d0e2a547b74e8798a6175c3178d0507fa14b45928e87192e2a545c04e8798a6175c3de8bcf1d0e3d644fd854f0bfe18c43178ca11dfa327c45c88451a0a2c9431c83fd1bf224f45b08f390402020c63d8f230a5e2a344a8833b173d2a365928a8c9e470ff42968b25152a2e027acc62f19422c947ac8ab9192e0f1c5464ca18c6218e45b086371eb2368c6504c538c722d8462986311e463cb46fc8b2518a63c8c5fa8c9707920f1c5b083fd0c723ce4788808304020ff431c8b0516120d3c1758d2d01820b046988fb90c6a18b41088c89030642746eb4f1192a2153c04182010f7a2f3c7438845117218c449e85ff193e3bf45468331067631ec4fd8b9e9e5b18dc7ac8da319412e7e4178b9f0c722d840c082e7070640546578f2d0c692e7e5218d4b18d2060c6698635131a09b46358fcb15660b9c71f8b9f1dc63c445ae8a090f5241345eb4bf587fa14b459286391bf2149c2bc8b8115f20cec1dd862c9e470ff42968b250c7237e429385790c5e0f2457c833b1e4618b2629c52d164a18e41fe8df90a4e15e473b8af9067618b429683fd160a314c09381310c5a3c843174c5396120eec7908b810c5e38c46294b258c722c9431883fd17ea17fc2a78e6d1f2a317469f4e6d960a2c243168e6d0c5e11947af4bf597ea18e2592c52d0c721194316833b08d618bc0908b250a4e15e472b8d66952b0eec7dc862c956718d413690f895730ff42968b811faa18e48668634994318dc6fc85ff0a9e352c634818319a63284679c6370c6a08645f78da5177e01b46918f00951b153c5b086390c5e020c2ff8585151a153c2c285ff0c5e2d841fe86391e7208040418df919a618d4173826d0186385c62e8e3f19e62ae45594a8d9a8e385c657830901462a3431a4ab3956608f279cc6311bf217fc2a78f39097a2a546d18d4b1b7238ba54ac6370b0a3d547818cd3152a0cec27b862c952b18d413b8e171dae31741848caf152a42f486c502fa05e06d257ccd9f0a7a2e0412d8af898bb060c62e4e77992e0f241e3862f1c0602a415e82a11ced32a6654863697eb14b46dc8bf51f2a04c4316862f07923c8262ec3611a9536b603d8dac982b18bc1e585d718293ae678281d518712dee2e98b7aa0370804024815e983f2c3c5858c1f01e23ddc31b4b7b8b022dea6cdcfd508293f9e1c18e2d184e18ea68ec2e51a393a665ec8e98a1fb0ddc87e4ea99d523f9c3164d999a6e36646cd862f170601245d28b85024618b276cc62d00663b625edc2e71f2d344e5838d1297272e4c42b8b8917b620c4417869310b142368468632a1b313d486c4c81990218ba83fd07f0c592a5654a901a9f3742247cd4dc589ea3712828d0510c6142968528630a11f423c31c4eff961a3bfa87cd0f90c6943ce8798636a19717fc8654a8d83162a3286bd0d70c5d42b68568632a16742cc31c4d759aea18ba840d0810c61328617e8ca0a107420c3184fb99f7218e2845d08b0c6535362ea8d4c9b6318ec6a786df1a8531a6634863aa1530bf48544f399e7218c282fc2d11bfd30a60378f129eaf3d5c31d4ced953a2a647714d0f95462a7c7714be5998e3f127e5c635042e0acc6eb4e698ab239a25ebc891179e373c5c48dd31116376c5eb887d1d8240ec768895d1bc23f2c6328be5128a343c5d58ced12b630a2860c60f184e43027e6cc111f993db60418f6c966b38a45af85211e112e5e31b80f1172d2fb61ee8bec972f0cfc5cb4d638c7231bc3478d629c0f381c3164b2981522ca284cc63905f638ba6aac5cd0bde3552594c631165215b484c9080a1ff43fc31a4f3d8b0a3d5a84cd0991e7a18ec31884c3098a3f6c319893d096621f40c18b29166a224445c863920be15b416085650ad60afc15d8b8f09ee2e446d8863109ee426479e863b098613147ed863303062ca459a863920be15b416085650ad60afc15d8c850c5e18d41a78e171fca38bc75c8c6f067a18dc0978c5d1bf62c8c61a8d591cbe02cc0588eb71b2e3aba6fdc1830c7618e431a8e170c663ae41a78c6f18ba0cdc2628c3b1bf62d9c8478abd152636926d8c7bd1b6202545e78f3f081a373c74683bf16462e247e58885187622245f2889f1a1a2d145a389452076351c81f8ed119da41843198d1512a624f443e8dd5112231ec6ec8bd71bca3ffc5e780a30c722d9c8478d31198240c48108ee7132e26bc6f6862f0a1a334c04a8b83148618ec51082c1057e0aec5c786351fa618dc2f78ad5042e33540e381c5199e32b45048ccd1881335605186390c66423c31780a719463c2466a90d095ab2e0c1208bbf04b2094c5f58ca501f2386a84cc63921320bf417d8d30a13336e479e863b0c62130c2628fdb0c66060c5948b350c72417c2b682c10aca15ac15f82bb171e)))) (q (q (q (ReplayFast.packedGroup 6 0x326c25c90509eab18ec6198f549f233e4468a86329d6b18ec2a98eb496f32f645bc88309f5f08a41c482f11f5d41ae8359026a1e3071c8784f939f26409a834d06920063fb44ad4aaf81062aba64ccb591a4639ca7a5c07b06fe07340dd4ceb8c6a33ac67282fd1e9533ae1988ce519d63b0c64c50a583063cc2586cb0b161a13148524eb19e0a07bc2064e658106399434b8eb097b32f6481c90011ef63722616c631015207ec6164cd199a617cc6684e2b9c5618ba7e6c62f009207ec56d4f5798663d5a54ec2e3153a087c7e64e2b856e0acc715504f85c6413a6e3d0271d423aa2776c2011dd937865b382d1219131e627b8c789e873d0c3184ccb8c66332c5ac4cf98702060467c4d139b92409a7a1ce311e852d3e2eb85270a79322e318840719152d264488c7b169722645f34b4d8c162d345a58b49169e315c6f14bcf979e40e48008f7b20d539266ea8e48961f2c3c689500392ea400a830c97520c1324e6498de097bb324c4af4ed19da237825c9cb9311152e265c488889ba72e246e94ea99d522f725eccbd91b8d373e5ec8dce979f2f3c6e34bad9a622eb2614cc290c6932ee1c18cba983f2c1c60f4e4f8c1e393a5fec19317f935262c98d489e7b3cf431d50c7a18e18ea71ac26d1c69440e881863a98e331c431c4d2183fa348269ec1f11a79394e1c58e52996b028c65a4eff96123bfa86ed0dd0c5d39ee2c68e7a98bb36e462e4eb9971e3ae2724cddb1c922e9a6b7cbcf1b9d350e4488c7b1a853b1e7648ec69f532ab47d48d6e982b18bc234862f0a1630525fecb7f08a2114c31781f717f932d613c8cb49ae334141a48c2ea0930bac8244d4988a23bd282bcb1f20ad3e667cc8632a09301248244c9b8c5e175c64d4e3585aa38d25dac04917692bd60418af51a91359631b8d65087e16bc6af4af583f2020c0dd4be98c6a09b47e54eff961e30cc77f4f33970a359a81fd03f1e6640d26d6c1c7056e36b25d6cbad17d13aae3078eab0c7133f622a8cfc99f30dbc180836aa00b40d48028fed19f13e7e0178b5895ff18ec2aa8f54990718d40368c829b3b0dd40f882d31b39421e0549086a1bb04845518a9f15360d2486e4f438c620ffc7a150a399a60db48728c030c753eae3e987d11e7610a47d54ebb953e2a6431a82d11d752bb64a986331a2a37925bcc62f1086349c8214e499d8240ea846c63305c642326bdcd7b1ff930a66088c2916b93a6674c8bdc9cab395431c4c138a4a3caa75ec62d07763af27c7c6330a4e175c7c74de38b0a3bf2707c63504fa383a6f0cde11bc63fb44ae4f9980920d3c6a84dc997b237226b4c639067635a281ecf3b209a40f46775043909a40e273dcb0716162c3c2618e7a9de73bcc3184d639a0a358a863c585218d2b9e2f9858515cd32ee1408f7c97f336e42c28bf89a8722744584c4f90ae216424f84a30c8d3fc614282711fe13e4e7c98c4e9e3b32bc5e64fcd84da3f3255dc0f718613cfe79f8638a1f718bc319834f15322a7402190fb15763c9a79fc34f1f713fce5f58250a1772c3486050ff9b72341418985be99b736e45bf83170b713f867f08cda989b171c2258c4c95cf0e2c1c18d4e9743349c3164bc1997e0cec7ef903716b9412e2c2904a9fef3fdc317501f95462a7c31680eb1c0a407a552c63b0986431a554cdb9218d392e26c8e1a9833071460c502585c640927b9c38b1ee53846316833f1c2218b2789c63518223c4a708ce111c16304401c8e4a9903167c2d191009c5738ac6404cf384322e6a699c3bb1faa34ca7a7cf4f0c71363e0718d8ea1233e1c317834f178a42443164e418a4e18142e985be9cf33f6c2bc8d9e9ac7358c73c8c6ea17b04c485e86309cab0cec7f04d098aae15643188e311aad3b7631a8cd30be63b746c64e398c6a38e431b837704320cc4684862f02fa18c4203860f030639547208b83219a3dac1688cf315522a945e08ba11af203ec5738c309cab38e431b862d158a417c6634e399a1218bc0be817f030218c4203860f0b0a38e45ac863505a208445f78e551c7205f45f7817f16b208441688631080e183c75681831c822d9c2c28d090c5e06048638e1d1f960adc87f8631080e183c0bf817d1c722d645b38559217543fe70c8e2d21fe2c7c7f984f7191234ec042841b083a105c7118bd51e7e366c5ae85651e3a09ac6044e558c5a0cec0908e551c3e3b5c6a18cd321fe2efc0ca8cbb16b9350e316863505a2375c0c18d430ac62f047058d6d1e0a065c8214e399a1218bc31884070c1e38e414285590aae42ec7cc4e399a1216140be817f0302060c318860f1a86334c7728d4b0c5e18c4203838b0c6a0b44559826d1f9604d4318860f1c7200cc0178aa70c5a2d7460980831c4538e65488f9a9f3318d409a862d067600cc70f8f991822381e316833b02c236ba7cccf991c0e065c0ca8f129f3306640cd8f12978306640cd8d8c9a13342416886349a1306040be817f1a113b1e1c48ec69a1318c430781831a121174316833b080e34dc7828bc11f32309c2368e391c92359c62e8d430716431c6698b790c6a2acc1368ed916b22d9c87f8aef15da428c58f8199156a2e8469d8aff1ada02140ba8f9e9db318b40198ed915ea35c27ddcaa1154618cc5f58221068e2df27a9c63b0b0a3d4a73bc3770c693be677c86329d0f18bc5c586631861) (ReplayFast.packedGroup 6 0x355e6388dbd0c6618e46c38d5707be37847594d5798e2368c31b844307fe13d431c840d0822355c55c86389aaf3efc2598de11aae16142f984c908ea2cea759c3ff1d6638c42968f1e96772cec5984f0398e2368c31b83ff1e06312a638c6350c5a18e455cc33b15723f9418390e69b7b36f48378fbf0c6936f631c83ff1b7a31c431a8f331a0e183c7df4d078c7218d41ff8d0709663efa799c6351e66183c7df4f338c6a3ccc2598fbe9e6718e46de863504e20e0c1a7908104023ccc7f783371c563c3a638c63b0c1e12cc6848c7d1ea631c431b4c4b84e20e0c6254dbd9e7e18b255dc11b15753f2616c8fc89f571ef47d54ce792a2339c3194fab9f5636f27dac94712b640fa7c8c8a703962292550caa31542338258dcb1916363e4254dca99153633826bfc93d20d141ae31d8601220543fe87f8e169d1318b44178e8920d538ce1718c669b0f361c31a4e439b8632ba6c3cd8720c943fe87f8d669b0f18d46c3863b0502390a6c3c4f5193212cc31a8c5f04da4392623cc470352361a86ac4b30c1e4352857d0af16b9326664c84b31f7e18d2824cd3120922d62853ccb5214d2a5e54b907a9d0740d4830507385a241ca595c565082141a64a2906898fb183c85e5029a05231f25a5c88516952cb65968b2aa0d32f748344abb82c22aea64ccc990c6a41961369064964f34c45924c9999323efc31a4c9999322c9c1ff8e83083639a45c18c970a0e38cc31684190a0614446bf84dd0ad602a45938c030c720ffc3078d070c5a13d464b8e2d1f6a18dc22185f31c4a3bf48058c571a5e423460186370be638942958fdb1eee35945fe8f8321d94236319834f211935fe31c83ff0c1e300c27a8c8f1fb63f9c3198e39069e3c9c8458253202134be6978d7e9f6b183c31c83ff09ea3ed46d190850c6a334c1688d8d1db62c7c05a8d9a9d0738cc3168c991706325c1738b291d05326664c863b0c1e0ffc31c86351c6618b427a8e0d0a22140c20f8de3091a326431d860f07fe18e46838c971c1a106431a8e330c5a3b746758633078e3d2413690ea9e9318e4198821905a23d246288cb119ee348c7174de38c6e378c22185f31ea6440c26e828518ae355416890870bf2155c2ac86370b0a17cc2218633078e309c7bb8e7d1aca16c42d985af067a338c6ca8da11cc2398c6814c578c6e16142b985711cb2315c2e58d5ea1d718d43168b831dba1374288863b0c1e13d48758559184e300c60d843b18162dfc61883310c6a08643168e910ae615c464a8f491b4d43ae198863504320ffc1688cc91db63d248758ec49dbb0cc410c863b0c1e0ffc27a8d09210a0b446648edb1e923b7413690eb816a43aa706c6391c1a38cc3168c990c76183c1ff8d070c6e301c88180a90c02137430783ff09ea05ec65581a11ca5301e31d85f30c1e0ffc68490849c1b326431d860f07fe38cc3168b83192e38347a98d0901520b9c7414e0d8c6a09b470690e50c69383664c863b0c1e0ffc71986350c5a2e0c64b8d0919924214136863b0c7218d410c8e0d0576301c55e8d911ea2348a6c8c6390662069c6c84e0d85ce3a0a7a8caa71db5326631a82711932183c7214c999c66326431686350c72107c281851104e20ffc6838f511c1a13747218de38c6e0ffc2c28d090ade378c2b985711cb2315c2e590f29c1b18d41388e430c6a09c464c85070c720ffc6838f510c6e0e0c27a8e0d19a2107c8418e33178e18b42818511091a2e0c64b8eef1e2e18d41388637070613d41ff8e0d19a2420c05481e517f20f1c725856f184e36d45bf90589e2f18cc1a78f1715b643ec8124e4b8c6e18d474885730ae239648798da10b96396c62b86471bae31cc15c8b7f1c962e6261fc06d2111326631a8c990c1e09c47214c9987fe326431c8d070c6a09c45e38c3f21ca18dc17386390c6a2e0c64b9083202a2f6c0538caf2122358c7058632987f38cc31a8c3f0c5943961688e029c1713542678cbb1f1930fe31c827105a2345c1838c3e9e0717cc6848f02978f18e41808bc6993318e417c83ff1a0e3d3a719c63504da38ca6ffc637043237fc64c4f5185f23d42719ce3305a218d2595cb2b082938ce719860f0c7618e419d86351fca2ae418390c8a20718ec2c291029f8f31cc2dc8ba91f8d38ce31c8e3309ba048c31a83ff091a2e0c64b833b1c1643947f28db905f23f2c1b78d3d21f23814607834d068637c472d907f171a36240369038a0ff048c83f8477195231226f8c33b1be2383c81cc1a7034a40e465750e5824618ec7a985850be6342488190e51a563f2c70f8ca7033e30a2705c33b024618d431b82191bae382c66e80f1220a320c0d28d23207300cc0a54cdd972e18d2719d083015238ca653c38b194e33725e9ca9917a5339e7548fd7127a37046738baa97c3224463d8be09d4731ec7514acd98f63eb257ac2190489362e63485971e113c366c38f0d1b162c7c74884f50819391e79d8ee2987f0e0c0418c3f1c8e06040d1860f15ea2b327a5cbeb1e9633fa645c60f19153fb66e490271fae25443198dc11f562eaa68bcd17219137866f08bcd0c69416e82d8c389bc30c246f0863499fb180467e50e785a243227d3c2731f4d344675490271e763442712ce250c7534861c38d20970b2e1409b862d21ce18ba63ccc790c61387e31681210676387a801c6310c5e)) (q (ReplayFast.packedGroup 6 0x1ea45bc88851b9e2e247608b4918f6224444c8bb711723eb46bf8e751ba637747688c651bd218bc3198083193e175c504860f07fe25444218b0916c211ac2968fd118b62dd441890cd1e3608ec6e489fb042241046f78e37198e2d644ca8daf01ca26a468c8b031a662e8c6528f0503da3f747988e9b14320e2c1bf8383070e1ef478c904b1e6a4064505901d1ef227fa647c95119fa31ec43e87a916f222144488899176e22e47d6894512b618d45ed8bf3174232ec6a48c6b134226346e78b891d822d246bf8e751ba637747688c651bd2327c504860f07fe18cc421862f0c5a20bc69384f708ba3f446428c8f161a3e44510903516b636fc83b89951bc22eec4d48bcb1f1d41c67788f7d0aee2dfc8384e7b8c6a2f6c5f98ba119fa32ec6a48c6b1342263443e87a916f222146e78b891d822d2463d889111322edc45c8fad1afe39d46e98ddd1da231946f489510c5e18b43de88311086372473f8fb5132a26a45d18bbb067639bc78286330106327c2c285d71412183c73d8451183e2c547d48cef1f9e339c0c08c9c9f1f41147ad4bb7a1ca18d26a4c5850c5e18cc2eb860f0c6a15e42a78d491ff62edc7c785270bfe3f0416890e51b3e2dfc2448ef1217639e26cfcd9f17da14ac7e58c3b1fe12fb631985d70a4e2fb4307845d161a3ef42448e7897db18b42ff860f0af23f047c7854f0b0a0ffc6cf852b1fb630ec5f68bb31c3233147148181197e2da45644d9f8c66175c30783ff1b3e15bc243857120b532ee67e8cbb17e62e8431780830c6a384c1688be9196e18b476490e6996f183c27b845d190a3ef47378b83030632dc66c8d311ed932ee872863499fb2fcc5d08bdb0c6618bc67e8bf31742183c3178505097a393c316833b07fe39147534cfd99fa32ec3178cfd0a4618042c285d7097a183c7728c050ab22c3c64d4ee58b0a3b92872c26d21c92e8683286349f23210c3d48891117221f43178d27190a3e42820c951127a25144ad8c7b112218cc43e8fb520822e845f04bb38b0a2eca73fcc7b112221f43d48be11fae39fc7548d11163233ba5f9c63517e618c27e1c8431f86343c7f64fc392a218cc421862f1b823f0c7f64f5b9eb637d2630ccef1d512f6e31c86350c6e2f6c0c18c611b5218e431b863504320b446418ac49b5318cc5ed8da91bfe18bc31686391fa230ec5b38637066218d41bb82d11ed6388417e90c89bff419431a4ac58c6e0ddc1688ac51bfd36a631a8bf30c612f6e5ed863b0c6a09c431c8da90c6d2f6e5ed8e470c7218dc3168635172e2b1417e8d309c8f18dc5ed8e47015218d431784f71cde18e40538cb51a463b4c074907a9c8f2f6c0548630990718d413c8c8297b72f6c31a4b799b9e2de25c3ca1913fe282c78ccf19170d32766f98dbf1b9a2f2c61e90451939360631c832f1b013a867508bd8a04f409c7238dc69beb37346fa4ea19d42410a768c93d1da137d661e8c9d9432327468f4f799ba226fc7bc4bcb937a2f2a7adcf5b1be93c6678c8df49ba7374c6ed4dd59baa376a6e6ca431b99347e5218d1e9a772c7c69d4c318c1e18ea587cb0b161d3a1e7438c309827304c5ad4bf384da43927abcf570c7534761c38d1c9f7b3ef43184a9d95462a72807d00f0c612c3658686309917322c3184ea79d4e18e26cec3391b3939365c28e4c9bd731946f54af5867e2bd273cce790c65436e71a8634986335f46188d0521b53e463de8f911fd938ce0548e329b2718cc6c986dd17e531c631a8c7105a209b47015035a06a3eac81f4e9784da3a5a68ec2031a3931c631a8e3518e13e4e7c98fd69ccb08047324c7198e2419431a4c7187fe31c431d860f0966317c68490851ea6334c57d863898bf31c431d906f096613d462f8c991706183c31c8c7d1b7a18b48818c710c7612cc6de862d0c1e13d462f8c991cd22c7c1f0905f1d8a3d4a82fc62d0c6a18e482f90a6a20718dc8818f530c6a12cc307863715ce18e419d82850c660b9c168856b0ad23df48658e8f1812395c66f90d695f718d431b8219066209b41688afb05f60bf487350d7a1ae2d72762c5690c6a086431982d11d8a3aec80b8cc918c615ac6044e6998e218ec2598e690c1e13d462f8b8321060ffc6bc8b21081a3a442b18f529d233a4431d84b30c6a18e463e83ff04da18ec2598635043218b430786390ac633247868cb31c2135e67348c710c7612cc27a860f210618e41ff8d7922063d4c2f98ae7050a309c59e8e771c3e2fec0418e531c4606747894d7998e218ec3168e69096618d410c860f09ea317c5c1863918fa0ffc1368d791d22311c6598e109af310347ea90cc99670864199863b219a3dac2b1813d182242146648cb31af23b7c6ff8abf15d139a66388e69163e18ec307906b0c6e18d413682d12209429e31686370c6a2b148534e6998e218ec25983ff09ea317c2698e69099e183c84186350c5a41ac31b82190c7231f48518b6116423e9c27a840d1d2218d410c8d871e063842851c6350c6e086431683330c7618048518c0301e2387c70a8d791f8e0c746088cf29f4f0a147d38cc905fa39ca781c1a52209361e27a840d1d22375a679c635214633ca638c63518e2183c7df4c718c6a31c46d18dbd0c660b446c38f031aae3bf41ef8eb316ce345a77ec5630c6e110c27a8fbf0966317c2c285f31dfa2d342648b4118ad) (ReplayFast.packedGroup 6 0x30445ae81011c3a2eb27b9cb810c5a370c31a86391b3a0b441368d1d0242387c19d90610c7637dc58d90cd0b0a18c43078f73197a05840f68d369ee718d4168826d1a3630447b98f069a6f3c1407d86350c620ffc31c8d3704022e2c71f834302fa065c5c68ee8970318e4830863b1bee2c6c5538c8f0c6218bc041862d06760ffc31a82d11b3a2a745c08183098613147ed8e55194a3ecc65f81ed1df60e1c1bf8cff1e36090c7ea8e5b1ffa11ac5ba4fb3a0c218ec6fb8631098a130c31a8fb31bee418431d826d16362a9c647863906760e2c7f14fb3a0c218ec31c8df716362a9c6478fb30c5e175c866904b1fb618d41368b13153a367416882e30676161431883ff1caa3f8468d8b5d070e0dfc6698b6b1b5a031c0648ea518d22d7c7ea8557184e0f0c7284b818c6a0b4431c90610c7637dc58d8aa7191e18b47d986310c5e020c2eb833b219a16141ff860f1a6e3c145c08cbf02fa2ef45b3821117aa0e2c7168b0b180a15ac71d83c91fb12e06316863505a209b4830863b1bee2c6c5538c8f05c618e419d90cd0b0a18c43078e551fc23dcc68d4efb97aa3bec07c8bbc9fb33f645c04bbd996a2ef431c4b1ba0ca18d2550cb0115422c6c5ab8f929cbb39743164df7a1ca18d27d8c5231b1632e2638c63118e218bc830863b189a3ec2822d0451bee373484b8c3c970f28245c34fb1a0c218ec318906f09ea3ec45c78b24959b41146fb8dcd17be425e68f8de9212e2b347424b87a08a18dc4fd8c9f170d2f1631c862d02422f148368e06a0c318e483083070612439c31a4ef98c72393c25e8c7d04023be254bc3ff0c7212f43078de1191141865e686349cbb18e419d81211cb93f467e88c3b1cdd33ee0988cfa97ff3f746f44acd993e27f25c9cea1172540a68148acc96af2a8454d8fe89ae736ec7b58d729a9b15ec6a64f8d89163e32802c951204640127f1c2f11fc13ed64a88fb4a00b24f48024de7994a379c7f14b5196a22d5c5ff4ea19b9e3a845bc50979436425a6f4ca19212d2f764a38bdc9b9b28846e6507da0fa37a2802d00520c1429685286309d873b0c3184ff7868e3fda630cc610c752a465488a9695772aec3174f1f87fa3c7a794c63b0bd617ec6a34dd19ba231ac5e550278f5220bc6e4889110fa409a5dece37196a2ef268dcbe918512ffe5ff85710add2aa65548c7d1e9e18da749c2111d253ece7d9828305e2020c68d4ff385e201247f950dd8c5a18bc86e8e1f16b9313630790649627112c2eb8b1716263134794838b1ef930be6298c2e974736ec6358ba2954f18c48378aa69a8b26846358e74980b16143078c051a8a2c3c6134d458c7635146a54d7398d62e8a860c59b21fd3b96772863a96172c2c58290c0974b02a463350fda1fa2d7274ac48f069e122c55b85b49a8b1b946a24e9384ea3a4a7cbc1271f2d2e764d08c6b17392ed65c783f517693e5e5c28d00954f31c43174f6b98d6418a744cd3b20553fde682834f1fed2dbe6e18baca04f3f5c8138b6f1d1134761a68d1ca19b18e431b8635219a320c7b58d23154e18d41738f969ed73dac31a4f378c623cdc74a4f6b8c6e0cc41688f6a990718d410c8c8298c313142aa8d4aa04f21f44488c7b204d3a2641787a91d123182813d0271fad403e170900e99b7336c5d24f3b83ce3cea704c6311d5a37f425e85071c1235ca780c60f05d6319a763cb891ba5346e68d8ff51d8d42961ff84f7214a42027b5c63706ee08647b58f0115c634926b6cf0509ee35b257ac25915e9320e1688c82a01f0b3c1664ec382f632d4761900e97e711544484bab85d634c46334f3b83d633fa670c87d1b822a8454d8ce11fd23cea689c8431a2618ba57ac03915e93cee79d8baa99fb3a7c10f8adc974315fc6a64d138c5a20bc6938d129f6b3ed44ca4c73994631ca87ec1c721f9323e31a8fbf0c7224f4647833b0c5e2e843198cfd17e62f6c65d80830b0a18d41688cb517d209b46d78b670aae378465c8d5d0a46362c6eb823b156a0e2c0198ca51822331c7d18b589b5f36bc31a8bdb17e62e8413682d117d224f4647833b176e161431786330bae183c61d8e6f1e0a35241e58e39182a32fc61390c11c323df46148cdf1b25352631a8bdb17e62e8467e8cbb1a9231ac4d0898d10fa1ea45bc88851b9e2e247608b4918f6224444c8bb711723eb46bf8e751ba637747688c651bd218bc4218daf187639bc27b88311b9241044ca89a917462eec27d84f11e0a0b9c13682d117d232d449e8c8f067618cc0418c9f0b0a175c504860f0f7a39fc7e18dbf17964114722850d20e21b742b58565144238b47ad8ef105563df40c0905316fe0ae42dd8cdf16e541c65f9862f0c6a2e8467e8bdb1976161464f8d49176e24f4647833b05a232d413682e71b5e31ac4d0898d10fa1ea45bc88851b9e2e247608b4918f6224444c88b91f5a35fc73a8843187639bc27b88311b9241044ca89a91746374c6ee8ed118ca37a45dd87bd1cfe3f0c6df8bcb1412411472286d10a1a2e0c2788be90c66175c8388bf317422edc3178e6f09ee288473d5071984e4304838850d0b0a175c30783ff1c5a15bc7788f7d1cb23e82722cc3b1cde13dc782860f07fe34047228469144243047ad8e8f1db23c726d7c635127a323c6ce8bdb17e62e8467e8cbb1a920b445f48cb5067631ac4d0898d10fa))) (q (q (ReplayFast.packedGroup 6 0x399e733863504ee18e431890671c8612f463e90b31c8618d48338e6706de09dc168863120c2149c5678c5318562a5c79f8b5b0c592a5e54b8e5d182d42ce31990b3069e41cc1838c6e985741842a785ff0c6a30ac1f58b1f1b121572721c6390c6a419c733836f04ee0b4431890cd0402390c3168f0b0c7218d483390611cce153c041863118a609dc1688acf0c1e41541b7862d1a6a378469d8bcd040242d431a8cb5030209dc1688639060e0c241af8caf219e34c47cf8d290386403c56e82ed19863b5a785c4f70c660bac8598bc9009241cc5ad8f0b165208442328ebd1e3e2efc2428d7517d5390e7218fe496b718c431c90670c1e415469a8277216641cc5b3830716b642445864d3ba0c2149c2ff863516b630ec1f4855d1a76362615c8d889ccf18d413b836f1cce18d431c82d1060e0c248644e679cce31540c4863505a2418414c8ce91c0141565c783ff20a92aa631a9065155218d2721c639196a390a554d0e5155241bc7df4aa98c5e18c4554862f1b4618c431b906121aa3efa554d0610c7218ec86a84b31551316e31c90610af23f6c62d83c9169e096c78d4b35966a41826a6c60d1a9937de71a8634985f408c68a8b009ae718d44c68b011ae5305e31990610c7237846298c17185d418631c90610c7637dc31982f10c6a2e4c1a7908b1f3242b41118b6f0c02370c3188c4d097a43347f8858521de30a454f8ef90c6a370c86690610c7618c46268b6f0c0212f47f886391bee18cc5c9834f21160bc4856858521de30a47cc822300920cec090816101d635b4775904f164e3a747ae850515753be631684f71df2413c5938b8f01ee36626e1d0e50c692dbe6fb863305e218e45c98f9904460d3c856908b0c6a418431d808316de32946e18c4d1d5618c479b86991e8d370e6fb86330c720bc45c98f0b20c218ec86685851b862dbc5da82011f023e645d4834f215a012484586351a4234d4808863109ee39bc22e81831f7a329c2478f8ca02340440c190bd21022b6c81250118402404471f8387053a2d746148dad018e0dd47a54d218c7237dc3198b93069e422c17890ad194a020c7858f99044634840bd8f251e8e3cec67d4dc39bee18cc5c982f10c723e64111862d069e422c85680490402370c8574b6f9bee18cc7b48634972718d463586391bee18cc68a895320c218ec4d087a90c5e210c5bc8b9316de31347d78a09163622e4638887d219a3b047248c9f0b0a40ec6f2907d0c0212f422a85051dca353c8778d01131a11b422e846908d642dc3168831184e37244e4904f05a22fa45598ff501463b8c8148d7f1a8a3d345dd8df31b9a30f468f8de91fba27ec2cd8d231ee235a283ecdf712a618cc68a8b1b11721ea44218b9316f218d4638887d1c923794760903b16de418431d8c4d1f5e282463589a1112231ec7358fad20ea41f46898635163631c46728b9d0c6a2c6c6fb895311721ea44218b9316f231c443e8ec1207622447358c7b1f5a41d43198d151d0624f47454b9d9a8a37dc3198b9d11721ea45bc887d112239ac63d8fad1a2a254c4c68b01127a3a2a672cb6f0c6a2c6c63890cd20c218ec62689a118d637dc4a986331a2a22e43d4884317262de443e8e491bca3b0481d88911cd631ec7d6907520fa327c7d78ce513f639d2689cd131fae408c7418d45131a2c045ce8bbb208a31ac3198d151342263458089a9217e2f2a672c0f11bee18cc31a863919ca0b4465a8a9d177a2bd471b817d05fa363c87e4e75941231ac4d08fdd1bd2347c61e8dcd1be62eec73a898d1afd2c6e872863496df18d487286309b87020c1008dc3198e2f940808b6e9bef18e46fb863120c218ec58d860f1de6433477285590aae3d0c316833b097a400c85e8e1f20a216143008d4f0bde334c31a8f7f21a60ffc1688d9d0ac62acc68d8be921ba32f40b08e071e0a07b47ea840f081a31cc58f8b7f1eea35f415882b51a7d3bce77982011bee2c6c31890610c76183c55390cd0b0a2e041ff8d35205e42040c18e3f1cca0e2c7e8863518d626844c687a91b9e21f45c48d431d8e22e481d8ddd18f6224465c882f17b239ac7d68c93216e282465a8c11153633b45ee8a990c720d3c7f98d2d04463e7a5eecbdd200a25447da8e7513522e745dd9045179636fc49e8dc0982318d41688be904da3bcc1008df7163618c4830863b0c1e43342c28b8107fe34d48179081030638fc262808318223f145ae8dd71c3a040472d8bad16c23ff2676cc7b11723f5c44887a919da41345f08ea91b9242ac3de502f9de60804041902f01f640b431a90610c7637dc58d86391a3a0b9c1368cb51d3e3a3c57982ab16ba0ac415a803f1f3e2bbc70b832f066e330c7c280cd037638e47764f9f9f3e3e6a65ccef3040237dc58d863120c218ec30790cd0b0a2e041ff8d35197242040c183870c720cec31a826d05a232d46ce8dc31f9638fc31a8de71c3604045ac8e1d042238f27e8c63109ee18ec2c28fd10aae3ec2840c631210211947f34cb99de6020c816863505ce32d46e18e9f16b22bbc7f24ef39bee18c45c084f720c218ec58d8aa7219a1614307862f191e3bcc22e8fd1010639bc7de85570a46357465c818305e22e0c31a8faf1b160e2c8528bd319fa07145f58aaf155a0aec1204b819702080431a86391c3e18b41688dc317d23dcc0c18e3f15f2) (ReplayFast.packedGroup 6 0x18e41a790610106424c87c8f991e4e0a8c84d507b8c7204ac092907b0c69304e43e889118f6304a63cc0a911713dae7b586349d9b3b3463c4f4d93f63d346f78c9f941218dc4fd8c9f1be531ae4c6863518d637aa751c8911d45304e7358faca14318cc12c90a09f5b3eb45e788b89ab7356c75e85a118253c9e79386329be737cc5ff8d1e96a72d4c5aa8b509a3f347c8068dcca04f2aa48134d4b9862352a682cd05154930be6178fb49c9339245764d1f9a3e2f7a6e7caa910fa1ea46e78b889a3f403468f4f019e0218ea6b8cd710c7535ee6bd863a96f72dec31d4c5398a618ea7fecffd0c753fee7fd863a9f133e2431d4c85990a18ea619cc330c7530e661c863a9a73131431d4ab78b0a18ea77ac5ef0c7534162c9863aa01b40346824b7f96fe040477a862e9e4f2fac7934e97830606048634c3b987618ea63ac2e718ea025474b86349e2b3c5455b4d0b8c76183c685863a98eb418455490cd1a0a18ec2c285ff0a9e31d469c90c718d218d40c18cd305a243c46ae834f02420cec7ef90371c0a2d7407d901a9abb4334682863b0b0a41842ff854f1a7231a466986351552431c0c190f721e20b4463a833b0c66314c61d8b671aba2ad411d80331dae09b431a4ed79dae2d7407d820101062f9269ccf5f18eb0cec63a8d391552323c83090cd1a0a18d46a68e931d92431c0c1863b0bfe153c2c2860f1a8e334c168833b1fbe40dc652902b00da38dc7fa8b589a7318c40938d669a9b41848668d050c6a2aa486381830c7617fc2a785850c1e351c66990f10bde0b4426284c307fe18bc6a68c8f067634e458485251fbe40dc5e08d8b1e1232947954d39a0c2433468286351552431c0c1863b0bfe153c2c2860f1a8e334c87882d1191e34e47828bc09a73341431d9061219a431c61d8aa91a7218bc2628e3b0bfe153c2c2860f1a8e17bc669863505a2060c1ff8d4d191e0cec62c8aa9191e37e47ef833b0c6a40dc83090cd1a0a431c0c185670ac63cf466990f116ba2db42b283ff0c5e18ec2ff8585166a2c5c58c8cef1552323c6fc8fdf067618d481b8b6b16ba3b8c8308b11190e31d45838b0507fe18bc2358c5b05d621f43d48dcf17122de47608dd3127a377c68a89531bca3fa44c685650ace353442190cd0b0a17fc87788911a7239ac45c8b911d362f9c7d685010f7a41a47458e591d3237ac5808f091fae418c5d48ee71aa235cc6dd8c9717763c847b288311db637447338b86966b2cd41e08e5098b32e442808c5921e22c8c7ef90371782415c7584c598ade15d462c855b1e1134165e78e6698eb31d4830862f1552323c1a38d05219a34e4733863b218e161430785ff0a9e18d40c18ff71a8e0b4466990f1165e2cd46438b1919de367458f9061219a399c4c68aa910fa1ea46e78b8916f23b0445c903b1c9231ec87b88911cd63eb4649863b218e30ec62989531afe37ac31784c51c76153c2ff85850c1e351c2f7863505a23ca41ff8d4d1412323c68a884317223a6c28087bd1d323f5c8118c2f20c6379c59c85711cb224f47738c4f1f6e35cc6dd848917762b347908ca29673263431d906118a6254c5548c8f0f522de443e8e6b1f5a3a647eb8c2f2046373c5c48ec1207635fc866854f0bfe16146a385ef1e5218d468a88430c5e2ce42b78fd5077615d476d893d1dce20c462789fb1ae636ec6f78dd115992c7e7828bc0994720c46e84de78aca2c8c59c4d9d9552323c1a38c75219a418431a90c7030618ec2a785ff0b0a183c6a38cd321e217bc1688d9d098a130c1ff862f1a9a0d2c19d8b090a4a40dc5e08de71b163c24795cf0520563cac6518b1f16552cbe5548c8f068e31d486690610c6a431c0c1863b0a9e17fc2c2860f1a8e334c87882d11b3a0ffc1a5862f067640dc5e08de71e0a40ac58f8b2f165a159472885251b163bfa728c4c5098630ec1dc8e5098eb18c40f4812702f631d278ac34f1e293f262f5863aa0cf153c31d4d0b8a9e3cf27ccc63305e23e626a0cb6118a63502719caa9191d2f3e87286349a9718ec2ac84c51a9535be63d889110fa35bc5c48d43179d43be8778e3321de342c31c9067219a16145548fc90c5e115428284bd20c218040e28eb908da1174234846b0c5a3d54619833b1fea13846348ea71c9a41ec6698c6d02fa0fac7444eb99552071417582d1058e3fac54880a71d7231e46988cc70c5a037c7b04d0b9a1643be8778585219943be31c860f1f9218bc28284bd0c0243bc6fb906115520ffc727854f0c5a33147cb833b15ca31746b54fc98c720d3c7e4860f009212f45518a9f0c0231f486d904698fb41848668c7d21c6431c56d901f1c9e3f3256dcadb0c5a2f140b0833b031643647754adb9c9e080456d504780920bc48234fc985d63f245c78c669f9318e47e4906705d62e941a790f5009212f471390cd1dca2bfc2a98f2f20a232245708adb0c5a3d740b0833b1ad93f26830826d1f91436e87a90db219a16141f984bd0c022ddc5d88ead0c5a03ac0b08e08976302a45d850dba1b6433455490610c720d3c1f98507097a18043078c7d218e01248718dc52186062c5e24dc59b8a2ebc6458b4b1bfa18b422e81d315b52d2e572845d1f99438e1bb90e321dd342e1368d0a979f2f3c5a54e67850218e47338cf90c69399e14086351552399c1688c8f0c722f2465a80a71e39)) (q (ReplayFast.packedGroup 6 0x419c6428b85219a2adc600846308ca30cc63490c113f63bd47e4898d0c6a21f46e787a9108a3a8476087bd21f2375463a90f707fe30c46a58e81105e22446b782011c62060c26f84db127a31ec7d68ddd16ce22e464990691a5a409c635863312a23ed47ed8083181a3dac5a98c191bde3d046708ba3193d2c7631c8e330c5e419c6428b850c6a0d2458e8db30606439a833c6390c5a31d48328634990b18d483286391c6618bc7af84f7190a18cc31a90611e2a433455b8c0120ce31d41ff8c311a963a046858d050af2314c7ed8bef1e52080477a8c3b1ffa2d4c65a8b670b3a165c2d08d5b1ab23f547cd900d163a3a1c7208c94990b18e4719862f1ebe18d416890cd156e418460082eb069e012465a8201190a31d47408d0b1d2e334c6968b6704ea084461d8bbf1a823af48508d7517c534b6719862f1cd618e469682eb209234c40418d28990b38cc31c8d2d190a18d2719c6351c6643943184e338c6a0b447198ba918623fe25d4cba9219a2adc8308c010c7231845d08f6320ce31d41ff8d0b1a0a314c7ed8f290c5a3bd47fe8b5309ee11742ce8c431ab53d8e719863505a23fe25d4ce330c6a4334830863305d62ea487b8f62975318d431c8ba90c663a4c17583471f76431471982d1219a2adc8308c01196a329484f863917523eec8628ca50c6a0b44719863305d63a4c1a38a8f020605f48708d5117ca0b3284fd09f19963a040c190e09c6709b431a50e1863243825f2c0bd01762f925d4c63504da2ea431a82d11ff12ea68308ba90c6a149c8668e33218e34e42eb8ab71802419c6298d8b1af538ce16886390c623d7c0548e331d8609d45e450c7a19a418486390650c692ea686690610c662ea431886351ed22a444fd8ba90c6218cc45c8aa910fa373c3d48e9516f23b0481d8e49131a2f3c68a895318423a8c8118c2f20ea35fc7418f6b1bde327c7738d729ed3431c7b44a91975218c431a863305d643348308a91175218c43198c671a72320c31a82190c720cc416890cd156e4184600859b0b46167c7848525187638ec5b091011a4631d483d8f4e9523342c1368f6298cf320c31a82190c720cc416882eb219a2adc8308c01218e319c5488f63014e2eac1428d2318d23e1c6608c809d2b2ea43198639219a2adc8308c011d2a18c431a8feb18723cfc3164c398c6213dc22e8c389753439431a4bcf979e43345d485c50b8e33bc3198639156e41846008cf50c6a0b448668ba90b8a349c3168be9203933d667a88431d2a0d3c7dc86310c6a13dc22e8feb18713ee67dc862c99eb18c431a88b91cd61ef4554887d219a2adc83087a919ea3e245dc8be110623ad4610850509ee11745ca8f00975318cc31c8e6b0f7a2aa443e90cd156e418460087a91e122ea429085251e2a210c5e788b9207a3e24687900716d631ec5f58fd716fa3a645f98f70a07b41842908ba90c6618e48668ab720793e2645c86311cd61ef4554887d219a1ea467a8bb917c220c47c48c210a0a3b3281ed03d19de094c7fb8b7c9d073a0c6354e6b9cd618bc8668ab720c2300431c8f9916fe18cc2938c2d18c22f6419890a92132320c5ac908916c2359c8608d711b622cfc7ab4bd996fe2aa443e8dcf1baa2f646a190f918f62f9c6ee8ed112a2263431a87a91cd62114750862f112218e449e8f270c5a20bc6e48c131afe3a2c6358bd118f22a8487f8f6b13923d3410080bf196a2a448448c1c97a343fc5e88634a1ff18e48308c011cd618bc8668c2d1a162dfc3198d051f322adc6308c531ffa165c2938bef21fe0cdc6c083f320ce3f6c5a98e5b1dea334c7948b7b0c6a2f0c7fd85d10c8e2dc468e4befa19a41848638d050c6a0b4431c8135025e2fbc6d24bc39cd618bc5ec81050c720d248668c2d20c2342c5bf86331a0a3e6455b8c0118c2314c7fe85971cb6334c74b85270c6a360487f8db3066e0c545e18d1d9a3a2e345cd4f278c7231d47934c2d9cd618bc7af863896ff2dfc616863096ff18d47b490cd20c22dfc31a8d0b05a23a5c6698e6b0c5e08048494b7f9f32433455b906118023184735862f0c720d3c31a8527196a08040248b7f1a0a342c8638c531ffa165c61d8b67211e422466d4da58c6a433431c90611a16314c7fe8cd31876396c6d28b67187d3c9e8328634985b39ac3178639026205ec6164f999cd618bc31c8f5f1f3218d40548c3117a143068308c01219a18e419890c09f3318c461890650c692a8643e8aa1185d2dfe73586391a5a32165488baa9cd739ac31a8c850c5a18e463a9064a01b40340818b7f0c7530068068c009a9740346a54d0ba01a342a794d00d1e513c068068f0098c340346304d8ba01a362a75ad00d1d693d5e8068f569ae340346b84d7ba01a35ea863d00d218d34168068d04a1ef403487b4b7ba01a2dea629d00d18a536c68068db098d340346344ffda01a3ff27fdd00d1ff53a068068e809f1340347c44c85a01a3212619d00d186530ee8068c3a9873403461c5067a01a419a606d00d181a18ea610d00d184134e68068d389f9340347e44ab7a01a2ada77ad00d1de930c68068c309cd7439431a4bd997b2419431a4bd9a01a433483090f70c6a439431850f9a1f2439431a50f9a01a4184554887d0f5243e44178bd91cd62244866863121ee18d4168826d1ff143e631c8c7520ca18d2849c6330092) (ReplayFast.packedGroup 0 0xc6a38d431a9065163a418431c8e6b1c6618bc78a8aa91ebe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x480001010000000000020000000040000000880240000a0000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x480001010000000000020000000040000000880240000a0000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x480001010000000000020000000040000000880240000a0000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 55, 74, 77, 87, 91, 122, 157, 204, 212, 231, 234] 0x480001010000000000020000000040000000880240000a0000080000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
