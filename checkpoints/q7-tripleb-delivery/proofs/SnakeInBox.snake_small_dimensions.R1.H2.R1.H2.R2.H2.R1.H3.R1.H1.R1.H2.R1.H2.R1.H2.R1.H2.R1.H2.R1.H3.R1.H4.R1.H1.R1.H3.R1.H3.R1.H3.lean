import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ea1d439865) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc611421803) (leaf 0xe35bf24e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x17e2dc4f897)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x11562326a)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x640a813024043084)) (.fork (leaf 0x16228448889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xff5f73ec)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc658523e)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x133e6027c)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x15224444809) (leaf 0x149862))) (.fork (.fork (leaf 0xd214424809) (leaf 0xf15db256)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb5d64234)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13a8c4)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b22644b889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x10ae0e41a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xd55a3246)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13de744e6)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 18 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 25 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 40 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xe9dcc252)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c6a8d3)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11c63126e)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xda19416825)) (.fork (leaf 0x1aa2d44e895) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1318b2)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xcdd94242)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x1386694d0)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x5)) (.fork (leaf 0x19a2744680d) (leaf 0x160eba296))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf95eb25a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x11d88a)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x12be50278)) (leaf 0x1ee35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xda1ac32863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x110619430)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xdc5b1360)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x1438d6)) (leaf 0x1f23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 38 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 35 3 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 27 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e634c59873)) (.fork (leaf 0x1ea1d432835) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe65c5388)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x17e2ec578ab)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11862926c)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1322240c809)) (.fork (leaf 0x16a2644a893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1025fd3f8)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xc9d8c240)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13666527e)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1962ac45883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xf55e3258)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xb9d6c236)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13b8c6)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xb215c2a853)) (.fork (leaf 0x13e2744d88b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10de14266)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xd8daa248)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x14167b284)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 26 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 41 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xeddd4254)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb1d5c2b6)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x139842)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e27c4b893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x108e0a264)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd1d9c244)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13b66f280)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x6704e)) (.fork (leaf 0x15e27c4780f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xfcdf225c)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xc2d7e23c)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12fe5827a)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1358ba)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xdfdb824c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x146685286)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 21 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 13 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63cc718d3)) (.fork (leaf 0xfa1d432855) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x128820)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da394568a5)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x116e2626c)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x12620c09803)) (.fork (leaf 0x1a625c49883) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x130830)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc7d8830e)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x134e6227c)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2023e4748b9)) (.fork (leaf 0x1922a444809) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12c8a8)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb7d68236)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xd619431843) (leaf 0x125e44274)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xee19c2b847)) (.fork (leaf 0x1b22844c889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10ce12266)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x124818)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13f6774ec)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 37 7 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 2 2 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 33 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 40 7 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14785e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12a824)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63cc6d8d3)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11e635270)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x620bc1682b)) (.fork (leaf 0x1ae2644b893) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x106605262)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x122814)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13a66d280)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x4e01c)) (.fork (leaf 0x15e27c4788b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xfb5ef3dc)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xc0d7a2f2)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12de54278)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023c440871)) (.fork (leaf 0x1b627c4d88b) (leaf 0x2b5))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x11161b434)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12681c)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x145683286)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 27 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xee1cc33837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xe7dc838e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da394668c5)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11a62d26e)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xde13c1780f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1035ff3fc)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xcbd9031e)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1376674cc)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x2023f47d8bd)) (.fork (leaf 0x19a2b44688b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf75e725a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xbcd722e2)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x129e4c276)) (leaf 0x1ee37c6b857)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762744d893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x134838)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12589a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x14267d284)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 23 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 7 7 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 34 6 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 41 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14624c41803) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12b826)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x11a804)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x12263d272)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16e27c4b817) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x109e0c416)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x123816)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x141852)) (leaf 0x3bc3f8700df1b43586705e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x79072)) (.fork (leaf 0x1a224447889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfe5f525e)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xc4581300)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x13e84c)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1be33c4f88f)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11462126a)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12781e)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x147e88288)) (leaf 0x2023c4748b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 32 5 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 22 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 43 3 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ea1d439835) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xe3dc037e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x14227c4e89b)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x13683c)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1a22c448889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xffdf83ee)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xc758723e)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13466127c)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15226444809) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf25dd256)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xb6d66234)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xce19431823) (leaf 0x125643274)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xba15426845)) (.fork (leaf 0x1722644a889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1338b6)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xd5da4346)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13ee76282)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 22 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 37 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 18 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 33 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 40 6 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x106a0b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xeadce252)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3cc6a8d3)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1388c0)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e2644b893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x105e04262)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xced96242)) (leaf 0x1de2fc578ab)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1408d0)) (leaf 0x1c237c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x7)) (.fork (leaf 0x19e27c4888f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xda14426845) (leaf 0xfadee25c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbfd782ee)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x12ce52278)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xde1ac33863)) (.fork (leaf 0x1b627c4d893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x110e1a432)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xdd5b324a)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x144e82286)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 24 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 27 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfe1dc39837) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xe75c738c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f63cc5d8b3)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13783e)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x19222424809)) (.fork (leaf 0x16a2744a893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x102dfe3fa)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xcad8e240)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x136e664ca)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15a2744688b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12d82a)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xbbd702de)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x128e4a276)) (leaf 0x1be35c69857)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15687c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10e615266)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd9dac248)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x141e7c284)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 7 5 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 34 4 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 26 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 41 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14622c41803) (leaf 0x148860))) (.fork (.fork (leaf 0xb212423809) (leaf 0xee5d53a8)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb2d5e2ba)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12163b272)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1528f4))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x10960b414)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xd259d338)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13be70280)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x72064)) (.fork (leaf 0x12223c46889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12f82e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xc357f2fc)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x130e5a27a)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1da3345688d)) (.fork (leaf 0x1422744d895) (leaf 0x63e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x113e2026a)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe05b9370)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x144858)) (leaf 0x1fe3bc678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 32 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 25 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 9 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63cc69873)) (.fork (leaf 0xea1942a835) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xca13422843) (leaf 0xe5dc4250)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1622bc568ab)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x11762744c)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x18620c21803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x101dfc260)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x120810)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13f84e)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa3ec798db)) (.fork (leaf 0x13623445883) (leaf 0x14a864))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xf45e1258)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xb8d6a236)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xe619431843) (leaf 0x126e46274)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xde1ac2784b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x10d613266)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xd7da8248)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1428d4)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(pinD h 7 0 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 2 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 33 7 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 26 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021f43685d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xecdd2254)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb0d5a2b2)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11f637270)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xea15429845) (leaf 0x107607262)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd0d9a244)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13ae6e280)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x5b036)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14c868))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xfbdf03de)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x11e80c)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13d8ca)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023f44087d)) (.fork (leaf 0x17627c4d81b) (leaf 0x2b9))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x111e1c436)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xdedb624c)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x145e84286)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 9 3 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 27 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14685c))) (.fork (.fork (leaf 0x105145) (leaf 0x1298a2)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c678c7)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11b62f26e)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xee15c1b817)) (.fork (leaf 0x1aa2744c895) (leaf 0x150870))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x103e003fe)) (leaf 0x38c3986b0ce19031c43046))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x121892)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x137e684ce)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023fc7b8df)) (.fork (leaf 0x19a2744888d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf85e925a)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xbdd742e6)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13c848)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x20238440861)) (.fork (leaf 0x1762744d88b) (leaf 0x15787e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10fe18268)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdbdb035e)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x142e7e284)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 23 7 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 27 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x18628c41803) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd212422809) (leaf 0xf05d9256)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb4d62234)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12363f272)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1422644b889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x10a60d418)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xd45a1246)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13d673282)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x610a212422843084)) (.fork (leaf 0x16224446889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc214427849) (leaf 0xfedf63ea)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x11f80e)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xde19c23827) (leaf 0x13365f27c)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x17a2d44e895)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x114e2226a)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0xe2dbe24e)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x148689510)) (leaf 0x1f63dc798e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 18 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 32 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 25 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 40 3 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 22 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 43 4 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee3cc718d3)) (.fork (leaf 0xea1cc2a835) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xe3dc024e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be35c4f897)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x115623444)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1a228448889) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc214427811) (leaf 0xffdf825e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc6d8623e)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x133e604be)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1161f7)) (.fork (leaf 0x19224444809) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf1ddc256)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb6565234)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xce19431843) (leaf 0x124e42274)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x20230440841)) (.fork (leaf 0x1422644a889) (leaf 0x154878))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x133836)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xd5da4246)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x13e675282)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 37 5 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 18 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 33 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 40 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xea5cd252)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba36c6a8d3)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x138840)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x15a29416825)) (.fork (leaf 0x1aa2744a815) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x105603262)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xce595242)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x140850)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x85)) (.fork (leaf 0x15e27c4888f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xba14426845) (leaf 0x12e8ac)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xbf57723a)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x12c651278)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xea1cc32863)) (.fork (leaf 0x17627c4d893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x110e1a268)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xdcdb2362)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x144681286)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 24 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 35 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 27 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21dc33857) (leaf 0x14c691520))) (.fork (.fork (leaf 0xca15424845) (leaf 0xe6dc6250)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ee3cc5b8b3)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x118e2a26c)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x15222414809)) (.fork (leaf 0x1aa2644a893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x102dfe260)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xca58d240)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x136e6627e)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xf5de4258)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xba56d236)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x128649276)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xba16c2a853)) (.fork (leaf 0x17627c4e89b) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x10de14426)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xd95ab248)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x14167b4f4)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 7 4 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 34 3 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 26 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 41 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x12622c41803) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee5d5254)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb255d2b8)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1398c2)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1622b41882d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x152874))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x10960b264)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xd1d9c336)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13b66f4dc)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x6a054)) (.fork (leaf 0x19e27c4780f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xfcdf23e2)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xc357f23c)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x13065927a)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11361f26a)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe05b924c)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x146685508)) (leaf 0x1e23bc678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 9 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 21 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 28 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63cc71873)) (.fork (leaf 0xfa1d42a835) (leaf 0x1458da))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1288a0)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x17e2dc578a7)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11762726c)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x14620c11803)) (.fork (leaf 0x1a626c49883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1308b0)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xc8589310)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x134e624c2)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x11e23445883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf3de0258)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb8569236)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xd619431823) (leaf 0x126645274)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1b22e44c889) (leaf 0x15587a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10ce12422)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x124898)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x142854)) (leaf 0x1ca31452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(prev h 6 7 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 37 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 2 3 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 33 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 26 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x104a07) (leaf 0x1478de))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12a8a4)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc728e3)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11ee36270)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e27c4c897) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x106e06262)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x122894)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13a66d4d8)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x5702e)) (.fork (leaf 0x19e27c4788b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xfbdf025c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xc157b2f4)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13d84a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023e440879)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x2b7))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x111e1c268)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12689c)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x145683504)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 27 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xee1cc2b837) (leaf 0x14d693524))) (.fork (.fork (leaf 0x103145) (leaf 0x129822)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3946a8c5)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11ae2e26e)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xea1541a815)) (.fork (leaf 0x16a2744c895) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x103e00260)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x121812)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x137e6827e)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15a2744888d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xf7de825a)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xbd5732e4)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12a64d276)) (leaf 0x1ee35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b23542c855)) (.fork (leaf 0x1b62744d893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1348b8)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdb5af24a)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14267d4f8)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 23 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 34 7 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x18624c41803) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12b8a6)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xb4561234)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x122e3e272)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xea1cc1a833)) (.fork (leaf 0x13225c4a889) (leaf 0x153876))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x10a60d264)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x123896)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1418d2)) (leaf 0x1101df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2102202402803004)) (.fork (leaf 0x14224446889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfedf625e)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xc4d82302)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x132e5e27c)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1de33c5788f)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x114621440)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xe25bd24e)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x148689288)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 32 6 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 40 1 (by decide))⟩,(bitC h 46 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 22 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 43 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf21d42a835) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe45c124e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x17a2ec4e89b)) (leaf 0x17a2744a88d)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1368bc)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x11620c05803)) (.fork (leaf 0x340580a012223846010) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1005f93f0)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xc758730c)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1346614c0)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19226444809) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12c828)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x11b806)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x125643484)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xea1942a845)) (.fork (leaf 0x1b22644a889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10c611266)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xd65a5348)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13f677282)) (leaf 0x1ca38c62865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 22 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 37 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 33 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 40 7 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021e43a859) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xeb5cf252)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3cc6b8d3)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x10615d) (leaf 0x11de34270)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2644b893) (leaf 0x151872))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x105e04406)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xcf597242)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x139e6c280)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x87)) (.fork (leaf 0x19e2bc4888f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xfb5ef25c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xc05792f0)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12d653278)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xee1cc33863)) (.fork (leaf 0x17627c4d88b) (leaf 0x2b3))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11161b268)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xdd5b3364)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x144e82502)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 39 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 27 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xee1cc33857) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xe7dc8250)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba354668c5)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1378be)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xda1341680d)) (.fork (leaf 0x1aa2744a893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1035ff260)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xcb58f240)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x13766727e)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x110a1f)) (.fork (leaf 0x19a2744688b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12d8aa)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xbc5712e0)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12964b276)) (leaf 0x1ae34c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xbe16c2b853)) (.fork (leaf 0x13e2744d81b) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10e615428)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12581a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x141e7c4f6)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 23 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 7 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 34 5 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 41 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x18622c41803) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd212423809) (leaf 0xeedd63aa)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb355f2bc)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x121e3c272)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x720dc1a833)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x109e0c264)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xd2d9e33a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13be704de)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x7506a)) (.fork (leaf 0x14224447889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12f8ae)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xc3d802fe)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x13165b27a)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x17e2bc4f88f)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x113e2043e)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xe0dba24c)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1448d8)) (leaf 0x1de33c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 32 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 9 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e638c69873)) (.fork (leaf 0x1ea1d432855) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xca15422843) (leaf 0xe65c5250)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x17a2ec568ab)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x117e2826c)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x12222408809)) (.fork (leaf 0x13a2644a893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1025fd260)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x120890)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13f8ce)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15623445883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xf4de2258)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xb956b236)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13b846)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a233c2884f)) (.fork (leaf 0x13e2744d893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10d613424)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xd85a9248)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x140e7a284)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 26 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 41 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xed5d3254)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb155b2b4)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11fe38270)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1328b4)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd159b244)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13ae6e4da)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x5d03a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xfc5f13e0)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x11e88c)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12f65727a)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b627c4d81b) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13583a)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xdf5b736c)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x145e84506)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 31 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xee19c2b837) (leaf 0x1468dc))) (.fork (.fork (leaf 0xae12423843) (leaf 0xe95cb252)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1a233c668cb)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11be3026e)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x131832)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xcd593242)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x13866927e)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xf8dea25a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x11d80a)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x13c8c8)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xd219c32863)) (.fork (leaf 0x1b62744d88b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x110619268)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xdc5b124a)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x142e7e4fa)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 24 0 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 38 7 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 27 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13224444809) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf0dda256)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb5563234)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13a844)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1722d41c835)) (.fork (leaf 0x1722644b889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x10ae0e264)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd4da2246)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13de74282)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x2402803004003004)) (.fork (leaf 0x1a224446889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xff5f725e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x11f88e)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13365f4bc)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ba3544e895)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x114e22442)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xe2dbe37a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x148e8a288)) (leaf 0x1f63dc798d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 18 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 25 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 40 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 22 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 14 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 43 5 (by decide))⟩,(up h 121 [123, 125, 105] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21ac05783d31c4d3a961288ea49d8f0f4c1ea85ae9d8b21b441f85fe9d87383c2ee85510a993b06057837e9d7f20b440a4ebd85d20b947034ebb823e21aa75cc879103624a440b4eb78df61bd47044eb586820fda759c50f10d13ac61a88eaf88320fb2754c7671d513ab615382a91c053aae74987431d531dac7044ea78a2621a2752c24b1c053a8e436841b00ca069a750c8bf0be13a7e20d83ec9d3b1c4438a8e049d370fb474cc2a30542380a74bc86d0362229c0d64e958dde21c2749c8730e7e37b43a14e919d1a3a3e14b82931c053a361268e509d1709dc13c8e069d13339467a4e2d9c5a2cf2743ce2d16753a167168b389d0738b459b4e819c5a2cd2723ce4714a539fe7238a509cfb391c5274e7b9c8e293273cce47149538ae7158a449cef38ac5214e759c562902739ce2b147d39c67158a3c9c5f38bc5134e6f9c5e2892736ce2f144539ae7178a209cd338bc50f4e679c6a274a732ce3513a1398e71a89ce9cc338d44e64e5f9c8226c271dce3b1341397671d899e9c7b38f44c94e319c7a26426c7c9831b1e38c44ba4e5b9b1e25c272cc8670d39395e432803c9cab20b425085f09ca7091c1d84e51863e0c42727c86b0b7223ec2db4e4d853a380a725c87107a2392611682709b2314ec29e88849c5b2cc47088b329c4f046c4354e29935226ac71bc4a300ba21ca719c4b900ce21b2717ca1b1c1e2872715ca39147638e671c8565016621b271cc0b110d538fe51488a31455391e5238e171491391672289f9140d39167228e471c6a275472189c71c7e26dc71d89a71c7238ac7178e331c6e38a47138cf319e224da713ce27128938a671489529c6f38dc4ae4e339c6625aa717ce2f12f538ae715898a9c7338e44cc4e479c6a390c7208e3b1c7a27944f389d913a6270c4e289bb136626844c98e471c6238b44b9897512de258c6c889609c8f260c28e897e9c8b27a44fb4d8f9b1e257c70589609b1f38b44b14e35939238544e54e439c8238fc4da4e419c82390c71a8e311c5a26144c3897f12e625d44b789631b1e2582721ce3d1329390671d89a29c7f38fc71e8e39132d38fe71d89a49c7b2634709898e9c77266c706899c9c7338ac71a89889c5738bc71589789c5f38cc71789689c6738dc719895a9c6f38dc71c8cf119de24d271cce27128538de71489509c6b38ac71889769c5738bc71589669c5f38cc71789589c6738cc71a8cef19da24ca71ace27128138ce714894e9c6338ac71689649c5738bc71589569c5f38bc7188ced19d624c2718ce27127d38be714894c9c5b38ac4aa8e2d1c5e33a4673892c9c5f389c49d4e2d9c522522715ce2b1c5a33ac674892e9c5b389c49e4e2b929638a643289469c4f218449c4e25801223bc0054e23801223b40054e21801223ac0054e1f801223a40054e1d801223740054e1b8012230c0054e19800a22540034e17800a224c0034e15800a22440034e13800a223c0034e11800222340014e0f8002222c0014e0d800222240014e0b8002221c0014e0990ce218c4404e0790ca218443f4e0590c6219c43e4e0390c2219443d4e0190ba002a6ffc859001537f6424800a9bf7211c0054df9908a002a6fbc7f9001537d635980069be71ac40034df18d5e001a6f7c6ad000d37b635580069bd71aa40034de98d4e001a6f3c6a5000d379635180069bc71a840034de18cfa000a6efc67b0005377633c80029bb719dc0014dd98cea000a6ebc671001537562bb80069ba715d40034dd18ae6001a6e7c571000d37362b780069b9715b40034dc98ad6001a6e3c569000d37162b380069b87152c0014dc18a92000a6dfc547000536f626580069b7713240034db9898e001a6dbc4c5000d36d626180069b6713040034db1897e001a6d7c4bd000d36b625d80069b57122c0014da98912000a6d3c485000d369624180069b4712040034da188fe001a6cfc47d000d367623d80069b3711e40034d9988ee001a6cbc475000d365622880029b27113c0014d91889a000a6c7c44b0005363600384490009362e00384470009362600384450009361e00384430009361600384410009360e003843f00093606001843d000135fe001843b000135f60018439000135ee0018437000135e60018435000135de0018433000135d621680089ae7109c0044d7187ca00226b7c33d001135b619d80089ad70ce40044d69848600126b3c2410009359611f80049ac708f40024d61847600126afc2390009357611b80049ab708d40024d59846600126abc2310009355610280009aa7080c0004d51840200026a7c1ff001135360fe80089a9707ec0044d49818200126a3c0bf0009351605e80049a8702ec0024d418172001269fc0b7000934f605a80049a7702140004d398106000269bc081000134d603b80049a6701d40024d3180e60012697c071000934b603780049a5701b40024d2980d60012693c0690009349602880009a47013c0004d21809a000268fc04b0001347602480009a37011c0024d19808a001268bc0430009345602080049a2700a40004d11804e0002687c025000134360028023000d342e0028021000d3426002801f000d341e002801d000d3416002801b000d340e0028019000d34060008017000533fe0008015000533f60008013000533ee0008011000533e6000800f000533de000800d0005) (ReplayFast.packedGroup 6 0x7d4336886c9c8305a40b38e029c8b0ccc732c4b70a3d3cce79988789ccf03547b34e2f85f21db44394fd587ba3f52715ce0b08a5354e69d8d531c05391e17382e3110538fe5d18287174940ce8198e3f1c8e38ac7378a371c5e399c7328e451c82390c71a8a17143227a471e89d9141626ac27a88689c7b26c44e28e3d13b2282c28b89ba9c7b274c4e089d113c627cc4fc8a029ccb39944ef89e913e1399e4f48e6713e628147228a189c7f408c530503394e629c48198e3f14c540ce7378a331cee39fc71dd02314bd39be7378e3b206a28148198e6713e938ee50a903513f2280281ad03313d227c2819ce631cca2782731ce63206640d471d8e3d2062363a81ace29135d40ce80c89bea06340c44be847312fd40c6438903112fe11c44be503190d625fc01d897ca05f2c8c70d8b24a05b2d7470c8b5ea0572dac8158b6b04b62db2815c8710d7a2db2814cc291e6e30aa813d02710ea322c3f88c88a04f32247cf8c8a9e1b3c3465a8fcf19653c3643a8f0d196a3f746594f0d9e1a21e272fccd51c46335a812ccdd1c4a337a733ce6513c6399c80c8e431385399673290251c52397a812d019138138a67148868a047295452b80db10ed40865a8822f169d407e0d3886ca03b02940938122a0372b640e18adaa03326e471989baa02f282450585450a86382280acb9d17622ecc5d18ba5172e233c5c6501380b2014a808c6c10f26115c366500f88be1e4c781500d8692083c1b7500b8f26117c35f86cca013089c12a8206a00f1a2c36a50058c1e183475b50039c2209241068206a003126c2f84fff89a211542294ffd8e3e125c2464ffb8f7a1a7a7fcc4cf09a238127fbc49d1c1a1c7c2528f1c9feb31b41ca8c6e9b4f21ac2d98dc71b4e38227f9c8731fda24943a24ff190ea1f4c48d87d49fdf36cc6dd85209fdb1cf44394dc790d63e746e385b29fd721ac33585631f393fa6435866b1f3a3be42b084ab1c1134fe4368d3f1fcf018c7034fe597ea2fdc7ab877f10e53f8e0a181009fc321e440989251035393614c8e4c9fbf06c44364e5390ee0f447294fdd88023f6e7e788749fb30fc443c4fd789d6199428f4d5b85aa356c16d4fd5845a0dfa7e9c0d5078204127e8c0d70b0621ba6e2c86b1b8a372c2d84fcf9056101443c4fcd8a4636bc7e5c52f1c113f260a4814b1c053f1e41388749f8b21dc1e080d107513f0e28888689f83226c0c34fbf81963ef604a812702113eee0da809503113ee605681a69f6f21d41dd834906d13ed61c6838f1c0d3ece1ae835b1c053ec61da83bf11053ebe4388f3704e53eb6383870d1c113eae439874312361d126d7c5231b5e147a7d4c73f10e53e9e3e788749a7f069c0d68d3f1f4b06dc7034fa38efa1e047044fa18efa1de43c08e090b8e22127cfc3bd10ed3e762d7886a9f3721dc1d788cd07513e663cf87ab11093c1620d8f049f2f125c2854d3d9a7a381a768c72d1da13e56437857f0bda18ea7c9c83f1d9221b27c8c6bf1c093e16437864d1f093c366598cb51e1a20bc4394f8f8c3218544424f7787a23dda7c6c86f0cc2179431f4f8b87a20eb27c4c64d0c753e1e3bb87731c113e16437857b09a6199477d4f83881a0b1a7c0c8a502413dfe75b86ce9efb2a3c5524f7b95b206ec56d4f798f5a1e2a7bbc22d04e93c9e27f84f91e4e3dd647c85289ee721bc2bd86429a97352c6a6817e9ee321dc1a88f6f87a23d7a7b6c74710e53cd61a08f349ed721dc1a88f6987a63d7a6edcddb1bc21b3277ac8391de93d9e0eb886e9ecb0f4c43b4f638afe154c2a64f619ec221da7aac7031ea93d861d388e107553c9643b83d11e493d7e1d388769ebb327470f8c9e9eb722f40eb4f59868e0fd27abcbf505d62fda7aac5330f7d3d4e40b891510393d4618988d3061d3d3e5e38bdc9e9b30d470e8c369e7332fc79c4f4b8d2221d27a4c7ad1e8f0a6c1874f4586a20fb27a1c8d507e53d06303886c9e7f0d1c1f74f3d90de138442a863e9e771c84394830e9e5713e427f8f2b1e4d3c067808cc89e733c046634f139e2621ca79bc7b7066e21c279ac3fd07e93cce1fa88bb07d93cc66f78df30d953cbe43781d911723b52796c8690c9a134c2864f2b91ee149a794c69110e53c8e10b8f229e4f13e427f85249e4b0cfc1d34f238d2a21d26f6cdb91bd93c8627d85010a4937b66f68e089e3f1edc2378ef89e3b133c2464f1b8f3a1e4c1884f19880605341f84ded9bda37c43654f17868e21d278ac40307e13c4e16588c7059937b66dc8dec9e23382475b86b70d021b42787cc6d072231ba786ccb3081e32d2785c7f7074d3c2637988fb0de13c1e36d86e10d9d3c160a683f69e071b3448f86ca9e03330c7108cc49dff11bc77b4efd8bde17b47024eeb8e4e3baa77dc63d122a190a77cc51f120a148277bc66509a6147a77ac83d11093bce2f585e91c093b8677088689de321a432684d30a153bbe46b83109ddb136c2854eeb8e4a3812774c12510d53b9e436860712261802772c5af121a16c2771c6f70df22212770c50b120a142276fc837107622126f6cded1c113b766fa8e089db721c4375891f0dd13b36434864d1d993b6634888270f9d3b5e0ec886e9d573aac4394ed583aa21ba769c38511920e1a768c72b1c093b3e71082fd08513b36434879309c2142a765c8711c123adc34c86f09d93)) (q (ReplayFast.packedGroup 6 0x2f7a8b9cbc917b945c65cf8bb4a2df2e845da516d973e2eda8b5cba1176d45a67358b889c5b2c047165167960638b28b2cad715d5458e56a8aeaa2c32b5c576515f955a2afa819d0331539398e8198a9a9cdf39bc73189dc9cdf276c4f74e89999a3a22736cccb1d1139de6668cd09cff332c668515da2ba2a1271dd15d150540ce8ae9033150d39ee73d8a6aa2bb457471d8e7f1cee39b47378a34a2bb39ec537515b9cf629b2744cccf1d113c066608f009e1b32c47865159995e3c32839ccad20e5455e65590729ebb321c7ae5155990a3d72818cc83206140a664090309cb731fc72d4e31984e38c272ecc251cb93d366118f4d205230ba7a6cf4d1875454e5fc915197c6453e5e7914d977a452e5d39057972240868158b7a9cd72d347354e73969639ca73acb491ce940b65a28e7ca0573a04815902d168640845a9502da05a2d82815d02b16dd38b65898e2c9d0f2c447434e85961e3a12817cb0b1d053a068a48e81205e2c2482b8b18a05f40bc593514995e6451e56e9145958e450e5589141954644fe5468e6994f239c68118a649cf3283c80c5023a04e408c73c8e71145a28347345023a0462962813c9fb1cbf276c4f64e6192de3982812c96d1cc13a2674490251cbe336a812d02519c53a2674490271cbe3362813d02519c13d767ae8c9b204e32427aecf5d194940c68188c99204e323a818cf5d1945396e72d8c97204e323272dcf5d194138c67189029186538c67a68c3e9cbb39748148c309cbb3d3461e4e299c5240a46164e299e9a30e2735ce6b1c5240845ad4e29a05a2da2735d02b16ed39ce7398e6b20422d62735d02d16cd39ce8158b749ceb39d4739902116ad39ce8168b649ceb40ac5b94e7d9cfa39d48108b549ceb40b45b14e7da0562dc2716ce2d1cfa415c5904e7da05e2cba743ce871cfa415c58f4e7da05e2cb2742ce851cfa415c58e4e7da05e2caa741ce831cfa415c58d4e7da05e2ca273dce7b1cfa39b45188e749cf7408c52e5019a03239ec7398e6b145d40668118a5a9cc3398480c8e291cba38c472d9030a27b324c1ea8c94a2771f0c2aa85dd21793e863bf8fa09d3721e420b8e9aa273383c06f80a9010d44de0f1809b030d41465fa8bf71fca414289ace0d09261232824c86f0cca4122823c417208d40267089008a267383c1a28091010d3eee437885520913ff67068ffc9f8306d404a8fc11f753d6643c83fd1eb13ffe7058ffe9fc700c47f151319c1a0194029512f9c1e037405580869f2f21a426c8f969e933cdc7a4512d9c1a3c7274fc879054a3a7a895c87910521f0440a4eb19d6221e2894ca0b141214d4434503da07a21da893c2db11920b72892c8690a1a23fc753512390de3d9c45781daa243041444f81069c4b19bc71287f50f6a217a88fc3f310f13c2678488709df73bec437511d9c2a01e288dc5b310d544662dc886aa22f0fcc43c511587da21e2889c3f510f14446302886ca21f180c4364e1b9c3619ca886c5b510d5442e2db886aa2130b1c43951079c2219fa70fce1f0ff544163e888749c43388442551039c321ad2880c6e910e1388e711842ea1ff142c43450fd8a1221a287dc50d10d143e631f886ea1ef18ec43750f59c2a1332879c74110e543c67088206a1df1d0c43950ed9c26121a875c6f310e143a63788870a1cf1bac43850e58dda21c2871c36910e943867078086a1bf0b1443950dd859221ca86dc2cb10e543661678872a1af0b3443950d59c1a014a869ce0b00554346090886aa19f0d9c43a50cd86d621d2865c36d10e9432670b80c2a18f047443550c5875e21da861c3a910ed43061d68876a17f0eac43b50bd9c1e153285dc1ab10d942e60d6886ca16f06a443650b5835e21b2859c3b110ed42c63e98874a15f1f5443a50ad8fae21d2855ce2310b542a61398870a14f09c443850a5902e21e2851c81b10f142864098878a13f1904437509d8f9a21d284dc81d10f1426640c8878a12f205443c509587de21e2849c1db10dd42460ee886ea11f3834246508d8c8621ba845c63d10dd422631c886ea06b38942184ee790da18347734e6d9cda21a481a8a13141214d4505503593f240d27c3cbf51f0e2fda843c86f0c76244431f4f9590de19347ca508584aa09747015083883e02bc7ea508190d2192c2508eb29e5b21a422f8f2ca0ff2154187507d951216fc5454ed99db221d283dc34b1c0541e67128430a0ef382c35d846d08a541d61d78876a06340c44c05035a06a2802786cf0d197141ce7868cb69c5338a44d65019a03226f2838c0d101b23932837c3bb067e0ea2836c5b110d541ae03d8153202541a63488746a0cf02646a48186a0cb2e8c13d8ba4a027383414b9012a0c72b643098adaa0c321dc1dd83d5067e0eba82fcbf50eda2fda82ecad90c2e2b6a82dc6d308c221a282cc5cb0286382470c8e06a0af2c5c7218b14a0ab2b9c5748ad915b62b344608ac4a0a72e8c37e8ba4a0a31de4442504f8bfe21b2826c6650c71412e708828b201141262758638a08f08b41c45045815e0e1a821c8731d7a41064398289063e0b3a803ceb7200e382281fc12310d540f61d788cb074d40ee43a8215081a0da281cc7690eca2212757ceaf10f140de43681b3035d363e18d832b062d38f643780d503c60772762c86d096e3b1271ac3db01960eca721c66910de) (q (ReplayFast.packedGroup 6 0x3e7c081512d896244b296fc8690ca6117c7704f9f8fe23e7c43a52dd841e4b6296dc46101a6434a96cc22921e14b5e23292d2a5ab00bc86952d3896e3be2772cee510d537266e4906ca5a33ed476952cf8a7214dc44252cd90ee0354965c3bb21854b2643585bb0ac24462934ceb724d23822963c37f070e08946a38e06a58b21ac2dd85611c9d499e5e18bdb17da499a961ceb71c121a3436a527ba4f61b52960c3d521c94afe1408e06a57b10641fb526d90de07c493652bb8b76382295ccdb51b5a148295bcad90c362b6a95ac4091c454ace5ea92b197d22ffa737c9e91cdd4abe5c08b96a55b2a242e68a8aa55731b43f48c6ea5532a240978a8aa54f2fd417b8bf6a54b314c63152a39cfe39b2950ca890b962a2a94fcaaf156d3b9e773886ca53b026c0c0529b87fe0fda94ccad90c3a2b6a947ce39045e4a3a7d1cbf51f462fda877cdb31b5a43ba6dbcdbd1b6e43ba94bd10f1b92413a6dccf6d1b723ea294ac22b06fd3b9e2b08ee6a5271a14883529187c221aa947c41307160e0a946c25904a6380a945c15d02be380a944c15102a6380a943c87121ca247474a528595121714545528398be3c3c8c28c6518ea4982940cb3f1e462d0293fcb3f0d262d0293ec83f096e3b146e4910ea4cf45f48d2917f182a460472e9266a4ef182c93b4ffb9ff6210a93dc8f50da537fe4388f3708de43926ebcdd71bfe221293cd0bd1c0949de3088884a4eb2fb4601527398063052938cd871b06366c6d3526f90ee095c917526d81c23b52935c3d1216549a634686d0a4cf4614624926124cb315c931cc6518e938be7178e06a4c345548148f0122ae39fc79c8e6ca4bf183c704525d83ee220a92dc6cf122e1b4292cc87707a648c292bc60f221d495624f8748a4a7183c257910ea4a31ec425b846f0a3d493e24a908ea49b3e9c6e790aca12721bc76a88ab2125492e43685610c1a4442924c5291206148a6d0c6cd1b421b52923c45d0a5e3f0a922c87701aa490e43b83bb1f35490629684ad0a4948fe2019094a47b0eec71a523b90e61a4441a8fa8a45f48bc43b523988be1fbc36652378966423a91ac8690f2e117c919c8690942194c87f523190ee03847af522f81c20f6c7af52198c9a48627edc4111fb536966d28da121f548b6434852d09363aca915c1970332389a914c6491ee5489e32491f50c8942e685d88a52171489670292011c55488e0b28163235948868e6903ea43f105c21090a0a43b08bc3ae82d4a437192490cc57b0c89485e6fc8884a42b0414450810aa42721cc10982e521b13da60658f68a4230f541e89100a41f162406a90889e3321e420d8f189fbb209c43c8fdd029a3f62906d089121e43e2905c15b02b246b2904c4ab0a5a14aa903c4571c5548160f481e321f1480e43681b501463f7a900c5870b0a38128e7d1cf10d647fe2c490c2a3fb034470151fb9c66147a8fcc6830d2e441a8fbc1f103bd379688090e51bca369a8fac5810afe38128f9c4591c5547c61a283431c0547a67018fc923d147be719851ea3db023c8f5c0ab21c147a604780c521c1479e43681b700c642ea8f2c4eb10d2192c296849b0f263aca8f1c875106a1a4488251e190e61a448d151df90d212742968eb2a3bb21d485690af0d1a15647044defa15e37bc7d351db8d0e441a8ecc3b9239d475e09881351d7947560ae9138a3a70d5c19f835110ea20a484b4e379c6e21a28e8ce4303e243e275dc12b006244827efc86d216a22747ef4f8190d63e0475d4fcf88063f3c84b51cfa18622c4859507b869241ea8e6c1ef03f2220a8e5c87501360f1410a903b11be433a8e4c20b21e1471e11590f09e6b3cd443c51c5812e042278ccf1910f1470e330886ca38321e420d9115237f05940b18e02a37b083c87851bb824e04ac75e51b9818e033484451b7820222a408151b5824e04ac7034fcf9f9e103c43a51b383d2078c7c651b1806204ac08351af89c6423a8d6c25f04c2380a8d5c8f310d146a63e087c31c09469e3e0869b220d46966018c051eae2fa45e58bd4a34721cc3c78fa8a34321bc2c384f32111467e1dc8877067e394a8cecc5118c138a66228c211c51466e5fd8c0ca333452c5f5519797a22faa8cacbd117c9464e5d48bbea32340ac5c9518f96fa2e4a816cb7d173140be817902c9eab2b7c57a502395be2bea8a0d13f159145265598ac89d032acc5674e699cd22a9273cce79150139f65338a809d0739e453d514d94ce29ea8a9d15122a6303a8a8d14f22a22ff28a7d14b229e2f9a8a5d14b229a2f4a8a5d05722962f0282bd02120ae2eaa810d02b20422e52815d02b1d0639f47408b46a05740ac5bf4e83a28e3a0c8a48b0ca28f45148a38af6a28b450c8a28ae0a28744fc8a18acaa27f44fc8a08ab4a27f39a489f8aa69cd339c47348a909ce339e47388a7c9cf339e48118a689c3b1e5470e8f54a31b3cdc3dc50598b8a04ec82c4f0d90de161c33284e70c713c7639384951c1a177c2598f1c9ec7383c3e185ed1ec5397e42b87baa04f109410e5019885600fa737ce6f13fa40648138a109cf339bc73c8e5f13fd3d767ae8f0ca2b33d748ac5155a2aa45628c5cc6b18f546266348c7aa30f31ac63c518598d231e28c1cc4b18b946066258c5aa2ff3064718517d97e630228bdcbf1181145e65f98c06a2ef2fc46035175978e) (ReplayFast.packedGroup 6 0x31ba699ca8902722a2a85cd0b910d934c66988d35030934b66968d33030950264348eb311e23f0a95dc5bd2575501e2f185e11c0950169a48868a80731346298c6723164554780931f1e72455c99ed33d205149ce5f692731cb950068298870a7ff2e8c4678ba4a337466c7144f918d823e4288bc879212a236488b53fd90e21eb49fdc46f21c94fe643580e1278d4fde43786570c8e43e29fac7ad0a3d4fce3d687910f154fc608588970211427e4379089120e427a9f7c5d3096a493a9edc4db092a174c9ed53ed819e034c70153eb84b61af443853e99aca381a9f3c1811a5e061a9f2c86d1586418c5668ae2a77f0f4c1c288c9277d4f8e03d91aca65321dc435886f01c20f4c8d4887506ae0eec83a5265a6ea499280ad0152651407680e886a9f4b06d47d253e1852a4f7e20183f6a7bb21d42ab8fa6a21721ac2dd856122154f6e39184b5211d417656c8adb20ba187c44253d990de21547028efd09e2422282acae920aa2b0c56653d786e20dcc16a53d586a6471a9e9c46d0afa115471553d1a56e4a6470453cf872e220a7ffc57d1ffd3ee6436841f1f714d7656c935d15b54f3609e814111054f2e6018c75182a319472e93c9a6ea315a9e3c3db1c4d4f1646290daa787127470453c187a60dfa9dfc3d3070d47ae06f91eaa77b21bc27993aea777027484e53b9892e1a247024d3d82124dac69e53b78426381a7c4c86f23ea3e229d7cd7b1aee4ebc43753b58cc2413a9d6d3ad10e943be43990ef22694ece32584a121fd4ec69878e131c0d46868d0886ea75f19248fa90f6a75b441448490aca757384c1788e06a75343841bc90caa74f21cc34488271ed94e963e086bf23b54c0643a8e0523524c02766c86908be3b328d0c65f23414e8e05080d121c14e8604b838f06dd4e7e02d90daa73b21c48298baca7371b546d08df11c114e662729236a72f1e5c3ce887305120c5a9caca89151604ec0a18e069f9714b47e553938a46240429353919c720e0a9c7c46f0a454e3604580a121c14e2e145822b239135a66b48e06a437199490d4f3f90f20ff479f5389807611cc4384ef59dea21b29c3c9f91cdd4e161ff92bca3e7139c2c0846b23e5437e43990df11a244229c1ce171c114e068d491daa6ff1e543cd8884a5df21cc41692eea50f21c43f986f9250d499e43992ed21e5498643784e110aa421a89ed13d18ce462c99e9260a503134c8465323a27a4c8c9408bb3178a2eb49334e7ba04a29dc4358a63255239ec53f8a92a50744f4941537da27a49828bfd32322fd38a694093231c51396e89e8e5a9e9b4c8c7a6515ba04a456a817d27f205d40ae812927f1cc240ac5cc4e75a4fe39d28a2d0251cc2451457d4e73a4fe39ca8b4d27f22d138ee8128e3aa6f7409473d4e799cc2409473c515da04a45728a5ce6124fe40948a58be4a043409493f8e6120414646730902524fe46428a0d0251cc245028a1d0251cc2450a8a7ce6124fe40948a750579cc2409493f9057177d3a0e73090251d05451e8128e61228d4de67309025228a2bd2734d0251cc239a2738d0251cc239c2737d0251cc239ba89fd0251cc244fc567515f9cc6457a8ccd02524fe39848cc5155a27a45527aed13d1eb9456689e9158a06344f48185029a27a40a28c1d2812305460694091809cbb4c8c72e4e31a646306c7185377a502311a9bad28118914dce26c84dd1c094dc63cd90aa9e471a4c7918872a6df02b4870536d9c06393411582d4a6d7040c68c8108a6d321cc10a831f05124422826d04d10dd42d605790b4a6cf035443b536590e638149ac86851f514d8e07380e91c054d867bd8ae6a6bf361c2318fcca6bb18943118e08a6b70cb418753598e3a1c7c702535787a602ac713535590ee0f6c0718f5ea6a72b640e08adaa6a30bb41798882a69f09241278e02a69b21e42f2883f21414d2e90f841f0bca21b29a4ca0b0a6a28229a3c9d713b2135c434534590e62f347ab92b2a68721bc2f2886f1f1a19844878638a23321ac3329118a68321bc070933f83e2424299ecc7718be318a99dcc6d261e31ba99cc3c101aa4cde86188e5217d4cd636293338f4e1e2a998ce8b044642a2997c8770782032c860532d90d607c4995c0af207d4ca65c7887117622ecc8328b97264f2de45c05325975a2ebc8328b79231d3e8635b86bb1c0937de6fb8fa09ddf3bbc1895033865a0a2416a4e63a04a398c81992a914e940ce71d9032a50321dc620835718854096514809d145544f689e88769cc339844348461204949fe93f928110e54c8e60f8c1d26431e74434531f99a63a2298ec4e50962423a98dc0d526330f441d95317a0fa298a98ac22d26270f441bf4da990d615842e2910a9b5736ac6d4851ea62300d401690d2a61f1fa43f38e08a38b049c8e24d6b9ada35ac16d530d86520c62985c4e5096214a2984c8711d2a371c75b53079c6612dc16c53059e6e1ea416f530390ea1564980c6871f4d4bfe116832d05bd494e929886ca5fb14946cc851ea5f721d470491dd0d1a37cc36a52f9907e108416f52f790d214bc22e924725eb23f487d525790da12ac92b52f38a6214cc4425247a48e21a2978c52d095614a2977c8730d2612847d452ed91fe3db2975cdf11bd643ca974ce0908ca3f32973c52d09561492972c02d0066434a971c3d307654b8636986d508c2)))) (q (q (ReplayFast.packedGroup 6 0x1eb43c555099d0a2b8c57c5391a9ae4e42a83c28b1c0554166a28e06aa070b5446882d6a7233ed49c85501805e380aa7fd345281953f60a39090a9f7535c703547b85d61d22743c0ad22653d368ae8f4d204a49fc730915118253a168ae8e84a2a745748a94e2da2ba45945698e2d15ce45a457e91711d0e3d3c9bb9177173645fc5d89185178a51ec9be502fa2ba40baa7cd15d1d0d459e8ae9166a9ef45747165021a2ba40828c8d15d2321415e8ae9056a19f21d4206809b219e237c87154f590424bca9f9c4d527e553ce26a87930f1553c620f886ca9df107c03182d8a7074e0c70352c187a24b02a76c28b043e43c2a75c86f03e23b52a74c86909ae4942a73c22d208e35041bf54e58ac644eaa71c2910e3621ca982cf37260a535c9f454e190de161482454dfa15e37bc6ea8e08a9bb21dc19f94db87764302a6ccd1d1a46407a692cd1d1a4a0b52a6bc2df1a560b52a6ac4170842428aa69c31f05120c62a68c03925b547de0f191f6a99f21a43cb845f21fd533643c882d0e264292a65c25724cb0f6c7b0517397022e7480a916b178a45cc5ec917717da45fc6019185284a49949be5015973a405275fc8790e2e3afaa64c09b03c64a2402c8180a98f21e442a872121415316269864b0c894c7e5ea8bef22fa45fc8c291551e024c7c79c9157205231d463293c9284a300c8d2905f17c14a7e573905520c64a7aa61c8790bca214c41e9098a9830ffc20b829b02aa0fdaa5fcfdb10520602a5ec3990736381aa5dc35710ed52e6234948ca21b21ac233910ca96f21dc1e080d5218552d6436865f280e38142b18f40a9672a242e78a8aa96321ac23786651b8d52be5d18701174952b67bd8ae2a957313462954a990ee0f048e753b187364ec2928c66b24a1529e1fd8e22a2031b142369100a57f2e8c5d28e3f257d49ae43b926b115a3dc2a52c4670b7a446a755ceab10e5528e70c8e08a7630e649d854a18966147aa4fc1e91c864242755d3c31d55520e43785e5290551a6439876728d152766bc8d7d0af2154c2b1948aa78302bc9e0549b837206cc44154998bba177c702549797463eb45d2549590d607c40708ec8a92721a4a3188f123bd457658381e91609460e8c1915d292229fa8aed15d152d52465448a8b14ee22d453a548f97760a7c5dc548d89ba481aa45d1a924f14d9e9b391ff10dd52262698868a90f05241aa936ea3571b448d586d4a90b390c0ef8f2f028e470a97ec4b725f9520e437865f0b124222760c4191d8149ae1a8926aa15f21d48828919215d520627184e71c0951fe09681291105504624b908e9a633cdc3d383169a5b381c7d2805b1a5a34c4a08911ca8fb03840ef4fd59faa0f7411688df070151ee5ec8c7517da3194a3ccc03284a4f22a32c289065a5192a3bca631cfa2a4c54a92a914ea45327adc86f1eb63b5aa32c24528c951d643781e325123d9a8fbc14723ed51ce33084d30a4951c672181f1221d51be2698644a8db2ffc600905f17c246529d3cdd910e64e9c4138de727863ea2a35c65b0a6214a2a34c68f24cd519e1918882a8cb0c7c18b52398d0e48e2a31c869093a14b47e1546186a60d54a0e545f8f624b4aa2ec18711360622a2bc71728ad516e70b8fcaa8b304cc09b8ebca1b32b640df8adaa1af21cc86b889b21b1515e413944ea8ab19848445161906238828b2d16522c22b6456d8ad1158a2304561545390ea20a47d354518f1e1c5c3c54db5a1f636d487f521782aa077a700ce01242d340667d8d011c9a089c19682d4a89f21e484b891321355136049912e9ceb0a649ad537597461c2c5d251ed818e41ac8d6815123d9488643582e705c646ec9104d1990ea433408481031a323ed2718ce3126e9460671891809d0b3a1473a4e3b9c762a5a8c1d15d15314dd69ba9182a8974dd462c4e6b9e9a2fec60951539c5249fc730902522a539ce739927f1cd62e2aa24ce73170d4dde7398b849e9b3d349bb4e5d982e3972a0ec07b2839511e7ab88731f4617242e39050a5230f7c43887f725214e066bf93809bef374c6fb52dd84a60a4c96e542b8f2e50aaa22c8790bb644aa9d1c08927454a06437866525014d7e6c2935ea88721dc3fb833f21654ce699c8876a6af037c9ab527da4fa21b26ffc32d1bfd4876210921c9ed33da443b5229a45221ba8e7d1cf10ed469e39291a6a883176424c91ae9acf03148f652eb868608ac8de51d990ee09348ec53cf87aa0ec2822c41920894b6612a92d8a717092c1a9938a9fff11a47ff53998e464e629d2c72b27493fd66368c6f1fea4f3a8f5c35523d54bb62e98491094e423a6f8c15f00f60a748984deb9bd621cc6f892ed25d5400e1a182990456400a906d20d10dd35666ac8d670701467e8cf8876a87f3c8c43082189cfb456c73e543d85120cb411682dca8770a2497f54398d121d22a1bc82d213150d641f9098a8670d4c1aa8e02a863176c84b542f9b3a3822a15c4a1285550b622e86d2a8571a4441a8748a8531384a13c65f0bca486296cc35325b1509660a8e5ca84711bc7ce54218072434aa0fc86b0cbe3792a0ec07d1c0544362de910ca837390c84952bd82c24af2a0cc34d069e380aa0bc07b21a950563489238a2ff45fc8c054139ce239a47be92a914e94e269c4847110d550466938d290309503e5ff940da6ee30447a6540b8fbe) (ReplayFast.packedGroup 6 0x612b07cf7d157158364fc9349227d582e0a39136ac133df48a4560785123f9e75e8fe6a6eb2e8c5d293750e122212b02d57315c63df49a99394ac072fd45fb92a72705567e255959eac0341cc79c553faa7e464a9c1c7812705559eab390baabff45246a455fd831a063c16a55fb97460a045d25325a64a563aad3c8272b4d57e60f180c727e157de325950cabeb567470c93d0abe72b0c43689e910d227e4af1934926f23d548318aaeabe32a2454593951c2a568aaf7cbe115a24a7c57e94f926ee2b34571916f17362be45d88e852b122e048ba95ed972e4c8aab9cab92ae557ae9e5937cabd33a1455c8af92ae72b0c9f28acd2ae5579e5f4940e9fcf0b7c16d82211fcd579657c8e849ad30b7ca6b8d689ab701948988d5b00aa381aaf1c9e910d227e49a49140abc3015403090d49caf4e2472b555990d2192caac55dfa9ae3a2aa53c1e7294d506643a83ff01360f14a0c90e2a28f451c8175263a4c64df292dceb724b5577622e86cea58b21ac32f92c4abb71a444138db8abb331b4aba8c6eabaf0a849ea54a5a94a21aaaeacbd717d251b49418bfeaba75204702846b1c5540268048e02aaf755ec43a55d1a31e464aae7cde71bc63db2a18c879105a50c2896cef3225957363d884b70a4945768ae914f17c2417c8cd4d3fa40634faae5cdf524cd572622d852f224942f62f485632179571e7e59124ab8b1a447f654118bc65042ad7ca752b5e21aa6cecd9d1d65570eaa685e51ece078c43755c1ab4641b2a08c4b5282156fe79b92e6ab7b07a40f1908cab5f3a0cad7523b894248eaaddc7970d221b32700c7a51c0156e679b9126ab6f01f494452a39eba41cc95155b5a54e381cad9cbf505e22fdaad8c159221556be7be93172a9d4c965c7887117062e5c99252e7a5ce4ba2ad6cd8725d13e667cc878aab5738548da53ab97ea2fdc95393ab1f4556a624b912cab4f1a447d455a5a8d23aaaad1c5c50b963822a43c08f290d56863329056ab3f362c6c48fcb0a5223e4973559d95b2554456d559b9f964d7c2319599920614a2885c08f21c1368e14d8f329b3336646d1911aa47f21e414a923ea4b7496c22e90069b5336a48858108ab2f38547045595814e43228b9c09b22e537261448e8c9ba337446e451519c9a0c3a9adc29f0e2e4d6a812c79726c95026a048fc308c2040a714ce2910dd398643781e103d642428c8d191232543ae4388e9511f243aa93fc45d1c1138a60f081ed2121504e2359206a68f174c89654aba3364574941cf5717954a8e7808f392545402674c9008a2af455c79c51739fb6209c8715559894248d4ac28102a1e343c46928e02a91f523caac9172a63f556498f513daab2512c89e92832955553eaa7934728253d36a47954f268e3d328a9d48f268e553c8a9515da91e4d1caa7915d1c5249fc730902522a23032716d48f2ab238b2a01d5592805564eaac913ca647523caac9322ab235564941537daab24df28c9d48f232540aeaa7934722ba40aa8a2d3472a9e45128bad48f22e93d3ea478f4e9cf34d1c73c514ba91e4d1caa7915d229546469a3954f232145069a3954f2281450e9a3954f2285453ea47954f268e45748a74e83a68e3a0a8a3d3472a9e451a9bcd3472a9e4de2734d3472a9e39a2738d3471ce139be9a38e6e9efb553c7be513faa9e4d1c89f515faa9e457a731d54f1cc62ab45605199a91e553c9a3915d23313c06aac8f009e73556479c558fa91e2f0aac6d54f1555562eaa78aa8ab13523c5e25467a8ce220c1948316ab0f018402a9416ab0b1e5c23090fea4771e5c91d55838cc23f2cac0cf750a4955fe2698fcb0a29497e306925eaafb0244870557b81360ffc8715579813e438282bc4d30f6249049745021aa9e523c9a390212326556c82b55779ef62b0aabad4bd1c2a4c3aab9cae5155e4522ab8c86b27124d5a9e0c41f278155be2aa9452aadb11bc6d78de4aad7553c9a38e8325523df2ab4c1bd1105408e8118e84aacf38e47ce556584560b62ab1c7ad271d558619a9034aabf12c4aa1555d90da02bc7ef555b971a4ffc5c755599976108465e555795a64152a2cceb71f5a21c41e88257045a0cb485451d7a3ae51647235555a40219943224ea79d6623cc75355539c6614a2aa8c1c1037e381aaa7ca9f2a9a2a829b0c86d158a2b449b0554d82ae21bc2f3814f10d9548e43c829b0836548aaa5c879052a3cfaa91c8792a464452a8cc7972a31552620e9034aa8f106ca925545a7923192aa1c6c30d8a38128fec0d923f955067e09538aa7f463c6a4cf55205d35066a08d491fbd4f4e26f86c527a554f683d9363218554ee8ca919aaa733e94703805b031154de16e889d05bd54d67cf90beaa67024c89c55318f261e7418b552fa68e27e49a48e70a70f4d1c9c3552d95722b34a56552ba6ee2e6aa94c8730f2e12847f655279c06019416a5525868e0a6c94d552391c63f62a90c5d70bb23812879c8731fda248c879551f90e60c4c1878799053e3db2a8ec877068e4912a8dc8730f1e3db2865c875081a0eec04d94c920f6432aa69d41d065a534aa8cc4570da53eae1e090bea77321cc93393b91f55545e04e809b1f4d545606c80d11d59544e43781e310de05547335467863a519a9c1c2f10efa4e0aa88c46d09be481aa87c86f0c96421aa86c86f0bb6421aa85c4ef0f26)) (q (ReplayFast.packedGroup 6 0xb6a804cfb320115b267199502a4ab1dac92a5279a40249e2b63c0d921855b16068910aad83379c70456b7ad6e21dc1e88870ad6f5adc43496c110ed5b0e9c09200ad83239435c8da310aa4fcab5fcf9f07820eec8568fa71b9e4e6ab5ecf9f0da940467cf83c120215aee24e876b0e91521e0689486ad7321ac8d1c5611b8a41b46e990ae9e0b100c1468f04a26b21b46de8db3226a52d2a85cb8f10e22e0cb488b9716f24194b0e4e6d9c660b72b5bc87710d25adc43b886f01aa1e3c34895132cf20554736807b00fa0c2c1868e431f665ac486192cd1f3e1b3436a84ef02aa21ac1ea83d110e2542cab1846f0dea13f47e591a31b8a48fc4058fa6ad6f1ae41e88870ad6b3f6c41391169f8b0f0447290c31f8a036474c93d51c055ace2e8925f0be15ac67ed8827212939b6126807b00fa3ecca5b4e7f9cfe39b2b57c86f0bb6192c93056ad90de174432f908cad5750748fb555faabe4fd2b54c4971f5136666cc8e08a7cb4f94af256a78f2e504436684571c093c562e085c311094ece434879708ae4eca91fd23f11ce3c52b44d1491a924d4cb4456a58c964a02b51ce6f22995a865cd9601976256329aec29b26b958ae7568eae9e2b0a5478a5605ac8a58145718f7d1c3258aa7aecc5518c631dc8148f5d1cfe5804736533f90de031c99f55b186f656c2b19cb9b176256248bb9632ad3f3524816569d83e22bbab25d37d17fe592c63a535d882e4452ac7d61d2b1e52bc8c7935d1a915a6e237866b28bd58ce5cb958d2c3a2fb4b1953cd85ee0bbc9e64e5b98aa318c63b90291eba3c047449601ac02396c6388c731e1e31348ce569996f25a42b4bcaaf156e3a04b22569597de300ab49ca89027e2a2ab48d02d2c3a563c8298b8f231d41ce6389072ad1f2abc8a18d492aee4de2b46d0bb2d1738cc77f541189b25042ab4cad915b6406cab4568994c635249bc92992c43588454453b198da4ec463751759efa39ce54495a315153d1e1968f46ac3f21bc0f195b12c3d44b66bf8d772259532667f8cf729914e5e3c99396a8271aec2689412a93b36042f4949ca89b0d140a8944ca2cf459c73954f7a9ee39ca8b4d16722d139dea7b91689e033c0473b4e7f9e0239faac4d58922e95a1eac48bdaab1b56245ec4e3b9c7656328c1d1832b1953e657f94f8ab172a54ac5548fa91e21b2a04d40910d1547e7a8951ea9a70914a69553daa7a21da982c7a926094e9e6ef93a6a8ab5154437550b8d72542a9f4d3e910dd588e0a49622ab4f569c43955c9ab9221a2aedd5db10e55616ac28868aa231b04a885547829a551aa60c341298152e62c394b89e970f047cf83bb1e963c0aa65d4cb10ed5a16174841f05120cb4031822d05c1515ea2b8878a70335ec9c0502f867e032c1dd92e2acdf59bc43754a7878e529a9a3c495268d48ee91d88729d4f3a9c43454ed841253b296ec34325b947ce35d91f2a7470d549d15357a6ae21aa975c28b25d539661178e58acd359a4ab955d5abaa4d12a96d52d2ae53d567aa902ea91f2b149b0952d15fa2be4a7c948ea76b21b425b93b4ad070ffc84a56818cc2415a8fbc0c723ed59fe06480c51c054de69bc902eacfb016c88e567b95c6408ab34d6692a593a167d29610ab37361cacd5145a28a3a129d9d3b310d153f643781e329f959e643781e302aa4242acccfcb2b323f3294ec3ff2539498e8c29262acef3aa4a1556759efa3a02b26d1492be23df2880c7a72201462e8c5964c9eab45047bd8f54ace711a496952a3a052396c9515671a792314c6328c6318ea31c48149072a5634ac472e4e7b9cf6562aa3bd4772b15563e5d7958eacdf134c33093e8acdb197c84f566ba7925642b34d65715c54b564358a772552408268dcd1b05bd4d3e9a792d4abbf08b4aef56379e724bfc16f963705b1599e7198f1eaccb3adc9fe56638cd63c7a983c2df260e3cdc77c4f39a476236ca1550739eba396c78090731cee3ce4744546da32651b29e6d3cd1c0d59862358870a8ab5204a2a544189625102b2fc68b0dea1b4ab2ed0532bdd596e70b92beacb34bcc7535657a0c62b12b27d64f205d595690a810b013a3e9ab29d3ed1ecd354e4f4886914c627e49a4954eaa4721e414d9523238205946a952b3a5665032a56d4ad10d95946a258c64ac9f58247aa564d98ea4df29c9c4652725592e6328e5d279136766ce90fea85f43fca178eb2a73b21ac53b92a92285586e531886b14ee4aa4b0d53ffab1e4ffc9ce5649972e5872b23d28903bd5916ab98f7b15c5590ea7b91692bdd59065fa8bf705de0bd444155ed90e22e3482995eca38f383c8e3941c9b4721e420b8da2ac7f1584836563d8512391c16f563b86ee0dd41c78d68ac7321b40f79036ac6f38ccb1acf1f10e158ce6018bd5284a2fa4718940f227958c657e94f8ac5f05449448e4d238d52f663694bd18dd4fa62e8864b21f14e0e17b93829eeb4b9c7e58f74a94f0c8ca534d1ba9ae346c9f4562d9526562ab15d2a127a158a60678e86aa4f3934a935627a512442aaf9d5f3205d589675e82deac47023c9b75621a0b22a2ab0fd41d1ecd58765d6958ea26b129c89a561ba29a3df2b0cc15902b6380aa47d3771d0a523ab0bc5d32639496e3cb925aac2b178cad44dbb9b761d22b09c8b7216d57ae5d891772b1245fc5ec918517da57aab08c183113e) (q (ReplayFast.packedGroup 6 0x21dc1e8887110d2197c1ea864b094250aca2096dd10d21e5c438886b08de52c426991df248e5b049844d3790da21ac43b95d710f2209c4348d370c6e513c3e096149a6f21ac5f088772bae0f4463e886914ea298c9c3914d11ca52a44389053171a4dec53f958b10da2b0c8c18abd15a24a7c731916516f245a48b88d37155e2adc566960529f24ddcb69828917362ec4ac486910f2e161c43c85e518be209c6538aef2bca2e045cb95b110d62f8443b95d707a231f44348a7514c64e1c8a688e5295221c48298b8d26f629fcac5886d1586460c55e8ad1253e398c8b28b7922d245c469b8aaf156e2b34b0294f926ee5b4c7ab8b9b176257945c08b972c3a5a1c5f68c032b1245dc144858910f2179432f8ca70776026c2068df7239e44c49d0838d06ee0dd4a36918f2326575472e8e31227a58eca0655b1989a56c47cf8f4b08ba511435c86b718163d0424e87491b6636f489a84d929695116577869110d21e5c5bc886d10f217944138ca710d6511436a8c0b0df2215493084e121324fdc32788391f3156c65bc886d14ea298c9c3914d10d64dec53f958b15862abc55b8acd2c0a2bbcaf28b81172e0a248c18abd15a24a7ca7c937717361a4443487970b1221e441394c30bca31f46539131288a302c42a926109c242649fb864f10723e6477187eb23553d0699d9322a88b2f848298a6326f629d453f9387229a562c4368ac323062af4568929f1cc645948b49171176256247ab91772c3a5a1c5f68c032302317ca129323227a31b4637940d06ee0dd41cd83992baa51b4ae8563b98162154b1d84e1240a4daaa36caaf14ea298c9c3914d10d221ac436865f158611bcb0a930727021a5c75e95f11c263df49e895feada721c48298b8d17362ec4ac486910f2e2de42c2858710da21e441394c30bca329c5618bcb24ce569caed958d092e2fb47d09201235245ec9c08697212e39cc31b8855109e3df45778c0b229257945c08b972c6658745fa8bd5234a1de45f494252da638c489e8d49281a463ca364d3790da2b0c531937b23062af4568929f1cc6459443b88e529522de48b483d110e2414c2c2887918be21a432f8b8d194e48ec69b963718da37dc62694451e823df2a22cab92d8e18dca229614ad8f21b48318ac315de5abc60595ee9bef0eec04d840d06dd58de91d828906ee0dd4b1b55cf89a652dc77d5225a352513a9ecc8790bca197c42a945723421f0c3e093d8ac770c24181963a9b3f4f44709959ca3173d3c62f8ac310da562c55b929f159a58c4b0293772bca2e6c8c58b8117ea2fdc9538b970f024ec4991547990d6197c7449478ab2321d404890cd21c60de40bb91329e834a14436944115164a847a054b7849a52da8c5cb9b176256345f68f4f18be45dc8bf963317025794a968c031efa50945448a8b25424f240a18c652bb2462aa54c24d29513a26435846f2962511c88d4f4190da179432f859d24024e0434b8e0924be12ac7a04f019e023a22a3cd4792b2149c6435865f24e2118c7f5911b1b3e1b4c3429481244949fe42a8f78aaf74df45f793caabaf575c43a8347077655eab25d18117d24614b255131a7d6430aaebc87707a621dc47295d6a79b0d741ad93ccac2b58549004db98962147a9f0c14d27c13f767218e3cacaf408cb2b9144a94319942c2920129025282b66d6cd1db55236236948cad6f47f486155d7abae5adc14d841b1fba1a4443b83d507a221a43cb814d1b46551c782948724ce36e47d48e37092e44c49ea93cd10d60f44438846f1fba1a443cb8fa91b72499c1ea866509a649fc79b8edb0a464d7cae784fd1c123d2c8e794b0a4ff134c435866507a221c423784970f2e3f7434883d5061e507493f86b70d763e849008efd23523b1c88d908d211236fc3278f2710a642bc71987531bee0b6a93fc86b0cca21c423794b924fe46a4117874d2d7e5b1ca9353cd90de5074a89513190e221ac9f591ad00ca44c46f8830110de11bc332927f045e1d3416a527f90d64e049009308adbb21ac23786b72db94e6e6dc939b1ed934dea208fa0a23f3614acd55d790d21e5c436886b0d2221dc1ea83d110e2575c9f5824d07460984905911f082e368ca9293e12bb63db47d484971a6e197c23794b923525ae475b90eb0da6573c93f4d37a4160a6c20b83f707f20fec12f839f07460f4443883cf10de544cb0f81e327c60c04a74837d014234dc16f810905e24f3288fcfdb104e5ac488f95b11d59575e43b83d110e221a43cb886d10d61a441ea84172bae368c14d88272dbe5b8c32f90e5104e1e5c34880d102b2430c9f08f4b2bb63db47d484572dc25afa872d69b08de134cb0a94b925e246a48728f371e9243c437a8da70dae5b0a878c41707a20f54875822f21e2349406c8fc4adc7368c413841707a221c43cb886b0d220f54437951301aa0554a6084d700f619ac86193e12b3e3f142378f4b1f525164b5c84572dc14396435865f21ca507ca2c91ff07765ae2b70c49723515b7e43586b70d763bccb6f846f2b525b72b6fc86f2a26507470795a91c095b767d092011fd53de62758f78adb72ffc72e56b790ee0f4cb5b56d990de07c4a7e56d7abaa3972b6ac16f2ab15b4e95b929920ba1fac92d56d18c8e3acab67d44917355af66008e5cacb7596ca4b4fc591ca430c7e296bcad9b1a6c90056cba706) (ReplayFast.packedGroup 6 0x21dc7e292e1011e46b2b17c86f29825706ae088e510ed52dea5b8876ab831e5cae08c4d10ea34dc43c871317c21c5c605871d0e3e329c578886f2522298c9bd8a7514fe21ac561886d2306398c43b8c7d07a20354a5b8871171a2de482989f90cd64d242378e6f229a562c55e8ad122ca4a7c73b963122e24ddc5cd8bb12b12078cb178f6709ae27a46a9959f2a5a2ae4af28b81172e5874b438bed22f646948bf94252792564c629940d2baa464c8c79689155e418c97b933b18be57bab17c87710ea054c0a891ad218658bc7cf8e0b2352381476c8dc11fd55706ae0886f10ee239406a83bb2c663aac03d941d012243341bc96049d5721dc43788e5259a09841dd80d52c6651d2ae0d5c111ca21daae0c86f252221ac4368877248a4b3406a83bb296e21c49f5825f04c21e5c34881e328ea026c94492e1021219ac26b941d22661bd4acf846f1c7257029c6d38d1d55566eacd8e089e7321c45c790652c9134de43488771a6e21b443583d12d3621c2b02c87701aa430c12f82612c4e46b29c6c68b24cd55ee5eb91852af5575e9b9950eac67097c1a490c29a6f21dc69b886f11ca52dc5bc963310ee0f44438905318fa34dc43780d515e22e34aeb887907aa298c9bd8a7514fe21ac561886d2306398c14488690f2e4e1c8a6958b157a2b448b2929f1cee58c48b8937717362ec4ac4938d1f3e0e7c1dd8f4b27aa21d4230845d08ae209c348960510ee0eec43a869110f2209c43483d110e21e5c7a5845708c20a241cf93d510da21bc06a83cf28563ce40f19637077621d433584d7283a567c707934723523e84b5f56379e5e3d9c721817302ee05ac0ba963702160b446a7831b1f62104c7675605955e2adc56696052bca2e045cb93230bd617a477995c323523e84980938123f219ac26b90ad0daa373cb12532390de21d43488c4d0512414c653887917c221ac62f932310ea209c435866b09ae5074acf8e0f08de56a48d48fa12d72496a991cf2f28ea390c86993230d7246ac37a93891c8621d441384d52b521eb497391a92d714c8e605830f26463c7c255933aa71b58cc43b8d3710de0354472938d2185589636b92e6a71b098412f828910de035447281e328ea4a249f18301011e4e34b62936b06fa0decb12563390ee34dc43788e5296e21dc1e8887120a631f469b8af1171a575c653887917c2298c9bd8a7514fe21ac56191831cc62de44349387229a562c55e8ad122ca39dc8b896330f2e2f2c82983bb1e9621d46268457104e1a4491d95a72bb6499c557849723525afc35c8c0b231558ce5f08bcb10ee0f444389053171a34dc5788b7914c64dec8c18e6314ea29fc9c3914d2b162af48b28e7722e221b45618ad1253e58c49bb886918fa21bc06a88e52bae329c86196332476098412f886f01aa2394ac893e328e958ce130825f14c64dec53a8a7f13d24e1c8a6958b10d221bc06a8af107a22e34472886b158621b455781e3251251d455b830d27c62b344fc8d531816023c9c6960526925a249b595e5170656d4b19566788de4fd269bc86b10ee0f44438886d0cbe21a44728d3710ea0eecaeb88790136438c866837706ea599c5e5837922e6530c6278a6326f629d453f9387229a562c63e8ca707aa2f84829947910ee0f44438886d0cbe21a447288750776026c87190cd06ee0dd4b338c7d239e21dc130825f11ca52a45bc85850b0e16241e8887120a621d41dd8869013643341bc9173189e2e34b1d86350c56078c9448d190206442cac291ad1c9a38dcb60563b90da2b0c531937b23062af4568929f1cc645948b4917117963d3c62f809b1e1e179432f8be115de58c49bb8b9b2c761e5c43684a12d8e4d947498ab909b24bb48ba563b955e2adc56696052bca2e045cb963b264551e6a3c83bb10d6197c1e8887111ca0f5412695cf2006430c0f4890723fa41c4706959f08de5b74a0f911b1d8e3cdc7f19390a8f32de4a3c80d5259a097c13081e32512346488591ad27c63934af0547990d221b42f2886b0cbe2bbc84f8855109e302c5c68a6326f629d453f9387229a562c4368ac323062af4568929f1cc64594b18916722e23d3c438937717362ec4ac68bed22f645fca3c566785120af416f966705b15b0603094169a6f34dc43688772bae23941e8887110d20f54b60828927b252dc43c88270bca4c1c43553d9851221b4435887110d2197c9ec9271049a0f049c5831f09a6430c18b91fd1e6e567c706846f2dba507a938c86d10f217944138869260e21aab60c69110d21e5c69b886d10ee575c47283d110e221e441383d52b4e576c93384972d8249c47cf83bb1e96115c22e8edca4e352dc06a91310f2e21ac32f887108de52c47f5941324e24c249d38e04ad8321a443b95d710f21e5cad384971796298c9bd8a7514fe4e1c8a6958b10da2b0c8c18abd15a24a7c731916510d623941e888712d822abc55b8acd2c0a53e48b38b8d20a645c469b88272986179463e865f194e0f545f08aef27b2427caf28c0b109e51247448b792b9e241c283907723524294793846f0bf23b1a983c46f1fd656a4a0996dd1c0a46a49c090a5045e10843488797104e1794435865f08de52c47f595a928265b7493893071c0a0bac9c0869727861d2276ed1a91f4e42b46e78edc9d132e34435886d0cbe21c45c08e892c655b0669b886d10d6))))) (q (q (q (ReplayFast.packedGroup 6 0x57fe557886d158a3decaff4f7da70e456c53f962d229a3df4b4b8aaf22864514abb9022a6370f0498d546f87764c6a976c25725d943f6434879708be43f2846c32d006e00e47268d68a12b21e441390949d33038485f4fe39f2253ca8bac70922e94bb6976833f21063f8a90cc66524313f8e976833f1fc63a6443c908d10da49bc9a15095a352425a7f1c4d310d13a6697694cb01be038c74c92ed1fc60ffcaa68347212a1794aa3886c9fc74bb48468fe310d251bc330954710d941e6198841520f14bb619692ed10f221d4413909d29764234aef909b289e21b421190970bde55344348d6307b608b41aa8353015e0e048f3920324e247d434493ad07320e6c9ec5203a3ce21b4901901f1d16019413a80391c05577e84e886909a64bb443c8d63211a0a7c389871f0e3a47d49aa886d28f249c4901832d07b608b41aa8353083e549caef803904e94d5633085e528dd427643484d30c9a4bb443c908d210621b49378f8ca8f355340a38f889bb73bf484b51c3829a2b0aaa1c7a72a861e2a976c35110d24234269864d21064bb4436922f1f19358e43a87ef0d2221a43cb845f0d9619347cb84d31b6a358c1a8908d10d2134c8e18ddb10ea1fbc348879708be1b2c32683db28f25ad484e93552b8e21b47828dea9ac721e441393dd0f8251648fa909c9bb721a426987970c9a117c7cb88750fde1a446ed8d6323ea4274ae38f31275a52ec40793551d3e21b29aac4d30c9a4234330926f211555d602f90b89c7f3e94141949aa38705548e155fba55a52cc70454af80ca52ba92ec1ed24b9542eb0e950b2bf638fcace8d48a11b4234aba94cb01c6037c7265575aaea21e484693551aaa0d5414e8e4d2b220f6c12b90bf065a00e41168275297621a432684d304d24f729aad08d04ae0f6c9aa8f5f01be3932892cf8514ed423684694bb04ae21a4269864d2aea21e442a912507b60cfc96c8875104e57249ee9465065a08b4187831728c21e74a7893072c2a3f442c0857f2bc242fc9dc842104ce1d4497f8275006e4e0aa78ce430cc253c443680af06aa5184a6c8f851be54f7643a869127b94236434957510f22454937864d04ae134c1ed9479211a1984841886caaeb55d442a92ecad075864b4154158f2e5052abac25725da3d1c276835110d2193448a825707b651e4937908d0cc2420c4364d638e6e1cc47785173896e21b2ae3c8690c9a571a892c25722493f1e43c85db10aa3afa892d125067e3f1a892c32d224a21b47e394bb22e621e479183db10ea209c9d688690c9a134cae493dd083e08b405783811ac60e6caba8d0327b1354620e9560a24b19848b988790bca3f1ca5d833f10ea209c892917310f23f1c19f8875104e0d54116832d0cc217946a894bb1e460f6c42a9615214a21a432684d32b924f74a3292671e4e09d401b80392706393497c5125ac2a425a793c26504c642fc7938316a7bb21a49ee845f2249585638f871d26b647d44349461260d54ce7018fc92a65346e6a38d1aa7871e5c22f8f02a44b21e441392249e4f0a74ac8546f8c9a51ba83bc8750fde154c3e18ed89f8f0f6c0658f5eabc321e431995e11f8e4292a1ac8790bca50d2744d54327e5579e5eb95e69dbb03841d94df3ab22380c01c8ec89ac7358c6f952719c8607c49834df39aae0e0284ed09d10e950de43c85db286d42762ab909d1ba6166a9eec45f0f2e21d441387ef275a4f743658df31f954c1e32684d31df54f667038e8b006e09d2a6dc0cb29b557867e88f60a72321a42508ecc9fc73f44a65559181c65642a0fc1591acd573e954962ca9cf105ca7351758e162212a05d40b18d9409e8138326a5db0d446d1517386a245cc6d156c7a712147a7d5c0cb1f555b060ac815b2109442e4368419015e407a85ac86d083242d2a90c6492a4243da8e1d54d029a470c9064d19878238d2b1dc6611cc951e67e88f5eace32f84aea91a5281a3974b38517386a2095c91788690c9a0f6c7af8fd109a63bec330908310d9564606f8e02a3170cb418c54af9f4a42e26cacd951b824d628b6cb8d10e245c48b68ba3174a52bc5cd86ff26ee4f44aa8cae329f1528e30d94a32aa15a869bb96a0ac4b2e6caf6548b8abe153ca4553819b0a1564b5955c390d2117429790faabdb2f84af653b390d213749d9510f896e443a779c66125cd4c8e1ea8876a5234a441e988769d9f2484a944d4f97625622b1bc9e910d227e4af193492c0b3524831968ea957452ca5550cd96f25a44b6e96872baa2fb4a06917d234a314c8bf94252792564a755d68f2282418c6a455efad3629daaf6c87116f2414c5c08bb12b1257b2b44c3bb2c5f078cb17518f86965072b2ecb8d10e22b0c4368b792cb9464e7cf83c10d221b32a96c7c50d995b764388b8d20a65742b17c09b02113f1694c8d37a6a65882948d2911a6e3f1415584171e66239443b529190da34dc948962f10d61c7c38e887707a221c4b6e920108de3fac9ac94b910d13f167e2887107a221da8e3d2bf1c2a525a7e2c86d1a6e4a44b1788792dba1c7c435871d240211bc7f595d326b2115c43456dd8e3e5b72ae0c79708ae3c0ab17c86910ee23946d1962f10ea1a4443795c110ee2394a5b83d110e203543cb8d3705564a44435886d124a1c7c407951303c601ec33584d72b3e11bcb5c94591f8a4fac8e38fa09f8b) (ReplayFast.packedGroup 6 0x21d42ad88291bdd44f643788550bb64ef4a90534d90f221543909435a86a24ac9a6546d8bb620a48525055904e41529d0c85528c956c6438832d1c955b4e63a8c65279250947ab8c029e4f032c85f54d9828e078c7e053839b0636147d653b99f3e430aa47c86f09a6543a6fed62d20fa51da866c0d50b1221ba9b3d3672185599643886b92cc93cc68428f70ac2b1dc43ba8884abdb108441f9114a63b17ac98e4e2190d21e4c97b52c79d9240fc68a92c69f2759a4af25671a30a59c2882cc012819437e79190de9b9f09f4a4d54538ab6514ab21d5ff2dbb21acb6e8ebcacbb08bc34d9502aaf7032c907886aadbb028c91050c19f3e4302824c86f24024122affc86b01960f6c8a2532f87a64cba7dbc87501363eda80ac6b928a14f1643993c521b943ee8ad886b14ee29fcae7529f956e4d84569929ead4f4e242378e4aad2f0c3c26b8868a7eb19ac26a846f27e956567038fa52b29348668e8d21061d522e6bc948aacd34e1c8ad8a7f2c5a2ae489f96691ef937361158353278137567cf8ed8acdb4804b36557598ea358e8148d629f5321dc06583bb2c65415643c88550e2e425a6d2c45f0fde166ab22ce331fad5786436866124f951ce97994729b7736fc7024d5590ee032c1e68e9f876a42fa6f5c86909a637ac74f8d551b762154605891510a6213caf096451b4a2e34438905314c64dec8c1886b255229dc53f962d157a27a49c3961b15722b4c82a8e6322ca21dc1268b7922d245c443a869110d21e5c9f5942d2676097c1308ca7189a032c63e8c5f07a63ea48528421200e3e7c3f5907506aa46b4706957516f221c48298b8d10d21e5c43a8691189a3754706887110d215646e6854f155e5a5c56d94f92d4e58948d388371c0a115c97990fa9bab42bc6ea8adb1caa2abcb4b94f92d4e4ddcb128b8120be20fc80a8b9710da5624b0e96ab2d0e2bbc8bc95ff22fe5b74abd55759d6e3824a8c905b1c3247e47029121025646d4ace940500aa55d441f8e4d00c2597441f825f049a298c9bd918310d64aa453b8a7f2c5a2af49c3961b15722b4c82a85f30bee5aac77d8aef1b8258c44fc8e552c855976b2e8aef2512505a6d2d5e11aaa37ac48a886b1b4a215448a8deb1d3e3554531886b14ee4aa443b80cb13d24e1cb0d8dbb2bc259144389053171a329c9bd918314fe58b455e8ab915a64154434879710ea1a446268e6322ca1ff46e788690f2e21dc065845d1e960f4c85f4dcfa676373c1e9886a9b9f3eac7af90bf16f23e7c7a591691f4e42b4ae08c5f22e202746e794f106aa4b0c70486b71c3237d4933942b0e925a5c71b849709fa53e47028a0b1b82441441f886d015e5aac77d8e43203a3e4c81f812b01e23e94a9c817f1f920ac41608d110621441642a8c0b18fa58944fc8f7c9b4b4294a5d8f68ac873df4b12557590da3f247d29574ad4f57948118aef22925aac56150079f4e42b46e790069f5321dc1e98c5f0d221e5c9f5824d285a4cec5bc9053019631f4a5d87c10f8641d47cf95c1200e46a46c68e0d092e423c8d68fa91c66588c8f6886d15862bbcb5393d12c855916434879710ea1a44435887701960f6c12b8fab1ebe42fca5d8f9f214a3e9c8568dcf2c8a3694882564590d621dc12b83db10d21a449878e091bea10849339645107e21b4057822d0701441622e86caac8b50ec196828905720c5aaf0ca6310d629dc9548877019637ac74f89e9270e586c6aa8dbb194e4dec8c18a7f2c5a2af455c8ad320aa21a43cb88750d22313442a8c0b18fa2454429884f1cc6459440487130ffe2f844fc960d2b864d2499d95e110ea21a43cb95c326764d243898be114c64dec8c1886b255229dc53f962d157a4e1cb0d8ab915a641543488c4d0196398c8b293eb04ae09344388b8d16f2414c8b491712c8a21a43cb88750d22115ca8c90ff21f61be475b872f25e61f8c8828e20ac8b4d64b2294f926ee2e6c5d895892bda21a43cb88750df23adc2a790af1db21f8c3649614abdb1b5482d8f9f0fd657b404e85551b82040c79895bd03c62e043308aef2bfe4332af6c86926921e5c4f48c4d215e317caf68f7d210237f472a55e1abc24d6c1ed8fab1ebe42fc5bc8f9f22d23e9c8568dcf18be51647048fa328c21b543ed87e115de36549798efb1d66198439c8bcb291d578643a933b0e26298c9bd918310d64aa453b8a7f2c5a2af44f493872c362ae4569905510d21a446268877019631f4731916510e22e3482983d31f5642fc5bc8f9f22d2570462f917126b25914a7c96251f4e15547be5625971a5124b124dfd9bfa4bcab0ad2f321f544166e69104a9e321dc1a98f689b7721a43cb91df09a621a26aac8690f2e3a7c43a86911bd620346aa84d31b75355640588691d3e37ac4358877019621d434888771ed60f4c1a893eb04ae093483a88711f3e3e9c8568dcf24b550b637d942c9d3f21ac43b80cb07764f626ddc869093a36ec759557f9b0e1174abf5657a286595a9bccac526f13cc64f4886b255229dc53195e51efa2bbc0f195589bd721ac43b80cb104e21d41dd93d89f2f21a43cb8f969e0b21dc19f944d2b8f46b492c5533a0f654ca9ecc877067e0f4c862520396f25b726b1d15922ae39faaefc4a9211d427602c90d4aaef07a404d8102a28b04ac01b8f80a56b0f0c95a514b955e21b45628f7b2295)) (q (ReplayFast.packedGroup 6 0xeec772906d20ea58bc1be837b29ae41629ecc877225e4f641e980ab2ddd5cc643b92cd03a607440e584ed27c6095c43488710f625cc4ab8963aae635cac436572fa71211bc9ab5571ad3655c287fc49521fd48de3939236ae5b4b74a0e5041842a41029cbc32d272d484e4398289242556fe19695bf10e1533eac294cf020555e60469578ae57024c9b7556b94ee21ac43489e9269255aa98cc35126313666a588d98ae5338ccb93c66509d6599ab92ce051f425232ad5c45d08c23824ad59654ae47246436757218792391a89ec72b0e5a21bc8fa913cab1f5874ac78ba4ac374e1cb0d571f867e41d2abacc65230e55d26a3cd4707014b1e43580af07a637340319591258d3e2ea5d8f8aae3b107c9b652b99e6e1eb418a4fef9fde4ae47f64db18f6258ea823c3d106a2411a75ac4171d693d1620b8f44a22344446d8904eae3713ac3d68daeae3321dc06a9060ae2f21dc07094caae2b4fac8614ed381563b4ab1ac32d2c6943f643492350ca6128448290fca0f307cc1eb9078a45f21dc842922eab2f21dc8428f5e9dd321ac81f88991dd14ab6956959727295c4e72083f69c273e1c7098e2eae23089417282d8ae1f54140528e069e4f42b47cf8f26ae1b1eb435c94f2ae17390c32f8ed6ae133e7c99190c4adff5bfc43c57078d36476a98cc3c126313d0e210883f1e854c661239318ae0b5274702570390f21c7484a570190f21c4c84a56ffa35220a484b4edd849a3b72b7ec4d310d1514e3f79452adeb5bd443c56fb92321b4ab23c1e32c8d5be61dd93d89e8f095c7a356f79f423682b7ac35104be0984720935caafb380c83d957cade721e438b9094ade308bc76d52d1867e4b429bec87704ae49aa998d3311c0d4a4e7d09292ada72f545f7917d22fe4614b69937ca2e7390c0f891730a3d517e76a94eb28bd584eb09901ea8bf390ca2f886ca8a7514c43a558fac3a563c37f8ba2acfb018cb3e50f39c7202bc827511d8a6a4472b22cdbf1f41485e0f19216a1571e5c41987ed0c9e42aa89dc87707a60d4486251d18bb6192c8e84eb1883e549a6adc87706aa3d7a80ac7ad20293ef643c83511b4547861268faa9e331254753532b90d60f4c99554b5a96a1b5281ac32f206956c69728e02a86321e49ac9430a1cb4394ad852078d76481a880d10110e13f667bd929910d9548e0f4864b1ecd38ee71d8a8923064dec53188b3151559a643580cd0b154b862108840a00f21cc3cc83249b4336848035657acae3df29c6c8730f2e4e326f9cdf310d549ee93d92e0a70b05349c253e186a24f827a4c2571e9139a673496689f2739a47c9566dacda21baabfcd852afd542ea858870ad075a0c43c53819b1a4e02b76c14b2dd95b46b6888689e833d044394dd587763752997d32f10ed45168a2886aaaef1934abb54dba9b621da74cce9910ed43ee2699218a60f4c1c437548d8b0e5232b52d6a510dd3eae7d588769a33091c68c523fa47e21e29aed35d10f158ceb198876a22b0d640b1936e9e8721e47a19114a12f21e48518927212d3d4e7a98878a63b1cb498e54a38c3a528aa08c715282138be7178bf49bfb37f487d545190de058473053fba7f621c29e2c05b2789341e6838d03272947066868d0927295b2eb658876a027390c330901ea81321cc10882e521ad5b4629896d09d673acc0f49408acd721d4627966aad975b2c435830d04be0984809826104be5b2c1818309061a4704130825f1f9251428e0c8792382548c20d9223074a0e847d98fd900ca435478c8e3702fa05ec766936a9e33019486a8e3710f2106c7ec8fdb10ea21ac78c817b10e647847668fbd0e1e356a809c86f251649b2a28d48704ae0c349f591ad00ca215443887ad09d651448098872ad970c349f5887704ae097c13088712d964a2c758913b10aa11bc3d684eb2c8a514443988692dd6383c80991acadd72154a5c96ea9ef33af4a9b513b90ee0c34130825f2d960354a3a5511aa2238142ae913aaddf0d7c7694eb190ee098412f96cb25160c2475856cb90ee093412b887104c2097c1818309061a4fac43796cb10ee095c438886f2dde1c5c9f588550f1e3de2b65c8792382548c20d9223074a0e847d988751fb2019486a8fdb1c6e3c640be817b10e647844348ecd26d61e3c348870f285a5b2c87956ef90e621dc186826104be3f24a4391ad2ddb0194809524fa932493c24a851b1d4d5bae76894f29a2f42a468b90a6adcf21d404d96e6add33dbc43855df891e577ab73c3c520755b9643b8f5f115a42caaa4d5491c8d3dbe43b909729763dbab61d6192535369e70b8f86a9eb208ca7a4ddb9bb621e2a82d03f1b6654126fbd3eb277134ae43982151f05548643791f52a4138763b787a31c3949e62ae854f24f13ede43a840d1f6d575e43785db2bad3ede43a820f1f6d48f61a3923ca16f01640a581809a4f1bec8764d2f9a5e349c85b4d359a6a34ac85b50c9836a049c86456df836e5b7a7dac33f1c0e3ed41098df6a7c310649f04e2f97ee4a9c71750f19f96382425685269e93518498c56e18bb620a485152e381c2518497150e584ae21c2a37c33f04ae51bab71d2f71c115b7e02d817e9f333c8cab754b591e61b429cfc873080e0bec9cf5135a7124b4a6dece091f5a57726d9d03f1a2a389a863c8a9218d3d0602d82e921b550d6a1a8878a88b) (q (ReplayFast.packedGroup 6 0x45ae8b5916f2ab62e6aaf4c9f91cde51dc6a995e8a3872b9c8e18ad0a04721dc1ed9596a29b4e1c8a6557390e221ac237866b24123792b60d6c124d5442e25b8dd98f6214aa9a5c64b094220d49c055dd8f261ae495b50058c1a4014aee52b7a56e4a646efceb72bbb577496155eba6ee45c45cd8f4f2bd552b6a5695e4ae4750b437d845d2e4535860b781730205355e6ab8d6105bd46de0b9816f236d36e653f962ca90352046dc8e04aad758c40aa8aeeabd305540a68aef2bd149e66bc8d7d1b0217b493c5567a6465b9285cd0b92acd377616f82d91e6e47eaae3c25710ed526e0f581f3110542c623787b50fea3b6a93fc6b924fd37a606c94dc9bc7521c7014d71a6460f44a118870a00f21bc3328f729d2f2b445734dfd8fba1f8c442535d9c664fd2b24c871171a414cb244e658cd63992688cd11214d392e4388355286642146888e4aa07f21dc81f887926ba0d741ad941ca6bb07449ae903fa07e074c6fe887728c246d44388e971f724c8c43b903f1bfa51840e991b510e23a5c7dc83d3240213b4332846f1b5e148c43490072e6235c46cc8de51bc637a46fb90b103a646d443888692e6221d43e19724a16342c46df9724a7774eec43a4fb990d2074c7dc8f5e9ae348040e99461236a21c43328869284649647dcd3e31c1e5c9274bc869207e074c43b9461236a21c477f8e3300f601f4b9981d1039612c44368e971f72107c9f1936d21863d7c19783291ae20efca4d4dfd90ee51844f4938722b6460c4fc8869269239e46fe8abd09da072c0e897312e66401c81f807d00f63844a0e95c71bba55ac55c955721f6298c6ef88750f824d2c62f8dd91cc64594332935f045e31340e98c7d236a52dc4388b8d16f23bfc237869722165c3482991691c6636bc7e693d1181645c499d8e73290e359c561957314ea53e48a090232c4a329c14d971305aa3f6c18093b924993776708941d200e37646ee973110ea1f0481f866510d201ec0e981d1039613b431b885310ee51848da887108de1a5c88585231f9a158476390c5207a3e7c92694b50df253d2ae3c8690bca19947dc8e3323f63bfc9c490e510ed5ad6a5d90c2a55b47d49aa54b3a9664ab27bcc2891ef13516a3091b4ae1f2abc7bd9146ab5b360cad6503f90d621dca3083d303a63d7c435887728c20f4c0e981d103964f8c055903f21894386870886aa00f401ca3088769a53193c4279370ab5b3614ad65117a22e21da85ac6912b813df653b886b14c63df2b97cfcb1e853c2612b9396a22f0f6c1238faaa7bf105c9ef4f459e8a21e2803c1d126ba401c4388877222e21ac0e98f091e1611bc76d53bb813a4eec49590b09e13401c4388877222e21ac9f58f0908de4842784d007222e21ac9f58f0910d221c443b973110ea074c0e881cb09da43147cf948d0df21bd403d93e31dfe383c885972f0cca3bcc2588edb0a4646a470287f529ea1a1c926500783a646d2813d43f204e401a774c0a3024e3ba29b7c87305120c7ca044eaf8e3256a288bc87703a249646b393e2a1c302ac81fd03f01de4382885c86d083e3ee4b978e331dee4b1ab99d733221621a443b911710da3abc0e981d1039613b492c83d327c643149b790b501de4caa885c86910d63abcb9981d309da42d643b8665223e46d443895a10f6211bc6c586991db63b2c9f58f0a9b6721b40578db3216a442c694970e9a87350c6a281089e87192c9ec511789da07440e9973110ea5ccc757911710d23d0cb5a807b039621dc8da887129d25cbcae3886aad6b198443995992d6a51a27a1d73303a613b47a181d12e66445c43987130cc221a403e8eaf2e6221d4276926f10e23a747078e9a9e8721ac92891b510e1445e27681d12e66445c7a1970710e2072c0e994e91b624e244358661096e43cc71383d310ed5c1eb9981d323695a2e3ed91dca6af1a34a5a51b590ee0f448da55ed90ee095c7b851b584ae3d7a88bc4ed1d5e18bc88b85e10bca21e4b9981d12e6221d44348e9d10e2074c43b82571ee13a7625b88731b623dd4235868f0ece3a74b5a9266a22f5ccc0e885e510f2100c88b4d3da7ce34f294bc86d0cc212dc94b4eaf90ee3abc43891b510da5ccc0e881cb09da01f4a748db1271211acaf694071c224d5ca0e55ed90da12dc33095e1252e21e4af6972f1d593abe0e9973310ee0f4412b8f5ea36b21a48da97332e6221d40e98eaf2d1601ec43b87b108de199477f84b32e0e49647af8f0b1b8e0f44b66570790ee4fac8d694b91c1e38148d48eeb2e0d5a2eb9981d303a2072c435925910ee4cac1e990c500f646b4077936e9d5f5ccc0e88eaf2d1658ac8da568b90d60c1c92c562b90f21064b9981d1039601f4b1594e9015a1ec4b45901ea36b46d443b562bac5621e28dac8712e66074c12b83d11ebd4fe69c48e390b564fe290cc0f514c555ae4fc956b2432354a684cd0d1a1202548da95f8ae67518443b55718a661e8c29256ef8ab6166ab17c87910aa1c848e95215a2823dec8114d3590d63ba469a91b4ac2b58545fb4f7da5523df27efc09b26d5581e1969606aa0b54147ef51c5878a4712b98d73110ee0d241a5941ca38b47148dd8ebd00624852a11d42310d54f6624d8ea6ae635cc44348877259a074c0e881cb09da0c1c18093e304ae21c4b9793d910d6199404990e126de38e4436959f20c2) (ReplayFast.packedGroup 6 0xca46b58314a173430c86291ad264601946f88feb02f242e27a3c86d0cc23d1c436866110ee0d449f5824d223221dc12693eb06a20f4cb9f97551baa3e7c43a8dbf0a9e444492d8868a23321ac2c2846f241e158c7f5911922224184b848dcb24b621a2a2ac8772d7251449ac94550b0e364c435973f2e863d2aa2ad41310d13d1e7b496e510d64c8c2c2856328455ae69be8870a6331614826545190ee21bca288e0f26324f8ca895319853e1c5c43794511c1e4c64b5c8f47018e515440790c310de21a40638dd5013a1e5c7a5846103c6055471e810b021a48c27a3c871065a3d1c71a923d07b6346418b807b00fa50741df9009044e0afc8548d6f1abe409ab5cce0f10de0d6ca0e9512a6335144707886f101e21ac43b80d5263211bc1a8951327c65ae47858feb10da058471e8e43284636fc6ea90c2a63321bc43b94511c1e1c5c389829f10e20cb47a3825700f601f4a0e83172012089c15f887104ae0cb406a841721ca4c641e8946f1aae50fc68b9018ad7337046ea90c29caf37046ea50198436406472b545190ee51449ac880f124a1c7c38e96b928c621bc06a8e432cf1518e434886f28c611ac1a8886d1ff24bc49669566ad7321c412b926aaacf5cdc23583511f42559cb5c546388d60d4443780d510da4fac12688690f2e115c7fc8f4b28c65304b5c932321895ae63cb84571e9621d4348973f2a325ae4a2c5451a6b2382c38b886f28aa2034389871f0e3a0a7c20d816110ee0354a28907914c64dec8c189f91cde51dc55e8d531572555c731916515e258c48b3907718be551c4348ff91816313443a835110d24d244f4886f01aa27e40b08af117c2414c7d0879708ae1a44a31919318fa52dc7cd973f285a2de4b2f8b8d14ea4cec9bb8e7322e22e6c7c98bb1170256245cb961d2d0e2fb48be917f2ce2480cb4796231dc141e6438832d1e8e41e412b831700f63ecc1fb80d525fe3d246b98d6d1f613b8643484a10f2e115c8618ee127c6548a83bc86f01aa5b644355455901e1c74a2a907726b259ac43b91f310de59844348ff927ba21bc9e694b6a7bb551c9ee566b8e2e21c4b83966aa0ef515483b954710ed5156a2a90771c5621a4436880d0e3e1c749564e2ba98221baa2ac86d101a1c7c38e935928aa38ac436945526b2203cb02966110ed38ae71588691c824faca0a824d10ed390643a887727d6382c06a825f1c820d1c43492ad1ffe38f4435961f2ea938ae407871f0e3a38ac8fa8fd10b2221dc6ea93cd218538aea2a93590e3a38ac38b880f101a249414f832d062e5a5c43495c926421154a498ee1246638dc39a91b302aa4a7443a93ad261e411c43b4e2b90e238ac434561f8226587a715c46b1ff2481ab30c5990b2e164c0f48e0b01aa3754b30816907d6059c8d690c2acc33d9c03f807b1f66430c9f582572cc238aab02c64d10d15156408880d0e3e1c7443791f528a9450e8a19604acd70a7c438832d10ee095cb4b8317264221a4a49845f101e2494b35880d0e3e1c7440888691f12055414f83ff1d6959ae43a86910fde4934a2c86caab1f2e345cb88712b1e3ce45bc5273989e45e48bf92732cd54af614d92bc9d370f0474d5605ac0a4de2b7dceb72df6377a78bcfdb104e3c5c1fb557da3fa55f2a04c87305125022927c869249e3812a0bc05700be0a5c0af9416aebb21bc90096a4ab8b20d4ae24fab90ee0f4c7d5575b90f21c4c41f8f52aeb313ac42a9014aeaf0a6c75a57558776032c83a4ff190de134c9a14db590d2117c6da4dd395122a2c68395d90b964ffe954886a9e733ce49ff961cacfb06dc174967c9e5b21a4a988f2c9b97372c6e98ff0a73749349cd511390f20a6c88957538842105c8524de39b9a378ab8fc3d32e3d5d462c490749ca333f467b8e8f1ca15d3e201974d86a20fdaa62c58529895d2e439871325dd5d26436866b0ac63b12ba3c8790e4e50d2ba2c86f1f0a4bb4435541989ca12c4b334fd383c63f4a732c7a91cc933fe43a8cff041a5062ad4c5eb2b5150b63cb942cae871e5c43457418fde49a27c1c87300b23e0a881c68d22061df41758872ae7f21dc065913aab27313462995929c47102c0f383211c4549960659264ae7b09341d9573b9c5e462ab9ccf370f5a0c5a7e1c3511f85490e83d9242a5d7097c975510da5163a1c7014fc382aa4f7a98ad43326294bd697a8fc2a3c721d42aa91e2a94b5294485910ca08b21ac43683d320895cde43b824d26715cd62768e2f21113b0e2b18ec2ac57186c0dd886cad9b2fd43bc8bf6a7bf0a349ef50c7a18e389ab83c877048e49aa9a8c14526a155d69e495749d3f0f2c74f510f84fe373a724c871065a39226ecc46f1bb1528ea51883f221d36cea5d8f68a9731b04a5c51af8bde46ba904c66b2411538ea7187171b6654da824c86f1dfa412274dd1fd217d3a767198421209d482623787ad24115c4e4358a7520fa36e26dbd29f2c61594e0f196529d273a4c6db92baa78f032c9e3516f87920f3c4414d43812a350c0c353c59d7a4f1470355afab5e45226d9c2e510e53ba6774886a9abb52ec21083e91ea53b06323864f1109571e43488750f2e1a448ef95c3249a3822688cd131a2138be71781d310ee571c1e88f5e9c5f518443b556faade21d26d3cda71c5d411643590451d8235746d95615ac2a2fd2a0fc359283d)))) (q (q (ReplayFast.packedGroup 6 0x40b4b435415a4064652a00d4012819365e4398bcd1eae54eaab5d215238655aa6cdcd9b1b2e1b2a967cc6d18de502c99d87e5259d5cf61e983512e795b4e5bc95eaa04f298c813558d98fa4aa4561886d179a21cc8a08eab170644346c9958d2da6445cac751eba3d646b2987d30f23b95cf6065973c9c834b3c2925373a85a1a149b94fc7a9763f1ab02c32d2c0945168a28f78ac0b095c7a84e2ba71238e42d590d0a79b59d4aba52bd94fe4af29eed3eb1e363c0ab97cd8b2e5d354e5628d5310d940064fc8e6f2a5e411491192a92a4557ae9118e572c6257aa92fd25f200159860f8973303bd59aea9190632aa1548eb079454a6ff31b4637940b0fca4dfa6b6c2572acd40068008e08a6e3192c427882526e13dfe3ce8f7e9ae7138442a949aa39309248e44f499702364a939d63126ee54ac7a792732c022e8c37e8ba49aa7583c6a955218e6642027eac41f1fa9364e8868d92a1ff117c87f95209dc34bacac856238ab620a43f7938124d2362cb5953cba30a4f2ab69c873179a5b4a965c877068e4b2ab38c55b1b4945f65788e2f15dd597e3c98ed124fd469e35b91a69f373ff424b874f0e91526e3909332a8731c744139438a43719949c7507793f221a44f494b720ee134c9a492a9257a583c55b8e7d1d062abc531921b14ed36de53a886b1b6e3a0ca4d54b79b6e464a7f0cfe12d72207a8c9ca7510d627e443489e926923a0c894507790d227a49a48e78ac9f21b45628f7b2c9d384e7098c52a7974f2c6b14d53959a55d67bd9508a63f317c8b5931f17da3d5c8bc8c0322fe5094aba5477955e3b1a921cf392d3156365bc902d2d225634b694cfd90ee33f467c80d124854d465448a8b2d264d449ca4f198c963c6283ccf47155e4a7aab3c87707b65b92b0cc3ff2eae482cbab8e112c3259e61dd80d9266d4b162bd92c4a8c721bc2ed96a4ae5f5cbc4344f7f9b6a3dfa999c79326654fa633193e8a033390c3308ed4a87f497479750279d56480aa83c28f2a0d4bf633092fc9abf52ec81e83d310ed35be43b83471f714026a029148a34f1a1c8d350cd81ca43344354d198fb638226ccc46f1b324e3a7e6c4d31f99569e3cb95a69ee73dcc437523d87764daa894c9f92252526a71ac0cb07823aea918cc6d0fca31bab9ec3c12e7950065f095d4a57f4afca0055899a9e556cac4574389a6032c43586652af55c4e9c3971314c547c643a8e0323e2024c81d4db794ea36da6c9d6012b1a556eaad8b969fbf078c7ef4dcb81aa078c0ef509d80ca0a3c84e56a990e61c7cb5451119c86199476a511981d24c426b5c33f07a2095cb72549bac1e4c5c73e54e58b0a539290bc877235a3daa7dcc877235a4b32adbc86f212256dc7974e6d8a5249247365577877655daac5c6e50dba1b529c3d3872c5a562ca48914ca63f2f2c4398c5f263d431e863886a9d8f59d4a8495e529ef3deca7b4e13a81a384c5ff50b993f24d2474152bda55258b2b2cd65910d15cfe3d0878d0f1538fe9549608adb3031cb6c531386a608a49894f738c9a3dca7d2c28d082e5864ba74dcf9b9e0a147d24dcf9b9e38fa911d21526c1586ea1293c9281a564aa7bcac32c115ade43b83c12d6d476e7d091daa8ab21b45628f7b2ddf2b34aa85115811e4452812d02510e55a8e3e487cb1e0539be737962d2b165244b514db7a08a29fcac5971314c65a8a767cecf10e54ffe73e960f14c641f49ff4ecf8d2220d4767923aa2bf457c6db4e579d0248548b293611cad401630790049cf3411473c558d97665632b43cbb32d0d56265d99588a2d72ec4b435449a89245aa886d44917394dde9bb916aa9f32b94a7c55e595ca579271dce3b1579398e71d8e62a307460c55d5215a3062af2740d1831cc5553eaa78e80a293553c8a44e7daa9e2ae29c3d3871cf9456e9c3915a9cdf39bc73e53c5a78a21ca734ce6924294b1e03292c6a6634cc44384e9b9d3621daa62c5d729894fb69f6910ca487490c43b5653aca621ba949cd8125253cc67988876acaf39a4b2b548b8bd2522a9d7d3af10dd50a642a9428a6334c6443755c5ab8a21cabaad75510ed3b0e2bc8ec2a41313549044e9f9d3e21daa52d4a510d54f1e9e3886aa9c71c84a71571fae3e21da932d26510ed35c61e98d709bd337a443b5055a0aa21e2b70d6e110f13d0e7a18868ae570524b955453a8a621d2b81cd7f2e0547868f08876a8db51b443c538586824e12ad4c71f2b5133fe7218e330a514bd697a886899f733ec67f50b1a16221c293cc7c324f1523635d948c9b3336bc6cc52bb8af64aecb7753338d724cca9d7c4dd275d39ee53b8e3b1cf6515457794f72c62586c91153ef8e4e4fba6dbd1651b6d395eb1894f69b6f36dca7b5089853e49faa4ac86d158a3dec8b150459cde456a911cabd1572555a907c86d158a3dec74b4fd5815e3f527a3c86d1586418c74b54559cc62af48b25451a90e5c72b5cd6b90e265144402880f1022203438b871f0e3a0a7ca2a8f4709a621a27a3c87706a23d1c43b8351241e390c330866510d6032c7b492232089483e9078877271211bca4a886b2112395cb9f520f9c1e21dc1a88417241e383c43b973f1b9a37546e096ab2111483e4358585209a483c95e8161217221dc1a892bd10d6161470784171baa0efc1da8dbf28463b1c7858fb9242e0fe48d6949b00ca) (ReplayFast.packedGroup 6 0x2bbc83195a90cc244b42589381179a3bec40687ff10123f2c65396690b46182493b87eb2d1559a6b0f8875292e4cec6268b7918fa35dc6be915b14c64e1c90a80cb25523d5c1e98c0b1d022f8453b9669229a1634b078e5f231a38b412b93972a6a4bec37386e31b5538b65c68c5f1c594636872918d2d8d4006436841f015e4004829911510ea20a46c4887707a608b48da8257070252eca9a930ea22b2e3488a8ca72c364a042d385a92bd602bc130825f286647a2af5cdb32a6a4c3c8ee83811bfa317c11794591f9657ac76d90eb1bde2f346ca924ea00321dc43890e500724c5288ac0cb222a485a73dc86909a64ef478c89e914c64e1c43b80cb25523d5c9a483d32722176cb978c0b0c962bbc5f0908721f23e3453b8e7b1c8614644368ac5229a40744fc90012bc63ff46a991451eaa2f34a248b8d1706563c7a796cf234a4d148bb9425281a38c4a25961f27c2329c63e9402a77b4ef443680af083e21dc06592a92e5e0a247ab83d32722176c60588690c962bbc6c4958d10524744b0f91e116f23dac43b83d32e5e4e448e891e116f2587c9de886d2b1a4aa47ab88690bb6302c3258aef04ae4de4b978c0b2722587c6268f5717c221dc12b887120a62bbc4f48a63270e456c72b92232c620f4c8f08b7926ee2e34a958d4f22ee45fc12f826127d631f44278853255221a4269864b1b023e94653952f1aa62e04b2491a5284a4f24ac9940d268a12843cb908126e6317c9679624a6f35d74b0d93e1194d3dae6aa90bf1b6653c46ad95351ed60efc6538ee926f25d74b0d922125fd4de634393030d6e5164a5a4ee9883e21c4872822d065a00e4a93561b989a2f84438905314c64e1c8ad8e57244658c49bb8b8d2a56353c8bb917f18fa29dc6f5914d179a354cb008b8117da592460193452c3547469de886d15de27a48ad8a63270e488cb18841f1cae2b1443b80cb25525cbc7ab88692692134c9c885db1816192c5f0908723a229dc774914d10e22e346a989f92bc6414c8b896cf1eaa353c5c1958f22ee4694a128e3126f221dcb97886d083e032c9c885db10d2134c325908723a23ba405783d318162f84126826104be480caea940d2896587c63e9403194e0d4489d91bf1d4643848d65379ac3e31349bc93c92e7a329c63e9403281a4f2c9a2537997c2480caea940d289631f49bc9402ab1b587c43a53bd93d2456c7408a63270e48548b2887701964aa4b9782891eae21a49a484d307a64e442ed8c0b15de2f84831966f0cc24fa44278c7d2c3e478443a8c4d16f220a46c48e7713f239f4aab963126ee4ef47b58db32a6a329cac68f37065a21c45c690532aa656b48ee8c5f2c4a38b47c98bcd14ee12843cb942f2eba37d4a1c558d90ee032c434966f277a4cdc1df8f6b194e0f4ca9a8f691aaa4e446d98aef13d2456c7408a63270e48548b2972f23c22de473b934913f239f4aab963126ee3624b0f88751052313463e92a90512134c2ed8c0b0c9641fca9895c32676317cac6930325f61adc6f088711c965d4c1168d24ab1b5d7453b8deb1f262f34b128f4f045a5634b219536a77b21dc434966f1b12587c43a93910c96134c3308efb0bb64fac12b8871277a37aca17846f22794ef6b978c0b10d2587c43b83d32cde478412b887115de27e49c8884f09a60a2443a8d8927d21984aa9825f04c231f48318c4d1eae2f845bc89e922b6298c9c3921510d24d2473e8b8d10e2414c5e68e8110ee3e946538c5f1c5944f6bae85a91d2943fe434879d21fd48e63ce831f0d6e48e274ac6f50d2e3a52774c289065a57fc7748fe6a1db14bc87653e990a64fa29c8cfbd10ed50be434864b09421e5c9a5942eae5f21a443b84e12e5e4e4442a85db227a3e549de91d32cde21b4841965f10e14e4643b972f10f20d4420b939110e60a34799572fae5e215443c887706a2105c14d8f32ae5f5cbc626887513d2456c5319387242a21dc06592a918be21a42708aef17c255fcb578a771cf64534b0795572c6248b44388b8d20a645c44fc93492cde38848f297591f2621b4562933b10e62f3491996cb1eaa578c7ab8f4f17da2e0cac78c7d22ee300c9a291811cba46149e48c6518ea358c9bccf6b194d48b6434957f0bb6192c79e8e432d5e21dc06583d3045a4074b37886d2106107c0578ec906aa42341c0557f9f7a21dab97c8770776032cb8f4d8990d2134c6c4972ea34b2f848d2955b17d95a1e5f0917b22ee2fb47ab8bcb1e91556e8b5955b2d0d511e7f296cd288d4c96561886d264a501475553738f2e4dcc6ce531fa81648c444253cb97c22e0c5cb8f392d0e2fb48bd8c4d234a460426984a118be192c43a93cb263e1e5cabf922d26754f2e6268875275a3614aec93caac972f845ea91a52c95511e78a9446aaa731b4637940b25564ec499d87e70fca4bcc17484652b7e554c89353cbac064f2a919cb8d10e25b3c9194eb59c6640ca8e8c4d323a1451619683dd045a4512769c3451da556c694695b0a89f0a6c14f944ea8831c7ca204f3997062e5c79c5191a0a646427c4ced1181558ae56d962b15b134366868d0b257d36166c18d85292d36366c58d8d292d4eb66818d05257d476619f91d8a53b3834a195233a0a65802a49d1a92eb5572638b82571edd3f4643c85db2e8e5bfab0fc87707a60cfcbaa4fffa3524e6a816cb792d32)) (q (ReplayFast.packedGroup 6 0x522c43484d3092a3c6429796b2a91747d4980948b24be56fc97b932106293b3643485db10aa3b3424a9226adfb5cbc43b96fd207a0d4443c833f10ea21a4a3095c52e5e21dc81e835506a6478c43b972f2c8e40f4a308dc910d24a2c43890a30c6e504c1a8887910a60cfc6268c0b1eae2f848298b8d14c64dec74089e9270e48548b2934913f239f4aab8b7922d245c4a9792a906aa0d4c931966b2a56353c8bb917f1b12192cb7e8ca710ea52ec62f8ebf279250946018bed2d422f346f59441285e5394702935923b5478eb55886cab8b21cc91d871f10d221cc2508877207a0d4443c833f10ea20a4a5d972f1b1247dc9d987972b8a21b4812942f1bea478a8edc69723b5428e81e8877067e3134b238c0b1eae2f84b9794611b924a2c4389053171a298c9bd8e8113d24e1c90a916510d24d244fc8e7d2aae2de48b491712a5e4aa41aa835324c659aca958d4f22ee45fcb7e835110f2176c43a88292976428c89f8877207a0d4443c833f10ea20a42ed94bb2146474cb9788692dfa0d4c1aa84a127661a443cb952121565b44a1885332ade5aac3f58ef4a27f2f34b508bed180650949e4913f194e21e441e8c5f1d7d44feb55886ca4c7298c9c38e7d159a5aac5614ebf8cc23624438828910d221d475f82890fda498a75fd37124c731f4aa99262ac8f5cbcb9b8877207a5cbca308b792c8e21dc81e835110f2176ca5d88551d7e21cc7ab8be1179a298c9bd89e9270e4854434934913f239f4aab8e8122ca54bc954972f2dfa474c396864b0e56555453b913f2cd6459c9bb8f4f22ee1e0ca30833f10ea3624710933b053e20a4a6a8ca7189a0384831866118be31f475a91f71586578cb3d901d17023d240fb81ed17da592cb24822d04ae0cb474f973b064258f275ac87121ca08b475a96c6ac8f47dc436501d90ee5cbc81e94612dfa0d4443c85db10aa474c396864b0e56555414f94bb1d7e21cc19f887506a60f4c070901d2c8e372c705826125ca05d40bb965f2a6a3af47cc90dca03f3a34126901ea51738bcb02503d90ee40f412692592e5d40f643b83d3207a5cbc0708f69218a03ec94593e303a244ba945c8772e5e3da412f928b207a21dc1e9972f01c221a422f96fd246a21cc86280fb1ed2097c13093eb1ada21c4a4a87ef2dea20a42ad8ea11b1247cc33091ed251238cc8979581235a14bc70697411f2a4c048d4930329154a2e945886cadeb5cbc43b96f524b1407e18f903fae7240fa81ec8772e5e03841e9903d203e46dc43b8dcd2e5e0744a0e808f2271407e8db91f72e5d4a2e057841f03e20f4c0709259218a0984945901f03be019407b91d5235946de43b972f292a46dc436926f10e2414c5c68a6326f63a04561906322c603841e9907718162de462f96fd25523a846268be110d227a49c392151e8e45a48b8952f0cc23624b078acd2aa254ac6a78c7d24b24fac6e18873179a3d5cb50917717da45fc601942527923f0c8f68ca71c66498cac0852f267541de7cf90c4a3cb5544b5051b7ae5e46dc84188710f5a40fc8fb51b794c64dec7409387242a4594a4a91b710d255747ab972f10ee5bf471091e526761e4c325885516f2176c62f92a91d4231345f0886d15863d1c831916920ee2b34aa89377277a5d6493f8bcd0e5a1cac7a7955522ee29dc63e8d6d2bc65a84b3d8bed17023f0cb248ca72c954ef6438926f2e5d55764398717247546deb9788772dea3da2769ced306c644ba750c8772e5e0384b7c53f38e2e4fcaa4ac87510ee0f4cbaa503583f240d2a71c22529c5398e7319494a59f48048264d91a81648c46c892cead432de44388b8d20a65a826e1c66109a64d2cacf925aa1ef00e4915539197025922764d38908de3b22a0acd4928293d6643c828d1eb15cbeb97887321fa4e44b978873105a21a43cb90f72d521a44b0f8874a1ef4e44b978873105a21a425084d30bb6192c43b93b32b0a40946c0975d1bd643dc87c8f8d1b8637047218dd51d4246dcaae572f90d24e44b978c0b22b62bbc7ab93bd1f0a29dc63e8a7f2b9e4ebcb3892df10d2383463e84d310ee0f4c19f92eb1dc246d47b090fd1e324fac1308bcd0a5e537c43b91d910e2117c706915b1d0229dc53f95cf242a45945bc8e77171a4bac24a8f570c962f848969623101a329ca998f4724e5537ea99886ca5bf21a432585db092a21d4414855b0be23134427885309a6456c43b8be11b1243f478c92df0fde032c5e6852f259e3c24a6f8871171a202c4048d5f18be414c65393472da559c69c88869277a3e1432588772c3e21d4414855b01963e5498396711c861984097932b10d93e5643a87ef0afe160498053af90d2192c9de93910bb64ebc2698f951afe43fc24a887701963e344368f85241a390c764932b1a2a02bc20f8d8921fa3c64297961310ee0f4c436841f206a02bc06582892e3e0edc8eb8f131a5e4b42b09c8751052156c3f796130be24b1ca5d94de9f2b21a4325939109a6176c87b93bd1f2a4ebcb0f85950b2256344149300a77b21a49de8d7f1aee38346be8a63270e21dc06592a91eae134c1e993910bb65cbc605915b0c962bbc5f08d891e3214bc29885331cf6214c42791e118fa587c5bc8875189a20a499d900127225cbc73d961f10ea20a443b83d323c2213c429886909a64ef478c85330a5e362424a85db0c96) (q (ReplayFast.packedGroup 6 0x45948b38ebf1e9e2b14566886d122a21d4605961910ea21a47bd887313d20cfca4389f92692573c81d8f84ab9f2f34b508aaf14c64524b3d939117aa31f4ae7503b881a53247dc4d3d90ee21ac69e886f207634f48f88d3d10de21a4436955f1b9221ca69ecd3d10ed573e627887518be3c3cae74d3d90e621bc4f4915b155e460cb89929f15e258c45e6915f1d7e3d3c69e8d0f1d4a302c55b886b20fa29d44fc886926923a0c763939117aa5a8463e96709a7b4b7caa68e6790de078c73352dfa5be34f443c8873051a21dc43a8879068e3cfc0ad83bb1f6e47f4b418d13218534f669e887510e610348e54d3d90ee21a469e900710e63edc53a89e914c645345e6915b155e460cb89887525be5cc4577915f253e58c475f8f4f156e21ac77094df13f233dc9a4954f2aea31f49d7500790ea4b7c69e973110d621a426b864d200d34f643592df10de34f443b903b90e211bc439831f00fa01ec43a83b9049a41ec81d94430126507474791c92e725bc269ec87725be3a9443792df10e621d4206807b00fa41ec69e8a7513d221bc4fc886926923a0c605915b155e460cb89929f15e258c45e696a122be3afc7a78ab710d641f4763939117aa31f4b384d3d8776026c7db80d503c6438c944957d042634f2abad5751f89432e43894e927c221b2687c875081a0eec04d8fb701aa078ca648fdf0206343c83d90cb2512438c83393e7276d3a964378875061a01ec03e907b25993e0e43982971f054b7e96f887310ea10348e551f190de21cc84e91f0aabf21d41dc887310e221ac19f938b2076024caaf82511d4a541c944805926ba4352aafc875067e0ee4438886b28864d9c237866b09aa48243d68feb2abe37928f8c87507720cfc9c591f126c6094486152df90ea21dc96f8879068e21cc7db828d2d06036413092caa5bf4b7c43b8873213a537e7db94871c0621d48d69678a5bf21dc96f8ee1979a456c55791832e264a7c577963110d621a4437887120a62e345bc916522d245c47a78ab714ea3b844358f8510d13b86531914d1f8a21d44398fb718fa4ebc67cccf719f246b4b3c53af979a4e445ea8b7917022e34a9596a1189e21cc9d78c5f10ea3c3c627887310e235cc6058f571f4a474a9d7cbe12d0e46947ab8fa5275d4b7e43b887310ea1034a6493a990ea026c1dd80d5067e3ee48628151275159c662f88751e1e313c4398f571f86474a9d7cbe923025b6c8db55cfa86221ca9decf5723a53f165618acd10da54247e28ec6ae27456cb894dc3a84a38c4a25965122aa31d47a6cf4d1cfd57be5e688731d7e57ba895c8790e5644aaa66c879107e53329b0cc5f1fea498a71dce3b26c1559670195072ac957be9198f4f28814af66318f0118ee3d32a20cbe11eae5102822c9f9208a4af4af7913ea36f317c8db5139a052318c63b51b790ea313c7879320a0632e345bc952b272247b2b16d1772c5945668ac903122ae39fa7cad3e527213bd69018ef4a3db2e04b4391a5244d3a86b2895beac5b45fc919962ca88345dca2056f597d25a54a4ad6db23024c82952d2a518ed59ae5bc8be110e24e445c0901d2b1246948bd966a9f33460493156678cd6599ab9dc7ad09aa4b9a7aed1891eb941ceaa28c75205245e4a07917f18a6512c63190729c37196c70d556187c607dcab0564baba2465a70fc7db1c3d39062558e40a2eb45d43674dcfa062373a68ccc71189a4a929e4cc4d2791373e6e78d18a2e71ec4274846b22e54076829916a9d6b414c6a754d59e1e313277ad1951cd5384e62f8c7518ee31b463792ab18c60e6c7095441a2fe5102a18cf572a4345e4b4a966ba30259aa931d18524c5428e8aa90a2a3a745e4b4a92269b734aa46dc4d199a3239fa89fd2a91cf156fe8c495bea30f45548c3542fa2fe5a84b16d18524ea4554a1295452c594f269e49028a88349d4b3553c998ea314c9e44ebf971a21c48299170acd74614a129263a2aa4deeaa290a39e02591e63a8f4cabdf57bc4f551e3a2ee571693a9227a2fe5094990d1852a8a56fe8aa962d98ea461e73f8f4da052455a8a7d14f18023d32735cbff1cd546768ce8c72a897512c8c35703a896319a9e4d3c918cd458e5f78c04a2f72fb48bd4e819d02458a8b2ce8122c945566539154a2b3329c8ac5157994e455a6e7cca922b134666549156a11f38dc84755ab88be56aa7bfc31f1efd4dce9b988689b3336644354dd78a6214cc6eb852f0a5a37f468c530fa61e21d295dc6492575589e67c9626a59f4b3c437534f99ee4d3a81ac41d206943e687c886ea7d34fa44374e959d2a21c2820d04110e55be606596f89adb35b443b5679acf221daad3d5a710e5443e8878dcea98b1994a6252939afe4a4a8e4c29323914b16962886aa233097488c56d9adb221ba84ec14b21394cde99b8876aa9f39f4aa74e23877e388ab95c3452e5535ee6bd97029cfb4e1c73e510b8cc2134c8854e799cf258b292fd24d25f54e465bc9390ad675a645ea50f990a6199c87c4f1990e21ec476d548b9e3a5d72766c7931bbd5bf643c85db2dfd442e232852f22155bbe4368ac320c65bba81ec86926764dfc97b572f90ee5cbc81e96fd10da0d4c1aa96aaadfb40f443b96fd2e5e198443484d3067e21d42ad864906a221e42ed88292976514c3f792350d1a1a1c4398ecd25165184144887123e6) (ReplayFast.packedGroup 6 0x298caa795512d4249d4a129615281e2fa45ea93912cae2a246838e732c423864a0b919d2a7144765778f852c624f3453196a1272249d45ea942517d238c4a078d312336465490191431a0e4704b108ebd036e016c031911d294a449aa0ac86d158a51547bd8acd2d4249d4a128e3113f24d2474193172cf64e445ea8be9281e34c4a0a8c0b27c231f462f94d4a82b466c5779414a6a331349135317ac124c5c8a454a59e6e4e3a8ced1ad01de4cda94aca7513d227e443493491d064314435865f09a621c423792f110e63d5c8588be1179a456c55791832e264a7c8b28b7922d22e3482991711e9e45dc63e8c0b156e2b3494a8aaf13d25c4c55b8acd14ea27e443493491d064314435865f09a621c423792f110e63d5c8588be1179a456c8c1929f22ca2de48b48b8d20a645c47a7917725be31f41448c0b233a0354435865f09a621c423792f118fa2f84605907d0af64d54b048853109e317ca7c95532d4249d49138c4d07760cfcb8c913129494676531914929f25a8493a94251c6255949c88bd517d2503c7a68c4d25d633e49448d42a52b2bbc7c296312aea298cb509391229249d45ea942517d238c4a078d312e43466c8ca8fb3a40634deb1b8d371a9155965578a7510d659ec69b96569f6b2abc6e9933b2c12435e7ec8d489a633154b81960aa16321cc1448f571816431496f8bcd171a21c455789e92e262adc8ad9183253e459453a886b10d242c4126831f1d1a134c4fc969b062e34c4b99846f269219947c2886d158a51541698aef1d06298c7bd93e1159a459c75f90d7201255d47ef8f4f042a35249198c7d2322313479c917922fe3ed2858c87310e221ac43490b127c25a6c43650b190d221ac43892df218a21cc5e689e922b62abc8c19713253e45945bc9169171a414c8b88f4f18fa3d5c6058ab714ea42c457796312d4245e4ab2886910d65a6c438556590da2b147bd8acd2a124e445ea9695284a38c44fc846f2692134c7c287b114c6317c8c391990cca3f7a7dacbd52d2a465ca1293e7a81e384a7efd2491b5e14d4b3e9620a30f503c8c350b190e252348d38efd2e665224b4d886d028e372c721846f0f624e3c77c87610ebe12cc3ab8f19216246a43f994f52149461e7099651189a3c3cadf4e1398a65c0cb138e13230d350e06a81e3081a0eec6a18fdea47f2f549de50c5a18a21cc437887902aa48fab29c86f028e5074b2950c590de5cdc86254d5a84a38c46e194d51e993f7e06a81e301363f7c9f38fb4a7934f248ab5705a35247e2b0acc7d1e9a21da865c0e726c6507484e549bae06428ea2590a2aca75bb4b2954eda336582a9e6cfc52aea4f3498b954ea3232e348c88870aadb21acab68870a18b431443b562798be4622862d0c5189a27a48ad8aaf23065c4c94f8af12c622f34b50915f1d7e3d3c43792df10e621c455b8a7510d621a4b1387930d725c8ca768f7b028e27e4237934909aa1eb474180d51c7a399c7308e4303e6558c6d78531267631f4a4d846f2d363532a4dcac5159a54249c88bd51a9a21c43d684d508de1ae45e68873155e526c8658ecb250e2134428928518be5854b2791792d2a480c8c091972db64c827a6cc532e063d329e9d3d32e0953b643896270d724b7c43487932e4643146268bcd22b62abc8c19713253e2bc4b1896a122be3afc7a7886f10e621ac43693f52d3648247198be1267641ac7ab917b24ea4604a76939117aa2fa4b6d8c7d2aca01f462f932102aa3ecc9ef5565aa26317c99054ed955e5c4c55b8ac3159a21b453a886b10d23f14a84914d2bba1fbc5314ff598be3fd49905627a18a31344f4915b155e460cb89929f15e258c45c68b792a562f34b50915f1d7e3d3c43792df10e621c455b8a7510d621a460596271ef6051c4fc846f26923a0c06a94fd1cce390ca76886910de589c0a38e6701aa53f40f98e6110e6388c0f1886b10e25a6c0c881a503460684a2e808f283a01f403d94612aca5c8494a54ed958a2b34a84939117022f548ac8be12d0e46947ab8be922fe5094a078c532e0621cc1448f5717c221bc0a38e6709ae0354a7e81f31c86388c5788bcd155e317ca439461083e318c9f1941d29da4674115919b1bba46549a891369a9b0a2426b8e2301aa521ca30841f27c650741158ddd05ce0b8c7d8916f076544deb279202a2b3135c43588710f62432c88f8c5f24824cec63e93bca33b31dc62f93e1231246748ac562790de302c8628c4d179a27a48ad8aaf23065c4c94f8af12c625a848af8ebf1e9e21cc4388ab714ea21ac434886d13f25a6c9a48be11d063d5c8bd8fc524ea45fc9c8942517aa2fa4a078c532e0631f47a6cc5f1f864624631915518ee3d32b05cc5f1eb943168628876aa5b1f1ca9650c590de03541dd8873081a53240f1887110d258ccadb90c5028e582c7ad818b00fa55f2862c86f03c603541dd886b2c6656dc711840d299221b419f93371f72431413081512c4e0f241e79475226e0dec1be969b06023534b1e4fe98a5a3a9aa52d4a508be1fbc4358fe908de19ac96492689fd3362c435846f293a19ac7f4959f1e6e0a2426b8ff924720c5296fc87710e621d496f954d2a9634f44398875081a472a69ed2df1a7a17b4438886b10d25234b2f886925be34f42f788710bda21acb928877179a2abcb898ab722b6460c94f85e528aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x68cad4971d1c9a4f54b318f2322b24ee42fe85f52b823f8285ad46103923c2a7f0d1a91fc14d9e0738d5aa62f21dc437886d028e4314b2988271f8621c44358869290e03547338e3d27c6135ca308e4308de3c2c98b871328d21ec4acc8ef91b8a371c25993672e6e4ee46ea90b523514c5e43890c510de21b40a38e67290e4f8c6a58c4d1f862f2c4358aaf14ea27a44fc886926923a0c5788f7b158a5c4c55b8acd2a124c5c6a48b832c922f5471e81f309ae0354730915b23064a7cb189233171a5b3c8af8ebf1e9e2f848d2917b17d2460462f8c7d2e6e4cdc90183b5077e4054b6b91952c82302caa2910529d9352e43794612599594eb298876a9372f84b43919522fe4414629949aaca7594c43a886f067e0354966826104be0c34a3a56539f862f2c4378c7d13d2456c55791832e262bc48af929f2c623afc7a790c5156e29d443588692e6e27e49a48e83279a317c9198b8d2d9e302c6278b792722594c5ea905f22f25a548bf942510ea53048db538d9d524e327e1cfc310ed3ece626933d98a65c0cb1391551cfe4cf48ab56479cfe5c0cb234f99a34a5b5c7cc5653981621d47878c4f298247b2a8bc5fd1d713f0e7e1886f22b3093499c53a998be489a7e1c86f1f863d5c4f4915b155e460cb898af122be4a7cb188ebf218a2e344388ab714ea21ac4348b7920a654ac6a793a922b24f0c53180d503c645344fc846f26921eb426a93cd0512432c9c88c4d203a45e4a8b841f290e3d6ca7e96cb2ca60c14721822b27aa47ec15d82e0aa2f2de44f4886b155e5c4c55b89f914ea21a443890c52786298c8a68af126924f345c0939118fa1e5c35c972322b6460c94f9631171a54ac4368ac32d3648248048be1234a4cec8c08d3724065b5c62f93209a6f29d469b886aa2b3532443753a990de21c44358869275203540f1846f22b2051ca7e8e611eb6390c0f98d4ca2b321a443890c510de45648658c4d13d2456c55791832e264a7c5789631171a2de4a9593a910d62adc9e189f914ea298c8a69349279a2e049c891a522be3afc8298d4f1eae2f848bb8c0b284a38c44368ac30cd64c5ca8b84d72b3e31f47a6940f17d23ecc5eb5517a78621b4ad4886f2196313471180d50d22209c1448fc31e5e399c0a98151235a3bbc7a882c305820afc18d832f27aa4a44a3a95351c1646a4a8b8d4b18fa3fd26fbd2ab26763adcb91845d1bee1b2a865d3c320754566437887525d64564865972b2ca5456653a89e913f221a49a48e8322b62abc8c19713253e2bc4b188b8d16f254ac8af8ebf10e2414c6a78f5727522f848bb8c0b189e45fc4378fc3156e21ac5618acd262e57949c88b81234a509463e91b6a75321bc60589e922b62abc8c19713253e2bc4b188b8d16f254ac8af8ebf10e2414c6a790c5156e29d4435886927524f0c53180d503c645344fc969b269221b469593cd028e53f47ad8b8324064e446a18e43205a2f5c6269158a75321bc60589e922b62abc8c19713253e2bc4b188b8d16f254ac8af8ebf10e2414c6a78fc31eae2adc53a886b10d221d46278f0f13f25a6c9a4886d158a3a0c98b8c5f1ef62b34b3d8d492722480c80e8bd718fa474aa64c875081a53229e1c6910fde4f0aa64d4c92751431643b8fbd218a21da6ecc4d30cca3762804c9e920115bae3d686b92dd5431686290b110d221c443594e12e6e4b7ab90d55126a65c8296fd0c5216221a4438886b25be5386a4688552cbe17b4a7052df90d621c496f90c510d242c43c986b901aa5c8ca46971b10d242c443890c510d6506496f571b90da5b2c99b8f9f08de1994b2f971b24f24b0ab0acf9f266d50662f2865f0d721e4ca46885509c2558cacf94192cbe360488ed2792aaa140cb7d5721aaa253e494c96212c1140ee19f8d4302a240ea80fc289203d3dce93a94251c6246548cd8be9281e396a6ecc4ad0a5a376294ad34920415d1e2f294350e4a5d1a72dcc552e06317cb138e5aae8f5d1cb364d2b90da3dec5628aaf13d240246a45415907a3892858cc0b218a4b7c5e6887310e22abc4f49713156e456c8c1929f14ea21ac4348f57051242c45f09415049a0c7c26989f9062e11bc9a48665203e3cdc7418aef26be36bc8af963126763afc9e68f4f246645dc93a83c110e64e2c63e933701b247f47d2805918be34ac9a85415a1622f844398f5718162f345c68871155e27a4b898ab722b6460c94f916514ea21ac4348b7920a645a48b88c7d1e9e45dca0a88731eae42c45f08bcd13d2456c55791832e264a7c8b28b7922d22e34438905322e23d3c8bb886b218a31f46058a7510d2197c2f2929527c23f0c1a88ac315de4f7cb1896a1291249d47b9942514c657a4718939117aa2fa4a0789f92b3e4d248a48c5f2ca25c847ae5295a18a21ac32f88731eae42c45f08bcd13d2456c55791832e264a7c8b28b7922d22e34438905322e23d3c8bb8c7d0512302c55b8a7510d227e4237934909a64bc474192951586447494a8ac3290e3dec53a89e913f221a49a48e83218a21ac32f84d310e211bc97888731eae42c45f08bcd22b62abc8c19713253e45945bc9169171a414c8b88f4f22ee4b7c1448c0b156e078c06a814729b2585420692eb299233e49f65615989a45fcb0a84d310d6197c4388c7d17c2302c83e857b26aa59d4429884f18be5544aa9942eac2b) (ReplayFast.packedGroup 6 0x503a7e1c86910e2594c4358fc30f623bfc269866508de4924862871310ee0934b9b83c12a42209c99b90cd1df6141427f87b110d619943b087531ea61d24a5d868f279e3662a90cb8d155e27a4b898ab722b6460c94f945510da3dec5628acd10d24d244fc95af2cf65b3c8b291671d7e21c475a90c51f86417cb29973715de352479c901d22f221dc63e8875189e0cfc78796e717962f54b4a952110aa302c62f9226aa4321ac43488710f623bfc259871320be2e344f49713156e2b349a489f92b5e59ecb67915b23064a7c8b291671d7e3ad42698c5f2a42302c3c893352a8636048244fc397c221dc43488712ca609345c68aaf13d25c4c55b915b23064a7ca2a886d1ef62b14566934913f256bcb3d96cf22ca459c75f8eb510d619942698a752e6e0f045778f851a92298c5c18f39203a46948bd8fc318be55dc7fb885510a6213c48a8c0b266e433477d95bd0c8e5404718973715de21dc1268f7b18fa2abc4f492272b7e3134b28833f2006026c88296b71796103485b4ff7971a2abc4f49713156e456c8c1929f28aa21b47bd8ac5159a21a49a489f92b5e59ecb678871218a594cb9b8aef1a922e0c79c91a517c245948b38ebf1d6a40748bd95771c62317c7e1886b1f0a298c43b948718fa29d47fb85ef0bda3a2460595e710d221c4862965310d621dc63e973710da521c7e18c5f155e2b147bd89f9171a27a4b898ab7159a4d24ad7967b15de352479c915b23064a7ca2a96cf17064694abb8be122ca459c75f8eb5203a45ec7188ff70bda17bc7448c0b1f0a298c1e08a751e1e0cfc04d918522aa3c048ab902918ea59448828bcb1eae0854206940f06de2fa41c68bd723225234b928fa12be24d64b8255e7989a55148c491551e02455c8148c7518ee31b463792ab1ba6318c1cd919118a64eacaf355019b224c7c3d2921aa20b2f845ea8be9281e441495395b3232a4e548c84ff7904e199426993192e86421c7868d7b0c8e193c9ac8e05213238347fb95011c023134931557790d621a4438942529c2302a700cc6f28164cec70095acaa03400ca8095769f872e3455789e92e262adc8ad9183253e51544368f7b158a2b34434934913f256bcb3d96cf22ca459c75f88711d6a594cb9b8aef1a923ce480e8b8310d631f443a8c4f1e1e317ca0d94e1181538f62f685ef2a2b469cb92554389c21e44aa15385a70a0aa443b9487077654548d69336a26f2abca07910517ea2fdc95391950f02588489b541b97c246948bd9226aca7594c43b50f19c1243c425684d728363be2a9dd42517c254ec71e5653a18a594c437887110d23f0c9eac0d52e6e1e5c22e97231e964fac99b4fc390de03540f196531f864314438886b10d24f546dd93172d3656a4b9b8dc1266e098412f9475251251849f18301060e41d4a4393a3011e5b14948837b06fa4dac6ab94faa62f36ec8628fc32ca64c5c9ea8a6310de03540f18827179621c443588690cd656a4b9b87970d22504c8d496db27d6098412f9475251251849f18e0f011e5b14702935924f638e488386d928455b6e435886910e25a6c5f089e9155e5c4c55b8a75229a4d2457889f9279a21bcb9b939117aa2fa45c6915b23064a7cb1896cf16f22e048d290c50d2248cc8af8ebf1e9e45ec62f8c7d01aa4cdc7cf83bb189a49348c08fa32db655147ae886b0cd621bc06a81e31eb653f49b690b528453d76561900921ae480c8ca8e6b1eba466c60587891a6d37063488797104e3e7c1dd95c1235237546e08fa126b24e6a69bd2091d99435e86b8d36a6db5a6c43780d503c63d6ca7e94870bf6107c03d807d0346598c9b64dbba18a3f0cb29886f01aa078c413887110d221b47ad807b1b763f143cb86912d52521ca3093e3283a3ee49dc8e112b8246a47028dc11f4d3f16b9b886e9b773f0c43590c52ca621b443780d510e253f472181e31eb601ec41388690f2e1a44a0996a92352521ca3093e3283a3ee478593b91c223b646dd9422a92b2fa4a4a53d590de21c44349737278538f662a97032d0e38c4b05531790ee4c5c438886b10d25a6c98b965313d2456c55791832e262bc48af929f2c623afc7e18bcb1e9e21bc8628b8d10e22adc53a886b10d22f8471e8ac327aa298c8a68fc52d9e48cc8bd846f269219acad4941513f245645bc939120a61e5c3488b8117aa46945f4944f0f861f048d48c7d18be3a247d08ff92b82546422b8c0b2a5a4bc43f687eb0dea1bdca128c4d20ba39cc7189545229e3f82a27cbe11f862f2c4358aaf13d25c4c55b8e3d15e229d44348871218a21bcb29931727aa298c8a68fc522b24e445ea8be9171a456c8c1929f2c625b3c5bc8b81234a1a443cb9053158627e4804866b269211bc8af8ebf1e9e48cc8bd80d503c6209ca27951309ae518497890151bee34dc6059203284a465471891051a964fac9f19723011e49ec37a93d11ce6457462a970318fa582a6a5c86f28c221a43cb8b7901aa2f2c6a58c4d18fa4cdc9dc949b1e9642b492696b908ba572c70455138d2221a43cb886f01aa209c5e58af110e2399ca89815302a2515c8d68c0b061e3cdc7f78c7d266e34dc7cf83bb1e96480c926845d1f463dca7f0d15d2c154566b9b886ea7ab5cdc9e14e898e2e3a2271ed317218a594c413886f10e221ac4348147290e03547338e3d00f601f4a30941d27c6)) (q (ReplayFast.packedGroup 6 0x509471891851f4a105c14d90032d853e96626954518ea4a8c6388c6318a6503c5f48bd51f4a2f2a67dc877049a21d467d83ff068e5adc0ad97569f4b4e2c7d2557b8bca21dcabd9336adcf21a4b2984d3269221ac438846f2dce317c5f08877218a0934a9085e50cbe31f45c68aaf13d25c4c55b915b23064a7c53a83c126724cdc5778f85219a5d0c06c80d120e2457cb188a631f764a04ade8853109e3afc8a68c0b0c8e27e497893cd2d9e3ad4a348b8d13d2456c55791832e264a7c43b886910e24314b29824d26722bbcb18886b156e29d47c28a63229a4d24a90865f18be17941e093372e8643347dd8853109e457c75f89f9279a5b3c75a846f09a64bc460595bd2b522f8463e8f0f20060cfca21809b2d6e42cc7f5911b288e45dcb16901d24ea509471895bf2ca2503c5f48bd51796085420690b7252151a662695011f8645dc9139275246640745e58f39063e3a44711938b22860c5c8fe8a8915165a4cb10832f06520154691814501d6220c2038180a70b35ec9674fc390d64144a2387f3223558b65c6887114ea21ac4f488691e72450c7398fa11d2a5c92b73c87710ea0cfc12692cd2ca621a4a9085e510ee21d41dc8871218a093499b974310aa302c4358853109e510c32f846f067e52a488d944726923c3c6278c5f17c231f455789e92e262adc8ad9183253e29d45778f8522be58c45318ebf2dce45345e589f9279a3d3cb16552190ee21a443890c52ca621ac43684d30cca5484b5c948d0f2e3f0c88f87b11dfe12cc9f09385104e469ca3495a4a70b4e1443a4fc3a18a594c4388fc32eb2302c4368f7b155e27a4b898ab7158a2b34434934913f256bcb3d8b7917021e5c435948d272221dca90814d2d722e348ad9183253e5154b67866508de31f48d295470536106ca128875189a3c5c9e1869114c6317c1a893e1290e55145e595db2b4e499cb548e37235244dc57780d51be246b478593371b823754b5f96451f3944de5f0886d1ef62abcb898ab7158a2b34ad7967b27222f545f48b8d22b6460c94f94552d9e2de45c091a522ca459c75f88711d6a5a1ca128e3120a629d4741886b1a9244dc901960b232a52ac6b8919aa8d349e47024d71a54e58827e1c8772a424314b5c886b2ca6199443484d310da21c41268fc310ea209c6b887b106a24f84a5494691b324c8cb724d71ae6e594c6b888551816213c429886d2a42106c4348871218a0a6c5f08fc3189a21dc126814d171a2abc4f49713156e456c8c1929f28aa3dec5628acd269227e4ad7967b2d9e45948b38ebf1d6a21ac332846f18fa29d45778f851a92298c5c18f390782529c80e91a522f655dc8c08c5f06a24f84ba6954529525b949e78bcb07f2446c1e483cf220a511ca33960b2d26466c8c891949ae35cdc4369521083621a443890c52ca60a6c5f08fc3189a21d443b824d029a2e3455789e92e262adc8ad9183253e51547bd8ac5159a4d244fc95af2cf65b3c8b291671d7e3ad4435866509a611bc63e8aef1a922e0c79c83c1294e40748d2957718be0d449f0974d266e52a4b728bcb07f25d0c77d932307920f3c6b88bd50bde17b4403864f223638e45f48e891c4a511c605946720e606cc81b8d9119fe42ea7e1d54710ed548643596530cca21a4269887108de4314a4695210e2649243d885310a663bfc2598fc3104e38f484a91a9109e429476f875b0fe63c627e1cfc32a42317c43488712ca6431482f975918162e3455789e92e262adc8ad9183253e51544368f7b158a2b349a489f92b5e59ecb679391203a45948b38ebf1d6a31f443b8875189e3c3c8e98bd517ae2f2c9018d4929922bbaa90d0c52ca621c47e1975918162e3455789e92e262adc8ad9183253e51544368f7b158a2b34434934913f256bcb3d96cf272240745bc8b810f2e45948b38ebf1d6a21ac33284d308de31f443b952125064f0c9b58aef0c6e18b40f180d52b86477c99d8c5f283631341dd809b2e320cfcb8a81031b8e432a9b5c86910e243147e192832786298cb298b8d155e27a4b898ab722b6460c94f945510da3dec5628acd269227e4ad7967b2d9e4e445bc8b81234a45948b38ebf1d6a5a1cbac8c0b284a38c45f0886b20a629d47418c7d1a92480c5eb8be9226e34c4a558dd32896455473f9157205231d462f9650a1971184b7d5283aca62e3455789e92e262adc8ad9183253e51544368f7b158a2b34434934913f256bcb3d96cf1f864e445bc8b81234a45948b38ebf10e23ad4b4390c52eb2302ca128e3118fa46daa90d0c52ca631f44f4915b155e460cb89929f22ca2adca2a91671d7e21b47bd8ac5159a21a49a489f92b5e59ec5c696cf1f864e445bc8b81234a21c475a96872eb2302ca128e310f2e21ac33284d308de21dca90928321564f5462f90cb267612746d796d10f6a1e9498f50cb90e24f0c06a81e327222de45c091a517c259ac6e18c4d01360eec865936b256554865c68aaf13d25c4c55b915b23064a7ca2a886d1ef62b145668869269227e4ad7967b2d9e3f0c9c88b79170246948b291671d7e21c475a9687218a594cbac8c0b284a38c45f0905314ea3a0c4358c7d15de3e146a48a6324062f5c5f4952118be44dc72d96512956374c851552190e25d646058b8d2d9e21d46278f0f18be59aa959cbcb2c064aca941cc7d236d44de5f091372506) (q (ReplayFast.packedGroup 6 0x542481853938a5e4e4a7e1c6612b3d56de43780e103c656dc1dd8e6700fa41ecabe811320e95c36396970c9a4f11946935431979a2f5443c943123a6215460554b1a7d61ae4187565fa3e62154b2f8d7d255950c65e68bd522f221cca4a8d73181650c278bd2d517ad4fc6436841f23cd594eb29961f10e9350612b8f509c9321c41ee803904b239228e6c86d03ce05b48e68d40a68721bc9a191b30bca19848dc93f0a24b456c43493871b724494531571790ee532cb8b90cd10de484e3309306a25b1c9c8964f4190e60a242068f412426381aa60caaf1d8e4abc5c09494a3471ea43908fe2aad32abcb0e92431a1a4e54b274d3393f22e3cb1b959ca55f2e3caf292af2a153a0e43b83db01c23a0a86ec873081a016c174828921b950b6557942c9cdf2abc7378ab71ce2553c76395091a6655a2a16d67529ed47e68c191649f070c7c7c152cba6c63a0e8428f60a9533c8c71b873b21b948fe5e6923eab3b27a4ace540597022e3c5cb9404a92b2f845ea91a52929594e43b88752a420cfc1e882572dc9408619f83d104ae5b9294ccaaf2d3258746868d8d25315d262f49748ab3b2abcae88d0d275a567481050c593d24314434529593d221a44fc9294a80b2abc4f4950b280a56ba810d40520414a66af8964ea17327a485c8868ae7f13843d7973f1d8143667ab90d910e54eaeb0095c4a64f298c56190d710d941966a7958920ca4c9a86cd62b21b24eaab04caaf1ba65824b3d929926a64ec2b26cd0d1b1a5932b73cf7b155e59ec4fc9008a18b27e49a495aeaa4354847de8876aa4321c443588692a425a6c86254f7aaa253dca7c50cf857e433a862c869218a5b9c3cb886b2ca621c4a4695210cbe21dca5496b908de134cad492f106a23a0c2c48585259648047d088270d2246a4b0c91f9285a3684704970923453a0ea5488712ca6548443588692dce523486295a9082e21dc1a8865f09a611bc978829b0f2e3a0c0aa94c11e2e21d434891a901aa4f54a5897091e164fac6d04e83adce4314b2988712eb2302c43b9521295221a4ad48c5f14ea27a44fc93491d0621ac269846f17c2414c5c6915b155e460cb89929f22ca2de48b491710bca197c63e8ab715de3e14940909f2c62298c323864f10a654ac9e68fc31a9e4e445c09687234a509471892a310e221ac20b846f2c3254941dd97252416510a951c875189a5404aa2918518ea4a8c6388c6318a6503c5f48bd517ae2f2c90193e11586402486b52cb90d6162443b887507fe4b2c9059756a887510c7f554a9aca654842f290c510d621a4a548eb32b5236a44348871218a21dca5496531d66548443596e727aa5d6460584d3269211bc53a89e92786298c8a690ab20a62e348ad8aaf23065c4c94f916516f245a48b8865f18fa40ec62f8c4d13f24bc4aa7933b29621fd48ed8aaf2a9e078c43b80d517c221c48298b8d22b6460cb89929f22ca2de48b4917118fa29d44358f7b028e521caa8952b1a9e40c4b2b8a891516341c7399621288e38640319177244e49d4b508bcb20d64674aa051db95865c84804952b2aca476a6d4c6371af648028edcd4f206152c6435948d2b5246a423794b11fd638249ac91db2e4940ee34893c3104e078c43b80d50f2e21aca46865f01365c641dd833f207636a408191312d5211848d496a32df642f49ac95da9d6752a40f1887701aa21a486296e70f2e21acb2988712a42197c43a809b2e320eec23784d32b520cfc8988eb30af618ac90096892b86477c74a95a32c7e3822759c86909a621ac438846f0f2e197c6d48feb2e4a1a1474a927b1f96516424e8eb2a95321c4b739053171a456c55791832e264a7c8b28b7922d245c443490c50f2e21acb29948d2a42179432f8c7d156e29d457796312a56353ca5488272786298c8a690ab08de134cad497592352302c75085890b0a48049ac8fa11af6530c7a9972323f2317c314883923be4cec7048e730ac23b1c8188c4d20c241b478a87a50dee4fea750c8712ca6548443588692dce4314bac8c0b09a64d24a5490ab14ea27a49e18a63229a414c5c6915b155e460cb89929f22ca2de48b4917115de58c4a958d4f0bca197c63e8ab72502427c62f864710a63a84438886b10d25b9c862934914ea27a4a5493c314c645345778aaf2e262adcade89f9279956f643490c52ca6026c43896e720a62e344f4915b155e460cb89929f22ca2de48b4917115de58c4a958d4f17c221aca90865f08de179484f8853295242ac94086471f8645dc26995bd2eb2302c9a48a752786298c63e939117024694a128e311f66503c5f48bd517ae2f2c901840d13f24bc48a18d0725425884afa96df1a922b0c8044ea1989a27e4a8093cd206142ae42790aa9f673ecc7878c5f1d4152a653a89e910d621a47c28a63229a5b9c862965310e25d646059349189e21d48298b8d22b62abc8c19713253e45945bc916922e22bbcb18952b1a9e31f455b8c5f1e1e40c44fc93ccadcf5484435886910e25a6cb735493904e524ab73d73710d621dc4348871218a594cb7395212b520d44a548c5f269211bc2698be1049a179432f8c7d171a2abc4f49713156e456c8c1929f14ea2bbc7c2915f2c62298c75f83c1229a33ecabd885510a6213c60589f925e24f34b678eb5266e4f3c06c92811fd6446c323962d288e540480e917724ea) (ReplayFast.packedGroup 6 0x40746c592ab250a4ef45ea8bd7179a480c87e8f449b1731f443c887510d221dc23787b1181621bc6c58ea7179a1c4c9ea9676a3ab43c49de55bba8be21bc43b80d523693a9e43a88691d9e3134a4b961d17aa4ef499d911f25ee19bc32e937eaeaf38aca2f886f10d607c406394eb2eae42426fbcdf710ee21bc43488751d4e0354a2f91b510e2414c5c68e2b1cc231f49a489f918163134578929b16f227a48ad92ab250a317c73c95bb242a4d048b28a75232639dc85c955722e258c4a958d4f206247546a98f93212219ac53181f31a9a3f926fbcc5f10d221d47158ea710ee21bc06a945f236a21c42379053171a31f46058c4d15e24a6c5bc915b2b76135c9a0971323264854aab916522d258c48b8952b1a9e37dc7f481e90ca219548488e431b5e4bc43da87a527be4c7a6fbc87710de21a443a8ea701aa517c8da887120a62e345bc915b1c5656ec9a09713242a45948c9955722d245c457896312a56353c7308c7d17c2302c626929b23aa424472181f31a9a21cc5e587970d224f547d196a11bee478a98fd31f20613536434887108de353443751d583c621ba9a0c87710de03549a0925907a64f8c83a80f723a956ee73388769d4f21dc715945f10de21ac06394eb26825d5e43581f110ee4cac897c3d301e203b41d9912f27c541167a78ead2b8938ae4368e2b208a517c437887701aa46d443894e91ccd4116578886f10ee0354a2f929b236a317c63e8c0b21d63da4733965d9ace4f8a875c9f922b629d4b899193242a555cb7793e521d538ae5788b7910da418c4f4915b15863a0473b929b10f21754a2f8c0b189a21d4437886910d629dc6dc92151e8e58c49bb80c71c5621c45c690532a56353cb2e8ecf107e469c82287c310ee31f462f975707a627e485c907726923c743d88ff927fe46a4753939327ca115c99d93912b7645ac91f5045a53621e4436965d107e21d44348ecf1c5621c48298af116f2418c4f4915b15863a0473b886b14ee36e490a8f472c624ddc5c6952b1a9e21bc06385d518163134a668bcd18fa5a844fc90b926921ec49ff93e527222f5482284d71d4e4e4c99d8c5f277959767158af113d2456c4358a771b7248547a3963110d24a6c6058c7d13f242e49a493ff27ca317c875cb7917022e34a959391234a5094626887120a621b483189e922b62b0c7408e7726ee353cb43917f10d24d245f08875206255146e9962722aa39fc8ab902918ee318c62994ff2802409e87e90269c5721bc435945f24dd448e437946124d9494e11683dd07014066437887728c2399aa2fc87710de517c03e807b2865517e7338876a08b21a49a48af116f22b0c4f4915b10da418c7408e7710e2414c5c691711e9e4a6c43c883f10ea3b3c2ea8c7d10ee302c626886f10d629dc0709045217227e4a2f9019242a4ffc23292531e8e5bbc9f2933b2d424e44b39cead17aa317cb5892269e7721dc12b886d1e763cdcb39886d0baa21dc43780e107b6448c80c90bf1d8a4b4c0788e2aace721acba4866b2ce63baa87ac30f1ea243d26ffc32d04ae581418790f5853e48ea7f4cfe910d13a9e434849b0a5a494ca4f8ea6a4af21b42ea849b0a5a12ac307925721ea0bac97c4d6998da31bc1b8839b1ad148d6434864b246a37aaacdc8691b121994acd56e39b125b8aba7c3db1e4d5c26b97886b10da539443885d110d24d1cbae8fa12e113d165318f549fd3126c7f452b58642079495a5207a3ea481c702541f8bb6192c2698f1d2aa94a6e14d841710ee0d4494d8869283e3d1420b887705365d3c7f5529ba53621d2b84c87108de134c34394b52e1237fc8758e952cba38ccac1535790d2192cb4084d327b24d5a878c87113d221a45ea8bd7179a480c9e18d4914c645226c5cd831b1643c27d4c86f2eaa3ea49668119022a0984849807b2af94f6643486f51d6e3f2c9ec4fe5a1fa21ca7f5c87309423faa7ffc0d51ffd596643484d32cb13d1614d8f4510ed4ac65f08f5725613ffe866909eabe3507480c90f2a64b58746c689e9264a587468695f0a7bf5c4c5628af1232649de56694ac9ddb21a424a8eeca8e312dc72194712ae249daa03c86f280e4b3a7d6cfad26ae36f2b58cf572d293ab67ab9178a1930254864541f90ee4df4a9080cb283e485c70683511ed20984756965307a641dcb0f93eb10e221a4b58887706a24f7ab58c8730d221e5cae096b11ffe368a7f6c8730ed63fb27ffc8730d225ae47ff556595de45f48fb4fd9acf63f64ab256cd90d21e5c26996cd1fca4144a238ec125e6386cae18f8f1f455676ace95d115de536495f4d9b9b3621aa759d70925853fae43996b92b4d47369e18a62a38b03e486950438b76155c2bd8da49b3704ac01b90d09b0f361c6cd9598a6d321a49a489f913d22adc89f94b69a7f298c73e8aaf279a3df28f3c7a9248156de43b8fa92b6d3fb624e8fec9a17340c4368d0b23ce229469f5569a17238fab4fc86d1ef62b145578e7122925a7cab4503587b240d29d5cfa322ee313c43a8f0f292e4eaa8d8c3c5013646c44398215081a41049b4904323760b8c17391c51a120e749a191cc9f0721cc10a8f82a7c32abc4368ac51ef64f82a3ac191032e5172a26c86f018e5134817825f28e95d5e9f59258a7c338fc6a44fc389a63f0aa21d691292954962978d26a8eb09849f19474a547)))) (q (q (ReplayFast.packedGroup 6 0x5c7a93bcac513d227e473e9276a64b2e5c9924ed393d221a4b4d952f1aa543f65f08c4f21fa21cc5e68f572d4245e493a917f284a46da67ec87719fa21c4769912310de21a4b8c80d507765134a74846f0f623c64b14933727c644443af8ef8a9d3513443b8cfd10e23b4c43694e91ccd5136891944d2a213d1e43b886f01aa0eecb14933727c6399aa26c877077621bc06a9629266e4f8c733551199fa21c48298b8d15e22de4561915b10da418c7408e7722e221dc8918c7d2a22313c605929b18be51347879713242a3d1cb18952b1a9e40c48c993e4a89b51348914f3b9a0e47047bc4cfda246408443b54eb97aa3e4c9c84ed3a246587c435566b98be3c3cb35544198be3c3ca20524790d221cc5e584a10f2e491c9d55511a24621bc94d88692a223b4c43b80d5077658cca758e87283a399aa75c879105221b42ea883f214a53ac437887701aa0eecb198cfd283a3ceaa75d69b10e13b4e891886f10d6031c769887729d601f403d907b10ee5c7c92c836523d53b4ea88886d10d621a443780c7253621e42ea84b7107e3b3c89188772e3e4bac19f83d306c23b4caf893beaa23448c43788692a22414c7b387970f3a21dc784906d2e3211bc1dd80d52c6649b48c78e6700fa01eca0e907b2afa0244abc8e3929fa078c7a08e431dca48f2936d123171a31f44fc88731eae2f345f08f0f18162bc494d8b7922b621b456190631d0239dc8b88f4f22ee49b4b0f9122a4db5c4ca5b92152aae4f94b189233272249d4a7f8c5f1b85463e43b886f01aa0eecb198fa9231e49b2836d1232c3e21aaadbd2eb27d93d9e891886f1ece21dc1dd80d52c66399c03e807b27d954f6439935924753d9e4348f672246544443b83bb10de0354b19886d0cd65c6494d887908de399c26b807d00f65074978953d2afa41ec04895b727d60c041838e3920ea41b4772837d06f60b54a6b8e3320b23b9c86581069ecf21ac437912310ee399c03d95b6aa2321c4891886f10d221dc6ff807d00f641ec922512390d221d4891886f253621e4a88887701aa52ec7b38e2b2aba1e4c26a93fd10e21ae43d393332e46213442887fd1e3a11bc8d48fe9250e115c76592f50a6614c49798dfd0c424584b65874d1e1644029fec86f10ee03548da5511a53621e4715955d10d221d48918793105221bc43b80d509aa544443b886f01aa46d4a308e66aa2321c435c87a7234e4cccb91884d10a23c742378fe9250e3b2c2ac9511215e1f8c97995630cba169477193fc9ecf4a6c43c8e2b2aba21a443a9123105221b42ea883f1d7252ec7b3969b10e13d9e437887701aa46d2aaec86910ea448c94d88791c5655744378f6710e221dc06a925720323984a8b841f297621dc35c87ad08de0a24b6596b51ebe0efc1da83cf2422391c1178ddd05be0c148885517a03221a471591231ece21c443b925710de03543d6846f2d963fa4a8b8f9f266d545e434929b10f238ac8918f6710e231f443a882910ee495c80c886f01aa545c56289f92d964d243c986b92e46414c5c6955d1eae2f846268af116f227a48ad933b1d9a497c62f962b250a1a4499b8e811cf22f3473b922322e258c47a796a122ee49d48c0932125622f549c88d531ce242e45318a7501fa4cfa7f4cfe9293e36baa8bc8790baa545cb33501990d221d4891886f253621e47158f6710ee035480c81e32122390c3e194bb10da21c43c986b92e461eb49048eb310da1754773924b09621ff44018fe29d673accb32501990d221d4891886d0cd64a6c43c8e2b1052175475c883d10723d9c438887724ae40643f687eb25e6558a80cc86d241211bc3d688750cd6557414486b91d9a40647738e331cce0c3418296e5243a484292bc4d71ccd3d9e43488751ece21bc715887701aa398494d88792aba552643b80d504ae3a7c144832d045a107c1e893372a6e37dc1df81f32a913d9e437887701aa3d9ca5d91b49ecf4a6c71591231ece388643c886d10ea20a42ea8eb9084221a4710886d0cd621dc1e8822d10ea55743c98829065a095c144903324ae54d4b538e331df23b9c3c292fa9ecf21bc43b80d510d2135c43781e31ecd448e715912310e221d4434929b1c5221bc43594990d7221e4390886f10d6031c3c9882927b6175441f8eb9213221dca5d93291b66213442883d320ee115c26f86cf0df20c34a388ed4a93321b40f1933ea66721e48d387212666137c26d94992dfd448e94d8e2b1c5221bc43a886b224621e443588290baa20fc75c94bb1ad9448e43681e3267d38a6437886b1c52031c437886b03e221dc995886f03e24244a759123225d38a6714887718fa21ac9548869253621e443a8e2b2aba3d5c5f0887120a62bc45bc89e922b629dc6dc921522ca39dc7a3963126ee2e34a958d4f22ee21b462f8ac3189a27e485c934927fe4f945c09391234a46048138c6d18de4aac3f38fdd2e75409ea4a9321179a409cb6b4e2990d64a6c43c886d0baa21a44378875018e38acaae88291c5208b443b886f236a0cb412b94bb28c2355499b8eb91daa0efc21081f72c7937de43b828925fe095c17382e31f624cda715c8771cce21a494d88751c5637dcbab95bb18fa21c4b4d8ac518be414c5c68ecf269227e4a2f8c0b189a2bc45bc89e922b6135c9a08a752e26464c71d8e57159a58c48b894ad2a562e049c88eb5172e) (ReplayFast.packedGroup 6 0x45dc55b864d08be302c94d88792172134c86486611f8631f477d92a90b1e3b1ca928f49267649d4a128e31279221e44348c7d2e2e313462f9320a7934e44a7f944b22aa587c9e48e7ea19321a453b90b9295e2f848ad886b1b7248548b28b7929662bbc73b971d2e5e2abc94f963126ee4f0c5e68f4f10e63d5c8bb8ab7181621b45628f7b159a38fca848d4917023d24b4c927529fe509471890c90512346a864d203232a466c910cc7d1a6154de11680af2a6e3de49108393219147ce8ca919b1a61346e196886b07b6095c8418dcd045a02bc20f83551d620e0407180391f02346c7bb54af93d2456c4358a771b7248548b28b7929662bbc73b87ef10d25c74326845f253621e44fc90b92692134c9ff95572c624ddca578871171a414c9e191a723e61ec4a958873179a3bf46a796011eae0a2463e8d53107e198425b910b1f8636c477d933b0afe47d478e912d1e423c0c783868d211e57ec3e3947718be31345c093912861354e434929b10f25c74a5994af10e247cc8d393c310e63d5c5e6905316f22bbc4f4915b10d629dc6dc9215269227e485c93ff2aae58c45c6952b2c02459473b93771a9e4aa46a9939117aa21b463e88791dfa134c4358c0b18be49c4057961f1c0a3bac62695df1faa474a847c8730f6221e47028eeb096648dc84790a50ec63f6c17594a921b61e747814fd5a7e24ec28c3d6b11d5a50947189186a95f21a4b8e84d3296621ac326845f253621e412b83db019652bc2f2883f0cc23bec6d98f09217e15fc2c08ef101fa03ec7758e37297e4292a57c86b10da57fca578869253621e4b8e94b309a6469c8f98efd18fa193487c886b25da2f345bc8aef13d2456c53b8db9242a4d244fc90b927fe555cb1892a91aa63d245c0886d22ca39dc9bb8f4f10e63d5c60592712d0a02bc20f8e051faa3c745ea8aaf2c9e5a42a57c86d065a0f6c12b822d015e107c72490a91ab321b41ed93151ab252ba7eac86909a6193462f8fd524a631348e98c6f25564ec43f390571b6a19649bf527190d6032c326857f0aa649c46d2812f265552ce43494b310e24f0c4398f5725fa2f845e689e922b621ac53b8db9242a42e44fc934927fe555c9968ac3159a5c74b978aaf2ad253e4b50927516f245948b48b8d20a645c47a7917718165094718929b10da31f4b7c8c4d1e9a53fc9c8960918be489a7d8cf51217e0ca47d8565da8c259746c3532d90d607c407083d3265a372ca4380f527c64b8a97ec869296621c49e1887305125c748f984d30fde117c94d88792e661ec48d38efd25fa5c7443580e12cc20f4c079932ca5fb21b4af092fd1de63f0cba0868d27b952ce435971d25da4a2c43954ef85d20a24a77500b8fde1a1c80550999256426296cc29325b1384e6268e129a1b3d24b0094771a1a3634a59506990e6209c834541d865a095c5e58bcd1ea20a24a30941d062e0afc8255175904245d2952d4251c622f8491395451ba64624b4791552d324a9473f502981c239248abc3d104ae35149b39150a80b27a48ad8aaf23065c4c94f963116f22e0488691f91cee4ddcac4968722fe317cb298869171e50148d294252a8a46248aa8e7f22ae40a463a8c7718da31bc9558c630fce0e6c1cc901718a6471c6cf95af1d514c9653189e922b62abc8c19713253e58c44fc886926922adc4358a7521724f345bc8b8f2a5647e473b937717025624b43917f2ca62b0c99290c5234a47b4993942518da31bc6e992ab276251341cd91c726a650048ae8d3099fb0cfc9224ea9aa7e50026c3d4611ed1513653a886b16f22e3ca264dbd98da31bc95587e71b793ea6a5e942529fe3ea27b6c8730f2e1c4c41386911eda49346c38ea8a8f7209c3489359092e5aa4a3d943aae3b5c7467e952110de21dc73394611ace50749f194f0a75b2de4af28b811d5a45fc9d68f872c564aac6a496b327794eb65c792af17aa5a548e994252bb23ed48c393ad2c953be66059695284a45e48bf8c5f23a6461c9d891972d0a2f2ab8ec86f10ee03547339461236958f6209963caa4f08b41969487083e549cb8e819f26254446a128fa99c625996b2895bea89b34ccb19d5d123824a148e35139a80245546298e7f2272455a952d157205253fc952512390f2209c38987511ed94546196915099fb33f4891886f2c5221dc06a83bb2c6650747334cfd99fa448c434887710da21bc06a83bb289a21c4b4d971f10d5513643b833f248933f667e944d224621bc43b96cb067e4b32baaca7510d24d244fc89e91eaa59f4b10544da89a33f4891887710de5d5494d887910d23b6e43883bb01aa21b42ea866b08de48243d697191db659941178ee7249638cc210933706120c0c16a544d90de21dca379122a4c72f548c092b124c54dee8c09391230a2f548aa92b126f55d5643b886b07a6448c19f975499fb21bc8918cfd297621dc9228871289a5c64966826101aa0eecb19886908de3ea43d8969b1e3221b49f6807b22221d7c77c4fa99f523d1c8914fa997c221bc8918cfd297621dc922887120a62e345788b7922b651347d49713242a459473b91712326555cb18952b1a9e31f4605929b10f221a443693e517024e44b4391a518be50947878dc31c6246dca7f87c30f821f1c3e295a92b823812a20c873179a5804a205325971e4c92a26c86b10de21dc07091230776)) (q (ReplayFast.packedGroup 6 0x50c44148ecf27de587cae6886b2c3e36244348ecf10f220a433084b7107e179487983d309a6095c9878d6d278e357487287552d8d573643891a71b621ec4ae6938908d614c486890c71fa246a4702812b10a6213ca3a855527d642bc6fe93571eea1faca39543190d65c74a918661096e4a6c43c883f0bca43cc1e994af2552032c5bc89e922b6298c9c3921522ca27e443493491cfa555c8b484d32a5e3df4a168b8126ee4434ac4943116f221a49a494af13f227a47be8b8122b6298c9c392151cfa555ca97886b255250b4886916522d24ddcac4971d2a46198425b929b10f220fc2f290f307a6032c53b84d31816095c196822d1b3640bc6d99535189a31f4bad8f6d179a3d5c1448e23251658147a48aef1d5a5a3c8bf969917aa5ac4a1293e7232e35b46aa93c71a66392c5618065083e5b74170543190e24e447e18db12216407499d938908d64344a08812b18fa587c6d38c4d18be50c2a39c7e128e54f1e43c886b1b6640bc06583d30cc212dc41f85e521e6366c2698db127124344a3a93c6aa475c7494d88692a463bfca36950d10e13bfe5bc9523158a21b443494af14c627a44fc93491cfa2b34b738b8122b64e1c90a955728aa44348b2916926ee56247bd8aaf2e3a134c332911f18164a6ca438c7d1dfe21a494d971d2a461994269887904ae0cb41e896e52d4e52ec19f92490a6614c476f88692e3a134ca91866504ae0cb4b5392490a5a4a6c1e894af2dca0cfc62694bb045a31f4436841f16f22b1453189e92a5e27e49a48e7d159a5b9c5c0915b270e4854aab9455221a45948b493772b122abc7ab82892d0a4a2cb0296212cb62bbcb27969f205a52845c795d117ae3be276fc8731eda42ac41387130fd63b7c7a94eff90e24e44a908dd90f62317c80e8dcd2c3e5aac99d8eff189a2bbc3a990f117ee474aa36c8791e3a52343d891a91dfe1d5c3b0946caa1b36244348ecf10f220a42ed864b09a6199488f8257065a0f4494596a72dca5434a31948b249252ec19f884f0b121c9434385330a6254d4a36924d23ba3b7c3ed959aa943134c33292490a6221e4a4691a70f623bf4a508eff23f64a04b9a87570ec21d7c25982e10c9e214c7a99515104249e47718dd722065682a91cb7913f252bc53189e910d24d2443592a9158a21b453b8e6917024e1c8ad92151cfa555ca979523221a45948b493772b12032cb8e84d318164a6c43c841f07a602bc8098ecf1b1231f4b0f8c4d261e21c49c8901d25522b144368e6927223d5c685966127622bbc7aa920317ae317c8e9501390da107c5bc89f9295e298c4f48869269221ac9548ac514ee39a45c0938722b6485473e95572a5e548c886916522d24ddcac480cb18165c7494d8879155e5c3c7bd8d0b2d3240b48098871171a480c8298bd72cc22bbc8cc9163284a3fb46058b7913f252bc53189e910d24d2443592a9158a21b453b8e6917024e1c8ad92151cfa555ca979523221a5c3c81696992026480c5eb8aaf10e2414c5c68f7b2e3a032cb308aef2332458ca12916522d24ddcac4929b1eae3ab4a078e3118fa587c7094fed90e61e5c413869120be3fb48bc940f18be4ec47188c7d2cc94c3e41480cb10d2095c7848db32a6a4bdc9879252acc3078cb30501396f227e4a578a6313d221a49a4886b25522b144368a771cd22e049c3915b242a39f4aab952f2a464434b87902d2d323deca438aaf015e0f4c20f916522d24ddcac480cb2e3a134c94d887904ae55946d9902f2a6a4a545eb901310d6095c8178c4d10da02bc20f963918160a2475696b11b1e45fca128e2310d6095c8178c4d206a31f47fa50139eda390c8098dcd00ca37caa08c8792822524abadc879104e5d6a8dec87118da57641b9832d1a2d59e68d6833f2cf20eec04d840d2dca380c74791bd06ee40326f4cf1d0cca134c41485db234e11bca8a975d24f2155406a95992a6a37ba96ed2dd1bd2380ab70d275275158ceb199294a86f21e43899235286d51d625b86612b0214c4ab88db108d6442c7e18879107e17948d390bf2a6a03c4077947510524fbcb70937123ba38144298dfd0aaa37bc82b5475a8ea528ca2e54afae3a52bc434864d20861fbc22f929b10f2134c3328f851de221c4a4693c308de21cc14492bb2a42372ca4e8f111e6e5974a584f119f86134c9c98f112901372e434929b10f25c74a578ef110e24f0c4398f8505124aeca90886d03e2372c03e807b1bc552c622f831529623dfa95dc86909a6193482187ef08be362495d93d90d1a52d478193eb0f3a40fc78d4ef1a95e21a494d88791f0a5c74269864d20861fbc22f8e2f04ae4a2c78488731de2570c6f6935b20d13bde2bd864d208621c42378dd92b421ec477b8eb70d32439c7b185530b3e3692903c8730e26209c9c64ef789a611bc8d387b11dee12cc90354afa95e2f848ad886b14ee36e490a916516f252cc5778e772e3a5cbc557929f2c624ddc864887125da2f347a788731eae45dc1448b8f2a560cb412b8ab710d21934605929b10f242e42698d0d24ea4f242f28ff12e2e43e463e884f189a3cb46c88c5f244d4f26864886b2e3a52bc43892ed10e60a2468d886caa6f0a24196953710d554968cd9220a19352bc5f0915b10d629dc6dc921522ca2de4a598aef1cee5c74b978aaf253e58c49bb886927862f347a788731eae) (q (ReplayFast.packedGroup 6 0x21a49a48aaf2a9e2de48ad9387242a459473e955722d25c74928866109a654bc1448f57253621e4694952317c2302c5e69407179a4554a578a6313d227e44349349155e553c5bc915b270e48548b28e7d2aae45a4b8e92510cc2134ca9782891eae4a6ca918be11816095c196928b045a5a9c57792f12c6234fc63e93771e923d3c93a9177284a38c46928ac3201239b4a26886905125c7426992510cc20cb4116915504ae5a9c9788e6d295e298c4f4952f155e27e494d9523179a456c9c39215269239f4aab928b15de58c469f8b7922ca45a49bb8f4f1a4a2b0c8048be11eae45dc7a49275170231f46058eab264e5a44a7f8c5f2221513695794ff28964c9ca2691f2a80f21c4a90916d1f86554c954961f1e9e31f4a168c4d22ee5a848bf9275284a317c9904d7b9e1a35eca034eab89a6198419682572d4e4bc49734e6da7624cec174852f1cd94556a578a6313d227e44349349155e553c5bc915b270e48548b28e7d2aae45a44358f7d273a2e04a7c910d26ee56248aa952317c23d5c4f4915b295e298c9c3921513f221a49a48e7d2aae2abcaa7939d29f23df45bc8b81221a45948b493772b1245dc43592a914ee5c7494d925118164a2ca9b8aef15863aac816969124ea50947189647295e21ac434971d24a24a2c7ab952317c227a48ad8a63270e48544fc93491cfa555c557954f273a53e47be8b7917024434a9b8ac314ee4aa45778eab205a49d48b2916926ee56248bb8c0b284a38c4b488c6d18de4aac1cc839b0fce317c8e38d9f2b7e4b545c7940129564882b23d44b280234cc62f95bea2ab21c49c8955b18be56fe7ab952317c249d48bb8c0b284a38c494d887910d25c74928866109a60a246948fc32c3e554c626954518fa56fa694c8230fda34a2973cc5f17c23d5c8bb927518fa4a2c57782891816587c9738c4d29fe5a646a493532762489aa25d44b18fa587c8aa8c4d18a6591a973cc0b284a38c462f866109a621e47e18c7d2c3e44446269553109e5c0aaa9cc6d18de4aacaa987e70f6a4b9a928d71d2a464944b97886b10d245f4438948d253621e4414864b09a649dc439953d0f2e42ac34884a1298a1f0c93c85552dc654a4429877b1bea59643f587d8ab734ec499d806305d256e49af527798be2de44fc94af14c627a4a91971d24a25cbc53a886926922b14436886b1b1249dc3cb84d3210214d4b3e96211cd22e048be8b8d270e456c911919328aa54ac9c891a525ee4ceca438be11eae21c4829921522ca45a48b88d4f22ee4a6c63e8c0b29aa489ca008c4d240659e4baa80591be22bba93bcc5f1eae548c5f0917d13d252bc531938722b6488cb8e92512e5e464ca2a8bcd2d4249d4436948710e2414c5c68b79242a45948b491712a56353c8bb886910d636249a489f9253631f453a8ac518165354a7f939124ee39a45778dd32c42489ca0b967918995356a128e311b1221a4269887918fa176c32594d52cca523c87c933b207a213c6c8845d0b8e349a8bec32d04ae548cb8e92512e5e29d4435929b10f2176c434864b16f227a48ad94af14c64e1c90a9165244645a4562886d13f24d242698d891e1237fc97b917d1c5e58c493b928126ee2e0488685850b0e1624ac4953d2d0e0a2418b82891eae4cec63e832d04ae2de420f83d1045a537497f8f3b189a0ae47aa8bcd18be510ab81cc532e06589c8aa8c5f25794946a9189e9295e298c9c3915b24462abc55b945510da3dec5628acd13f221a49a491492cf62de45c0910d242a45948b493772b125a1c605929b24a24e44a9091a5284a38c463e8f7b18165be462691f715de35249019401267949464348f09065a095c928971d09a621b4a91929b10f2521c1e8822d221e349443988270d22562cb7294bb067e0d4c75880d91a2254d4a8f935b215a4934aed95a71bea5164ae385070d9558ce4fc89e910d24d248a48d4916f258caac5c8730d22209cb5483d104ae1994a4691a92dca0cfc1a98eb101b254d499b8f032b163b649268dc108ba508c6df972526b24e9c9494d25845a0f4420f832d04ae0a24b02943b062e349415b82b50566584496c81b32bfa47f46a88df6a21f08b41e8886d290e107c1968257019640d405796392a6a37dc99b94f110e60efc7748eb10d2200e47bb86fd221e52d4371968ca4a32de44368f7b158a27a4a578a63270e2abc55b8acd13f221a49a491492cf62e04a91915b24465154886886b255229dc8a39691234a48548b2916926ee5624b438c0b284a38c45f0841f015e58e4928886d083e3dec56289e9270e2abc55b8acd13f221a49a491492cf62e048ad922328aa44348d2921522ca45a49bb95892d0e302ca128e31206a4aa40658be104ae55946fb8e9f266e4a545e583bf28024654b209524a4a321c45c6920320a6500491094ab15de47deb2e91f6aa6f388c43583d3019657fca9b5571a32e461aa91c8692a465c74269957124a221c47848257171e12dc3309635223e4a6c43c883f16f227a48ad94af14c64e1c90a916513f24d2473e955722d2302cb5390212a1a0f441168c7d2dca58eca358c4d155e345ca5d91bd0f661d543a5954f2bea5d6ca1a8f5320d255445e6884f10423d449bb952b26ea45f47a796012a122e045cb961d2ce555c643580cb10d25c74a91866109a612dcab8929b10f220fc2f283d321e6) (ReplayFast.packedGroup 6 0x18dcb1490752ae63e746e3930915865bbc71c928f159a54ac87e9031226659ec9238a631d1e578c95a92b92d260c6c8b74e8795de5ab47c296310b12298ca95903127ca3e4c74392851c9a59f49234fffa53621e4b8e925110ea21a4b29864b09a6548c33094af10e23624b0f886b1816313c63e83bb067e4b341309053171a2de44f4915b2e2648548b289f9269236dcaab916922e25a6c53a90630bb63ffc87d966f14c6533c4398bcd1e9e51044f488692dde5544adb94172c195106a959440a82f505cb1054cf90d2134c32584a1013646cca675523a95e21c48298b8d16f24944b29971d10d24a6c43c88752a463c64b978a751cc65c4c71d916922e2464ca2a952b1a9e2b145668d9904be09849f58c7d09a621b46c48c4f18163c3c9f6962915de52b462f9030a7db2de4a578b8d2a464944b29971d10d24a6c43c88751e325cbc53a89e92e26464c71d94552a5621c48298e6322d245c46cc825f04c24fac63e864b09a619942378ac510da36249a489f90bb6313c6058fff21f6523c8308a6327da3834aaa8e951ce639a4b35562990e211bc33286372e3258a4984956d045e3cdc7584f198776192c2698665067e5be478c93232e325d4477d4d99a4a221d41dd88692e3a594c94d88792a46192c2698665067e4b3696691cf1df53c66438846f0cca134c78e87b11e321a6434d92011b31548e43592512c3e21d2a57d2511ad621d28aac3d1067e5b92928c86925365c74928915510e621e43cb94af2a4655ecba788712a422f2c8298b7913d2456c5319387242a4594557929f22d22e348b88f4f25522adca979231285a5a8462f961f189a2f848bd8aaf255259d463e8c0b2062489ca3b927515de43648fb967b158638fa918c86909a63f0c918940b26764e4cae187a50f6a3b02abdc873104e21a43cb86912d525cbc25093b310d65394812574f90d24944b8e974f0cbe134c12b832d2d4e4bc494d915510e631f4a578a6313d227e455793492a9e55ec8aa88730d2221a494d88792e3a52bc92888270f2e5d3c32f8ddd2042095c06583d12a6a493462692a916f227a48ad8a63270e48548b28aaf253e45a455b832d1796548c5f08c0b2a5e134cb53942d18fa3ed4978937715de51647a78ec70d963d24b43845d26763e8cb70557b94ea453411683d116f2456c9c3921522ca4a7c8b48ab7179621e4694952317c2302c81096e5189a52ec1a983551f4e3e7c3f595352af6035406c90cd10a62bbc7588efb2d9a58c4aba864726ee3d247a7917924ea317c434971d09a64a6c43c8d29264a54049134fa7865a095c4398691104e1e5c7d390ad249a516436594b508ba38246fa90691fe6547c6ca85071c5e3beaba7c86b1bba317c43594af10d24a6cb8e915510e6587c6268c7d13d2456c5319387242a2abc94f8ab714ee4534954942d269227e47be8b7917024434269822d179645948b493771e9e0f6c06582570d2221e441387972a46302c8da95351ab65d3c9268fb515de5a3cb4891ed18da0e643f383710736571c84681e921ca56ac7814ddd84ae36ca7dac2571c5e40a48ab94d11e054d4663e8c0b29964d426c1ca6314ea453443593872c1e3624b1053b1a762360c7da5155a4a2548cb8e929b10f221a426991552e5e21aca728ddd10e25234b8a8797269656a49ac97052dc55c566ee8b8d16f227a48ad94af14c64e1c90a916513f221a49a48e7d2aae45a4438905322e2548c92882892e3a134c33091551b124a6c43c8d292aa65cbc8318f5717c22f347a791772e2a317c90d5715adde5a8493a8c5f22815c167028fa12e0945064f489f910d24d2473e8ac3159a31f453a886b1816489c8888c4d29fe0cfc1dd939127ca59ec577914101aa5c5468391c1250a39cc7a094590d1a078c04d879d24f5486ea918be11eae37745c68b7913d2456ca578a63270e48548b289f910d24d2473e955722d221c48299171179a3d3c8bb925105125c74269866122aa362494d88791a52554cb97886b18fa29d4605921b2a462f847ab8ddd171a2de44f4915b295e298c9c3921522ca27e443493491cfa555c8b4887120a645c47a7917724a20a24b8e84d30cc245546c4929b10f234a4aa9972f10d631f453a90631816521cb3e960d2aa25a8493a9227189a59e4b9896eca4372bbcb1896a124ea4444a7f93911f2659f62698d072382588475e80632cfa449c29a8f3724353776434971d22aa4a6c43c95232e5e21ac63e925129ca29d426986611b1220a45bc89e922b652bc5319387242a45944fc93491cfa555c8b482891eae17945f08c0b04ae0cb494583d1045a4084b5383172dca2bbcb528c4d1cda52ecb18858726ee317ca038b81221a56248bb922724ea3d245e682b926b25d4c6ee54079cfa4f9479d8f92a2ab2de44f4915b295e298c9c3921522ca27e443493491cfa555c8b4971d24a21984269952f05124a6c43c8d292a46302c557954f22aa501c3cb86912cba21e4ad488270cc2134c14485e504ae0cb494583d1045a5a9c6bd907f1a4a0c5cb7282b9297650f46ee92f91c663484ba9904f1c961c742b19724acbb21c45c6952122da414c7e1955301964aa41e9961f18fa50b4626952b1a9e317c818947715de078cb2e91f728fa2b0c0f6810f03ee4024b3d962b203651647d893eb24b6416c7cf9120a80f52bc53189e913f2))))) (q (q (q (ReplayFast.packedGroup 6 0x179475788732e4e4a6c43c92511bba21a4b8e94b92d9621542f28eaf10e61384332920504ae58546bf91a9065a0a24ba1879307a208b4b538d1721524bc484e8d810d7e1cac3438fe3243e4c1470b809526394276434971d25364944b65934d10f221546ee94b90bca3abc4398289065a1384332822d04ae5a9c9788e6d240a58548728c5f213a35fc5bc942914c627a44fc9349155e553c8ad9387242a39f4aab952f15865c845c7952b1eae2f845e6916522d24ddc7a7917720125d0c8248e051c5e350c93c81df189a525c08b8fd917022e5cb0e8c7d29295c9e43897272dd65384b0a8e331c1e41ac8d6531da8b249ea6bfc32d04ae21e442a85e52e861994a5c8d2909c21e4c6be8d7f0e5a4c7425883d1045a5a9c854930b290251ac27e87850f5e3dbca9a9174ac2b21542f297430d725bac90492792c2a3b32757c8790e2e3abc912509da69a0cb412b887910aa138433285e5240a0a247e08fe710aa138433292052e864274a704fe7883e0f441168d171fcd5b2e434929b2e3a49446ee886d297221e442a96cb1dfa176c41494c52e865bac76896e8ac0f21c420f83d12d4e40cc68b8e332c0e516c2944efda4a24a6c43c8efd0e565c7442a8d7f10d236047f187af1bba5bac3e093a510da53cc3c9906910da21a494d971d24a23774a798efd1c2221e46c096eb290e3ba453a93a5045e1cac42a8d7f1fc63cdcb65887107a2345c6b58c4d2d4e107c5bc89e922b62abc8fc9183158a3dec74b916926d251549bb900b14c62b34b738b8f2a5641945c08be10cca4d244fc84e11eae40cc79d94ef2c0e38ccb878e1729b214a481696912b3a2bbc2968bd7292e31f48a5506990e641a44138de71ea639646fd8ffb25c13bf6434929b2e3a49446ee886d29e61994a5c84e110f2215477e9743240a5bcc434929b2e3a49446ee886d29e621e442a84e10cca52e477e92052d961e4cb868f78ade7412470296f31c1e21cc7e0909d2a423734b55509dad9638bc0ef909d2a4e107c98896069ef321c41968d7d083e0f44116947b1a2e21cc7e08f78a9e71994a5c88791a52138442a87211ae61ea48f3911f10e2095ca7986bf283e3bf4ba1920507a25374a6383d110f22154ba182570f521c8433284e11c1a48dc2598e371fae3cac9c48f3d1c5e5b9499b8f6f28664714a5f54c7a09255547f191a92e0238bc3239279298e376c43995351ebe382441d88371fb63f0470c868d1c3a221469687db22324eec85b9432adeb45dcb7a4ddd90d65c746ee972f2536494443488791ae621c42ed83d32c5e095c43c972f10aa3c748d18d792dfa536c43a4ddd9bba494481a8b8d16f227a48ad886b14ee36e490a9165155e4a7c8b4887120a645c495496532e3a4a6c9a68be1156e317c43484e110f221543c989f9217248c49a4927f202a50b43958873179a5a8463e961f2cbe3d5c7a78ead24ea31347be937a9bbb5c7481a929b10f21794b29886b24a23774b29971d2536494481a934d065a095c43c886909c221548d98661269227e4116886b01960f4c62f8b7913d254dc1448ac328fa594cb8e929b269a3d5c5bc89e922b621ac53b8db9242a4594557929f22d22adc95490b9285a4ddc434934913f22f84270887910aa1e4c93f970d2462405439592ad179a298c7be8f4f17025a1c7a4927518fa5a3cb0f9262a8fb429c724938925e239b4a3e885520163fc4956929d24dd51f65318f7d2c3e31345f08f5722b621ac53b8db9242a4594557929f22d22adc95490b9285a4ddc5c7952b20ca45dc5c08b972a6e2b0c71f8e2318be31f4a3e8aef2a1634cc7cc4ddd90e6377482a547d85120cb412b822d1c5e462ca3e8e9f063607b40fb963d24b9498eb488c4d24c55a3e434934913f2594c5578a7710d627a4b47914715de57747cf8e98a06b21ac1e988692e3a4944270929b10f2215443680cb206a21b4a43886924a21e4cb8e929b10f24224434886d10d657fcb8e9251253621e46b98257083e21b405783d3045a0cb47248d59215140d6438901510e65b2c81a8e232c72313419f94daac7321a494d88792e3a21c46b98be110aa1384435901510e63d5c4368f7b22b629dc6dc8aaf156e2b1456690b91c7e59ec5bc9215253e51545e68f4924ea414c8b2916926ee2e34a958d4f2d0e4e445ea92b11c622fa43c9927f015e107cb1c93f118fa5c0c9b08e6b06524654a7192032a0a5a749f0508990d6373468d90891dd1452e8a5917724ea2fa48c096bd1cd65c0a7cbc86910e6128441687970cbe52342ed864b08be15ec7cb93650ac63b0c2a88e4f10123a4c72a502590e6128441685db2a1e427c26c85852049494692888752536594ca5795232e3a21a432584d30cc221c46c4961f10f221ac1dd9053171a2de44f4915b2e2648548b289f9269236dcaab916922e25a6c19f92cd27d6098412f8fff1d0e21acb1896ef2c522bba743d52b1a9e317c94d88792e3a494443a88692ca6192c26995230cc252bc4388d892c3e21ac6058c4f18fa0eec19f92cd04c23c3cb4d8be113d2456cb89921513f24d246db955714ea2e345bc8e871ffe4a6c43c971d24a221d443496530c96134ca918661295e21c46c4961f10d6302c6278c7d07760cfc966825f04c24fac787969b17c227a48ad9713242a27e49a48db72aae11bc53a9063171a2de406a97312e32) (ReplayFast.packedGroup 6 0x53d4b29971d10d221b40a58149204621dc8d692dd10e254841e9920718be2de471c8aef13d2456c5579183241e58c496e8b8d2a5647e473b937710e2414c6a788792ca621a4a7a902310ee548463e886d1ef65c740a4814b158a302c4fc8ef72692134c3328dd9224a298c8a4911f2cf24aa47698d49267631345c09391205a4752903c87910e61a443cb88272d521c4caed88772a2a49e49038eb72dca1174365835323fa54d2b80c8790f2e1c4c41386912e02426426c8f9aa5bb5c744368149029621dc8d68c7d204627a48ad8aaf23f22de471c8aef1cee460c907963126ee21e460594f52ca621a44fc934909a63e14332911f14c654bc69f8d2b17025a4488695892ab64b744398bcb240e417c5ea92ab18be474c8aa8c4ca5bb38e457789e922b62abc8c1920f2c6221a49a4902310f23e144fc8a632a5e34fc5bc8b81221a34acb48955b23f239dc9bb95892a9e2b148a494f50cca134c88f971d10da05240a58877235a31f47bd8c0b2ca6317c1e892dd189a4eb443b8de308de36cc116832d0512107ca509604a75b29d49d68e3915de27a48ad8aaf2306483cb1888692692408c43c8f8513f2298ca978d3f16f22e048868d2b2d22556c8fc8e7726ee5624a7a866509a6447c63e886d1ef62b1460596531bb211bc3d8933b277a2f5c7ef9294a75b2e3cb198bd7275a2f343cb905f0e26209c34891d32d764cea811d15b155e47e45bc8e3915de39dc8c1920f2c624ddc4368f7b158a21ac53b8db9156e2b34a848b81221a5624b8e8149029621a4a7a965310f234a4605954d13f242e49a484d31c7e3524b48902d204621c490190f110ee46b463e94cb18fa408c438905310da3dec5628e3915de2abcb2989f910d24d245bc886b13d2456c53b8db9156e2b34a848b81217238fc6a4969121e2480c5c69183241e58c4886902d23f239dc9bb9589181655c482f93c318be298c9549199230d532e4398bcb29961e5c82f8713104e4f0c8cb8deb2bb6317c8bc9695281e36cc3238627222238048525571981631f462f9570a04721dc436886b20465c740a4814b251a49026f1ce491bc54906ab38f819c9250ca811d02310ed532e43c88730f2e1c4c34891232131408e43580cb18fa21ac1ed87b12e3a21b40a4814b251a2de471c8aef1ef62b1455789e922b629dc6dc8ab7159a54245c09183241e58c488689f910d24d2485c8e3f1a9240b4b4894f509a647e473b93772b12302cb299023299642fc1a99433189a37cc01c8e431f024904ad6933b24323d945e6905f18be3c5c8e94f65ae3a21b40a4814b251a21ac1ed90231816532c626915b155e47e45bc8e3915de39dc8c1920f2c624ddc7bd8ac514ee36e455b8acd2a122e04886958910d242e471f8d49205a21e4b2994bb2a6a53d426983531be6390c7b687b1248256b499d8c7d2d222f5462f93bc9c735c740a394f510d2594caf095212a9a05540e781c710e24ed643c886d107e5a6c26993b51b6238e49c48f651c4d57860a381c702a6073c0a881d102aa553443c886d107e134c33093b52bc221dc8698877251a3a0c91793f907b652ec72295351a823db2869c86b223e434c903509990f242648504d8590ee0f441a996e4a9eb5c74437814710da53d443b8d8510d25a6c26a8e6527124392a7acd852e3a21bc0a3886d10d253d443788771b0a5c740a3886d02aa21e40a988690cd65d2470f87130e4a3bac4398ff91c1611a472294331a8207348da4e1fae3a21bc0a3954d02aa21e44368d850cd649f441f965310d2387c5bc88691b0a5c74437814710da5a6c5c78af113d2456c55791832a9a594c0aa815102a64a3443c866b24fa3b1443b83d12b5e19ac43b8879107e16ac93780e125a652eca9a87b32b324292ad7d713253e58c4a95934913f22b0cad78db7159a57945c092af2ab647e473b937720ca29d485c941d10ee31f4946972d09ae581270fc873240e209cad4911f214a13448d454f5ad3621c2b96cc5f10da19acb4d8c0b1586447c19693ad1ea25cb46265599904e21cc25b866b0b5616b42d092d31e6e3d4426b85292b3253d43828e1e9b0b5c744378155028e054c45c81512ca65534434886b1b0a479c43588692e3a5534b29886f02aa051c45c81531b0a054443b908524d248bc7249432a3cf21c443c8877235a135435c887701c20f4c92c94612a6a521493e91e71d9949a6437887910ee0f6c070953524de13543c986b92e463514a19948529a249f48f392689b0b2de4578915b155e460c4358a771b724a7cb188d85171a54ac8fc8e7726ee21c48298d4f2e3a21bc0a38ac3156e2b3485c8e3f2bca4e4480e887110ee1ec4b8e886f028e21b4434934913f205440a991ad01c231f40aa965318162b0c45c8af1155e3c1492c8c4d28c250cca4292e525ae57d46d395d921e2317c8e94d8590d65c74437815510f2051c436883f2ca6553493794bb1b0a21cc389882721493616435887710de03846a29604a1a70cb46a0513590ee03846c3933724b250cca4280ff226a434aa5ed5d9297a36149a9953eae3b5c7443b5571979a3d5cab8571d90d25c74928929b10f25b2cb298ddd10ea35ac43894c590aa5314b7556cb90d24a6cb8e8ddd24a252e4b65972710f2179427088550c9644aca6295551da21254b0b572790d24a6c92888792e3a21546ee94b92d96)) (q (ReplayFast.packedGroup 6 0xcb48298fbd13d2456c55791f916f23bbc5778e7717c2460cb29971d224a2adc94f963126ee4f047e192310cc2494c973846f1f0a298c93292a91ed2032c6d9952f28ee54d47d38b8105123d5cb02910d2b120c5c8bb8d2326a250cc93a80392c023ddc5e686fd0d220ae4a5a91ef224d4b9ea7a8eef15de456c55791831f7a449494f9631156e5c749e092e7029605240cb8dcd1be54b9e5618acd10d229dcab495e516f247e473b937717024434ac4968722ae3c24b29923118be4b9c06593c326a2298c8d292a92c6e5a62973cb7917023f0c4398bcd1e924b9a695c86b14ea5c4c6db8f8521724a7c53193cd2c625b048aa8b8126ee313488695892d0e34ac91891ed244e5a648a18d0723824a84afa95b51a9249d4862960115863cec5e54d2ba9ea3bbc57789e922b62abc8c19713253e58c443493491b6e3ef44358f85279a2de48fc8e7726ee2e0488695892d0e5c7412b83d12dca34ec8aa8c4d2d82298c53a8c7d1e1208b4196915718162f84b29886d1a56107cac5902d28760a247ab9275062e0ae495251ef8dc647ba929c25724d54f064f4915b155e47e45bc8eef15de39dc8c194f51f7a449494f963126ee2adc434915709a6317c63e825707a23c24116832d2ca634a4605971d10da2b140a6814b02923dec20f80af1b9a4f046b58acd24a64c54ac894bb189a542401c953517023ddc88695891c8611bc7c2866514c64aa4a97964f205a5a44a0d8c6f25561f9c7e68fcb0dc61ed4ac08dbd2a0236b4b684e439ad63c2468d8df3053e0a2472195db1f4d3bbe43b971d028e21b40aa887902a6455c0e7815103a2594c43491ad1dde1e74b3d8c5f2e3a455c0e7815102a646b40aa88792ca653e499b8f9f028e21b432f88691f86134c945886922ae134c9a494f52e3a07440a88153235a3bbc3ce814710da594c91889f9039e055443c94f9266e3e7c63e8ac311722f844f4915b155e47e48c18b791e524964782913f297650cc6268ab7253e4b94566916922da4e4c34893c3104e3c0c230965525b54e4e6058873179a3d5c7a88f4f22ee3cdc913939324ea57d48f2528baa424a2c79291b529763e9ab3dc871065a4a2c1e89151061e21cca9a8e0b053e56a426986612bb63d848d48fa69e4f1a444138f26acab0444b2a54f996f25c740a3886d13d2456c55791f9230621ac53b8db9253e45a45618ab7159a21a4b2994f522ae05540a98151235a3ca48b68b8d20a60744777879d039e302c4fc923121724d242698e3f29f254ac6a78c7d24b23c14a198c4d25ca40c47be967b0c9a570cafa5157a9ea455c438971d10de05440a9928d028e2b0c436815515e2302c557887718fa351481483d11cea5c4c9658ab713f243146268acd2bca50128abd05313d2456c55791f916f22bc473b965310de5c740aa887922ae4e5c5c691712a42051c436815302a2302ca7a8be1230621a443b8c7d1e0a46b407083d3189a49644fc93372a6a5184a1993491dde3cbc705913f0f3a35d408b81f7253e4b6cb188f032a561a443438d4f10e62f347ab8f5106365a848bc92752cc645fca1284b11e9a3814a7f949d2722298c737539790d25c74437815102a64a349cb832d22ae051c436815510f222e4b29887707a235148a88e752c0a0c3c07492cb10e60a7cacb95352e161a4441395db2b4e52ec7818da109ee13f4371938e9a8b21dc0e68d449e5321dc1e8939724de0384a3094332a6a5814a688f28a2af21ac8ab886f10e240a443b5157aca65c74437814729ea21a4578815502a62b0c435915b155e460c53b8db9253e58c48ab905323f22de473b9377171a54ac6a7815110ee46b485c9569156e4aa4a3b887701c231f46058c5f2c3e3da46c3953b189a50cc9ea903125ca5762a9dcb79171a54ac5c09391234a5a1c6058be110e62f34a7f8f572a76444490194bd1a064ec26cbcbe11b2d455e196971d10de05440a9928d10d6594c43483dd10ee49bc74c80e122ae51847cf939729a23d44794cf291e0553d6b8e965329ea408c90b886d269a5b0494b9520ad835b0443b521790d2408ca7a971d029a21e4aa692171c72051c930878510aa1afc27092cf09663cac9cc5217ae3a594ca7a9023029a21a443c954d10aa1c8484c84e10f261d643c54e399c725c74435815902b621dc06592169c7338e4438887710d653d481196532e3a4d34436841f0296052405793131c92380a71cc86b10d253d48118d7310f24a5e43b971d02b605640659216a0475c7481188772416593643b835126fa3da4a90561d955e5874b2692aea04721a4811929710e25a6c43b94f5252e548406592a910e2414c5c689e922b62abc8fc8b791c722bbc73b9171230629dc6dc929f2c6254ac6a78ab710f2594c8d3902310d25c74aa689f921724d242698661096e1ec4a3b8db117024e44235955b282221cc5e68bd52ae2480c8a18a6308be1fbc983857f23ea3bac8d78f211e061a34ac1927d032e3b2294bc869252e408cb4d971d2ca653d443b825707a25b94a5d975b10e63db619696051a46392a94bc87710d64a5ca7a90230cc221a426983dd10f2594cb8e8257019640bc6d995351eda559c72496051a4650ca94bc86b10d25c74b2994f520460f74b63c86b10f220fcaa6887709a6198425b87b104ae032c6d896c724561b7c37392972d021a34a9a94b4a047) (q (ReplayFast.packedGroup 6 0x544842815501aa31f47b08c4d05120cb4436866b09aa3d5c5f0822d2d4e4bc47368c5f2de936161e88d8526c65b94a9a93f49f0321bc434971d2ca653d478492b710e6051c0a88153210a21b41ed80e124de54d47c093f58f261ae4b91920927ea4b0c7198d452866385ca1e91191d79429e436866b2152345c853938925e23eb470b85611d7a0b7474e82dea56f21dc4348f092ca64adc348886b2e3a55341ed80cb2b2e3a6442a905504ae52ec7c5908320223abc4364e99ae3a21ac4348f09256e1e4c437815102a642141ed926f1d3235147c0943329a23d2aacbc15902b60facacb52b790ee21acb8e92b707d635b295bc25710e653d4144832d1eae2f845e68b7922b62abc8fc918310d629dc6dc929f22d22adc85c92a9285a4ddc7a79177256e2e3ca95967507b65c7468d8d01158655a463e92652ace31341168e4929e2345c6b4928915de317ca604d1ba9ea21a4784971d1a361e4c4368149211148ae6268f4c9a374adc437971d10d6054c724943324dd4ade43b886b2e3a4adc1f58d6ca56f53d44398f5717c22f345bc89e922b62abc8fc918310d629dc6dc929f22d22adc85c88692ca63c243c992b7255250b49bb8f4f22ee095c93f872b07b65c749a489f91a3648c4915965f1586298c7be902f18fa5a3c5c08c4d2d22443462f94949a3753d443982891a3621b295bc8692ca63c2435c879310d60f6c43780e12e3a051c436887304ae53d47ab8be113d2456c557918314ee36e494f8af12c622de45e68ab715862b34a9a92b72a123d2493a91f922d24ddc7a79687170255a46a4969117aa4ac47188be902a64d244fc902f189a508453192d5232a39ac63e8f4ca843038412b8f69266e3514a1980ff284145264f4886913f24d248a4556994ee55a44354d0190d60f6c0a5819d03363404ac890f71f9148ae43583db029606740cd90331a0209bcac8922a9e1321dc78490e527123ef48ab96532e3a21a4269939d0cca3bbc978887104ae0f448aa96e5297634ec1a98f6d1f4e54d406c91fd1a464542777ceef273a5c74aa6886929ea3ef48ab8aef13d2456c5579183224a3c24438974526d2555cb1889f92692298ca978d3f16f247e473b9377171e54ac5c095892d0e2e5c2699653104e1a443cb832d07a2095c1168d17215243949c48d2918162f844368ac5253205340a58f7b234a50947188de314ea58cca00938510da3dec562866510d2134c9a489f910e2095c116832d171e302c5f08aaf13d23cecb038d8d295648829c2cbcb2d5246549c288532442466cb01944708ba4e0c876539da9ea3bbc57789e922b62abc8c18fbd224a21a478488712e8a4da4aab963113f24d24531952f1a7e2de48fc8e7726ee2e3ca958b812b125a1caa7915709a60cb41e88257045a345c85490e52712302cb29971d10d629dc9ce8e4901964aa495791a5284a38c4a28866125e255d45618d3328023dc406586910f2e095c1e8944b28b2356c7265459845a0cb412b92ab267635a4a2c845d21821b2aa28c86b065a21b40a58149083e02bca288e4d25fe064c6b28d34aaeb052c0cd9450a24b21a48ab84d3269227e4a7a88731eae0a245e68f0910e20cb41e88257045a345c8729389171e3ef44f4915b155e47e45bc8eef15de39dc6058be12306594cb8e8c5f224a3e143328a6326d254bcaa78c7d2aae55d4b188b811e924ddca959589172e45ec93a8fa91a564bc45618e6d2c3a53fcb6091109f5321cc605886d25320534b428fa8a24b21a48ab84d329ea21cc1448f0921ca4e2443883d1045a0cb47de8eef2ca65c744358a771a3621b4561866125e239b4892815906a2105c82394e7211944965bc8b8f15de456c5579183224a4a7cb18952b29ea2adc56690b91c7e57945c092af234a2f348fc8e7726ee3d3c5f08f4922f6302c62f94ff18fa4442784d71d1e12482cb264f09955e455c78495211dde53d47de9125156e2bbc43489e92cca3e14531952f255251dcb29961f189a31f462f8dcd20a6456c8fc8b791cee2e348b89183253e58c4a958d4f1816554c81887972461599662f971d2cca31f46e6905313d2456c55791f916f23bbc5778e771e122e348b8918322ae5484a7a8fbd224a4a7cb18952b1a9e21a49a489f91816594caa98797278648c47be961f2c015996905964cac033134818555398fa455c6e6866110d23f0c829915b155e47e45bc8eef15de39dc7848b8d22e2460ca9094f51f7a449494f96312a56353c26996531a52302c5f08873179a0a247ab95532c0245dc93a92272df231326e6ceef1e1254847de83d316f22e3457789e922b62abc8c19521224a4a7cb18952b29ea2adc5628acd10da3deca848b812722469482991f91cee45c46a7968718165094718971d0292052c8d6814d10d2317c6e695912cca29dca488f8518fa3d845318c4d2a5e5514b279189240644e2b32cc5f16f22e3457789e922b62abc8c19521224a4a7cb18952b29ea2adc5628acd10da3deca848b812722469482991f91cee45c46a7968718165094718971d029a21a49a489f917c2594cab48d492406500463e96651a62374c6cb91cd295534ae20f819b05a93c2662f8c7d04ae53d44348f09045a0cb48298fbd13d2456c55791f916f23bbc5778e7722ae302c5f091832ca65c744fc93491a5621a48ab84d318be095c1e894f51e12) (ReplayFast.packedGroup 6 0x51ca4596590f821fac9814d6b9ad621dc12b926a9ad721dc6b591b510f24df46ff971d1a46543443a86911f0220b443b8257065a33f46a2972f10d64ecc434864b0f2e55341e8841f2dca362494094bb1c9643342c2953528f65bda8dad37d10ee095c67e8d4510da4554a868f8110f220b443b972f10d64ecc434864b10ea37fca72957b09ae4d64b56942b219a0bac8da8d5d28754df67c088691a8a33f4b97886b2d5e4df443c4cfd9a8a5c740e88cfd1a8a54347c095c92a3a3f1c92255c99f0254346a2971d039e553443a883502aa21dc43c88552b9133f66ff8cfd10ed37fe7c0886910ea37fc43b4fa39f4657126a2c86f2e3a35140b4816710ee03547984d4590f221bca868f812e3a21a443b8d4528de095c43a935b1bfe537491d550daa1a21da894c9e9270e21a4a979128a753313443a933b275154369be950c9edf2f847ab9274aa1b095ca86915510e9543612b8f812e3a5534a868f6f225658bc1e896e4a2573e04b97912b10d53dbea8694dd10e544aeb8e88791f0221a4b5781cf2a9a2154895864b09c220a412b8f6f0e5a5552a6ec86f1f02095cb8e83d129ba35148c580d528de5b94a5d8e212a9207847ad4e219f0221a426a8e20a3170a2412b8d4523160c841e89367045a0cb443c88292a9a21ac063926f29760d4c75c842128760b54ab08d1f23ae50ccad880391d7a029486854dd87a221e47c0882904ae5c74aa696e529763ae441f814710d95436a86822d065a21cc1448f5717c227a48ad94dd2e2648548b28b7910f221ac8148aef1cee0f44af088691f0229d46058257179a5c742698c7d22aa5b946268f6d13f252dc23793491b1219947c295571cda298cb18940718be4ddc7a49044aa1b537443595e12a1a3e02af0c86f20535c744348f811a8a37faa6ecf812e3a21a4a6e90292e5e57844348f812e5e21e441f83db1052095c439971d2a9a559c6d990a50e4a522cb638f6ca05321bc814886910de095cb8e81531e515376b8e825710e653747b68f68a9bb21a47c0971d10da051c43780cb07b65cbc12b94dd015e05240a5887909a636cca788de91be636240ca930e9f0321dc7c08fbca293452486b4f8190ee3e0443888692ca653d478495212e3a55347938f8129ea3c24bac88709e4f21bc0aa814702a222e40a9886d27e71c5c1e980cb104e1a4435c879309aa4fcc3d6884d10a246b4b0f8d871b6654d479391ab290a36848528df90df23902a7ac87729ea3c247c088712ad221a4b8e954d2ca6215427086b90f26199493f846f0f5a5bacb8695631b5e1cac88e54f5a9ea21cc7ab8be1179a3e044389053171a2de44f4915b155e47e48c1952114ee36e494f916922e23d3c8bb8ab71e1255a442a886909c21e4cb2989f921724d2493f970d0e564aa4a1696752d4249d463e8f7b24624ab45318f7d27222f549588be91c62450ca7a88731eae2f845e68f8113d2456c55791832a4229dc6dc929f156e42e443496531e121e4c438956910aa5c34954942d2d4249d48298b8d16f247e48b491711e9e45dc9a489f924fe1cac27096752e3a31f47bd92ad1efa4e445ea92b11c622fa4531923102aa051c0a88153158646b41e9944b2d1e3bd28a1caef2286480c8ca8e6b1f02548494b944a9ef753d45f092752a424aa44389053171a2de44f4915b155e47e48c18a771b724a7c8b491711e9e45dcb8e886910da2b140a38f7b28f22bbca848a6325aa4e448a98bd72dae2fa4718914f1cb555a6ab48876a017402c9e95569aad23e04a90886f01c253d44398f5717c22f344389053171a27a48ad8aaf23f22de45788e7722e23d3c8bb971d028e2b0c436815302a20554b298f090d7221a43c99723230627e49a49209227e4cec8d68ab7253e0f4c56696312a6a54acaee8c7d1e0a54246268b812722317ca4a5569955e29dcb8e886f028e2b0cab494f510e63d5c5f08bcd1f022bc48ad8aaf230654846dc929f2c625a8493a887120a62e348fc8b791cee45c47a791772e3a21bc0a38ac3156e2b34af2939117aa4ac47188be902a6054443491ad01c221b4784965307a654d4aee8d4924064654735922b98fa3c149154f819e12594cb8e954d10ee3e04842825724d621dc12b905529760f44b725085aca63c2443b8f810e2e5c7443781552a9a05440a99085104e1a4443487932a3621bcb298f0910ee3e0438b971d2a9a0f440a88153210a209ca7a82891a8a462cb7282b929765d4ca1d551baa36576c06a91b5266e3dbca5d87892d7d3e0643b8f091f02215443484d5256e5c74aa6965329ea585498c908729c221ccba195ed10d24adc7848f8110aa5c74aa6965329ea5854a7084d529724c647688257065a21cc33292052e86053484c8421051213543c9822d07a23f9cb539607215240cc04a91fb0d1a1c1c3c2927aabdb57b4436828910aa1e4c26a94b91da2095c19690991afe20e47f18f912e7e08b41e887eb214d5856439954d02aa051c0a8815310da4214b0a886d297221546bf91a905120cb4ba184d50f2608b41e896a72a6a429c3c38785243e5b247eb4f81979a27a48ad8aaf23f22de45788e7723063e04b89929f2c624ddc7a794f52e3a21bc0a38ac3218a27e443493491b6e2b34af28f492ca63c2495b887302a2054c842886d1b0a4abc5ea83d110d25c74b2994f51e124adc4378153028e)))) (q (q (ReplayFast.packedGroup 6 0x21dc9f491ad1a72539478783bb26563e04b97886b10d2192c43684d72d5a1624b8e954d0cbe48a45318b792a1a2e34577971322b6485483c96312a5621e48318c5f2d5e2f844388fc323264f945c09391234a5b548a053e9a6563e04b97886b10d2192c43690f52d5a162443c971d2a9a421c42793e90cbe48a4a86887120a62e348ad9713242a45945bc8aef1cee45c483c96312a56353c63e887718be5abc60593372a623e7c1dd8ddf189a38547a18d830a8214fc9f2931ea6b321d46278f0f206244a49f2537390e62f2cabd8797094220b49b99359275643bc9b2506fa6563e04b97886b10d2192c43684d72d5a162443c8c7d18be5abc6058aef2a1a0c0483790eaa9cb21e47c0886926565cbc43596af2a1a2bbc63e8c5f181643aa87ad71d21ea4cacb8e81cf03a221e4a8688711f0221a4a72971d02a24cac7c0972f10d6197c43b971d039e074443c950d10e221a40a991ad266e3e7c1dd88752af652241448f1b2b3e377a87ac14710d95396b97886b0cbe21dc9f586b9266e0eec43a94e521ea3e842589634aab34cacb8e81cf038a2f84a868f8129123d5caac9177179a489cb508f6ea6575c74437815510de5c740a3886d10ee21bc06a932b10d2403c43c950d10e23e04b8e815102a621dc41687972b5246b499b8f9f1e960eec22b88750d2246a4ab7953d1f420a246d092091e3d4cae437971d2656403c9018f812e3a5534a66887710d636cc437971d04be0984944532b90da22f40ae815f10ee21ac43780c7235a4cac99b8d8701e23d6a901c86f2e3a051c43b886b240621ac954950d10e2414c5c68af116f2456c53b8db9242a459473b917120f258c4a958d4f201e3e0443493c314c64534b0793e517024e44b4391a5284a54344358f8110d2403c438886d2e3a21e4437954d02de05440a993f2a84b302ca128e3118fa5be4626933d2db25002901d6f910e95b66b6c9202a01f21dc437971d028e21cc7ab950d10d2403c438886d2d3621ac89f961f10e944fea868bcd15e227a48ad89f910d24d24807887110da5a6c435913f242a41e4b1896a110e63e0453b90b927fe4f949c88bd52d62414c5c68b791586418c7408e7722e23d3c75688692e3a55347c0950d10e25a6c75c8c0b284a31f443587b110de587c626918127ce465c90196d902de05440a991ad22693ae643c882910de21ac070883f1e3a3ae499481e31b6645cc1868ed6a01f2f34a86887120a62e345788b7913d2456c8078a63270e48548b28e7722e23d3c437971d10d227e4a97934927fe555cb188f9318fa051c4398f5717c245dca868bcd2d4249d4627918115e23e049f2939117aa4ac48db4f939f2621cc7ab8be12a1a2f3457889e922b6403c5319387242a21a49a489f92a5e4ffcaab96312d4249d44389053171a2de48b28e7722e23d3c8bb886f2e3a21dc63e8f4d189a051c43b8f0f10de31f45f0887915e254347c0886927ca4e4476d8c0b29fe317c8884f4d90de5c740a388731eae2f845e6950d10e2414c5c68af116f227a48ad9387242a459473b91711e9e45dc434934913f254bc9ff95572c625a8493a91811f0221b49f2939117aa4ac47a68c0b0f265c8a7a6c8731eae2f84a868bcd15e227a48ad9387242a21a49a489f92a5e4ffcaab96312d4249d47c093e527222f54958887120a62e345bc91651cee45c47a79177230221bca7f8f4cae471ae4904972318be4c8278fc66b0956567c78f9696adb321ac9548a7714c62bc4b6c95f29f2721bcb8e814717c22f34a8689e910d24d248078a6313f221ac9548af114ee3e4c9c88bd517d221cc7ab886d158658dc90191951cd6456c9c392152a5e4ffcaab96312d4249d44389053171a2de48b28e7722e23d3c8bb92b11c6221bcb8e887702a648aa807c86f2e3a051c8075321a6764c82807cbcd10e63d5c8078c7d1dda5434438886f10ea313c43c887720fa2f848298b8d15e22de456189e922b63e0443690631d0239dc8b88f4f22ee21a44fc93491cf2485483c96312d4249d48c091b71db6302ca124eed90f221b48078eed181631f483e88731eae2f845e6950d10e2414c5c68af116f22b0c4f4915b1f02418c7408e7722e23d3c8bb886913f24d2473c921520f258c4b509275293a3c3c62f961f1f2a4442a4ec8731eae2f84a868bcd15e227a48ad900f20fa21a49a489f91cf2485483c96312d4249d443c886d1dda302ca12949d18fa21c443b9053171a2de45618f8120c63a0473b91711e9e45dc144886f189a46047a68f951f0221a432988792e3a05dc0ba815102a646b46d994531e461a1c8848ff90f3a36d497b93a89f2b53fc8c98f949ddb3e04434865308be543443887931dda402a807c87710d6587c63e886b255221b47c0886910f25434438971d10ea3134414900f181621cc7ab8be12a1a2f34578915b10d629dc6dc921520f258c4b509275284a21c48298b8d16f22b0c7c0886d20c63a0473b91711e9e45dc8c0886f2172583c9f2939129fe3d32807c7ef0ab621bc063865310e60a24aa687930d72403c8028f230be205dc0ba8e2302a2054ca549109235a0b9c17182ff1aaa50faa86d50d2d825c72a86d50d10ee095c8aa550daa1a35ac43c87131f0220b46a293b310d2192c25087972e3a553443a86912e025044855942b24aa134c429886d0ece1da491a8d9d1c12) (ReplayFast.packedGroup 6 0x3d667ac8876a69721b49a58873179a2f549588e312556317c8c2886d269621cc14692ab2a9a5cbc435865f249610845f0864b1b46302ca7f965118ea3cd4aa6880102aa52248434f359e6a34646e74da3ae5e21ac43b835102aa5abc6d14d6f82d2059c6b7548da1ea21a4b8e8f81291a3fac7de88769fd721cc3cb83e707d63facb5c887525de026c87183bb10ed523687a948d051a105c43b83511e655236a46971d029a43d2a46d0f5082e52344348f812a1a21c4995972f10d621dcb8e954d0c9621b41f584d32502523c9ec8589101a5c249a388752c325d72a46d0f502aa5c7287ad0f510f24caca86887110d23e04b97886b291a5c74aa6953d10d23e04a86887126565cbc4358879251221dc82196af25d6414c5c6915b2e2648548b28b7915de39dc8b8833f0776302c87a8f0f1eae317c9428a7517c2192cb8e954d09a619949408f8508de4b342c48c7d20c2298c6e282611ba2453472a960f179a555c7a7963122ee5a847b7911129fe4e447e493e4aa7b21cc3cb882d02ee05cca9e88751e4605440a98877067e3ee2791c87707760cfc8718f2325de5aa438e975caa7b49e4a9e5289a0864cacb8e81cf10ee0eec99b92eb04c24a22821cc5f1f024cacb97886b21ea4a14b15887913d2456cb89921522ca5434438886914ea192c8298b8d16f221d462690432556298c63e914d2c1e555c8b4917120625c740a38869265621e4a8688711f025cbc43594c5181619948298b8d16f2456cb89921522ca43d49428a750c9621d48218a63229a583caab916922e231f493c855910524aac626948d2e3a21b4b778ee72a5612c40b98d4f26023e7caac503195de5abcb188c0b2a56353c818960d2a1143d643c8f8110d24cacb97886b21ea5c74aa68e3b27d621dc875923b10ea0eec19f91cf2d4943aea86887110ee1adc9f588791f0221a4995972f10d6192ca4490eb23260eec19f86652599464e43a8c4d2326313443a8f8110d24cacb97886b0512192ca8688712e3a066cb56922924020ba4b319126a1d74cac9f588791f0221a4b97886b2d5e5224a868c7d10ee317c5778c0b0c9621b4b568589266e0eec87556638962598a71dcc5f2a1a21c48298b8d22b63e04995972f2e2648548b28b7921ea2bbc73b917110f221a453a8be12e3a21dc71d88691f024cac87a88772af65c74960957b1f0221a4995972f10d643d4a868871291a192cb8e954d1ea23cdc6c484d30cca4a0423793d927f64ba42c2858921d2418434b8c4d2902464a7a8c8791f0221a4995972f10d643d4b57957b2e3a21dc7a890f51b0621dc434957b2e3a135c6919193189a0eec97591fd266e09847e44f519ea2098412f8fc8a58321d41dd833f258256e4a564e3b90e62f2c7a7923b10ea313c7878e3b10d25c747c0950d10e24cac91d887507765cbc435948d0cbe40947cb84d32b0938ee71d96312d4245ec2698f8110d212843cb887926565cbc43596af18162f843258d9d18fa3e8aac2cf8110d221cc250932b0c965c74b5695850b12358291dc8732e5e21acaa6923b0e3e1c74bae52c19f024cacb97886b10d2192ca8688712e3a553479b84d3250211bc9ec92c0a95b21e4b97886b2d5e3d4443a92eb04c23f22adcd71d1a4621dc1dd92eb23fa4cdc1308fc8a32754344389053171a456c7c0932b2e5e5c4c90a916516f22bbc73b917114ea38ecb18952b1a9e2b14435887918fa21a4b57828918be302c8c98d890cca2b34adc94ad2061360e7c0932b2e5e21ac43c887710d243d4b57957b2e3a360c43490f505125c74abd819b224e0ba4695822b10ee135c69191fd245231341dd933704c255d26c1cf5104c255d2914cf8126565cbcb8e954d10d6197c9148d83083e0a240cd9711272a54344389053171a27a48ad8f8126565cbcb89921522ca2de45778e7722e2555cb18952b1a9e5c74aa6886b0cbe48a4531906310f231f443496af0512317c6058a751f8656e4b0692a2aaf7317ca86887120a62e348ad8f8126565cbcb89921522ca2de487a8aef1cee45c443c886910d65abc605948d17c221b483c865f2c6231f4a958d4f2af621e47c0932b2e5e21ac43490f518fa5434438887718be5abc6058aef0c965c74aa68f3721d6134c940846f27b20eec19f92c0aaf755ec5f0950d10e2414c5c6915b1f024cacb979713242a45945bc90f515de39dc8b890792c6254ac6a78f5722ee21e4434886b2d5e0a248378c7d10ee317c6058315219e21a499584d310d241bc43c8f8126565cbc43590f52d5e21b443b8289062a1e7432f864b2e3a553491496ad29ca16241dd8f8110d24caca8688712e3a3f0cb7d84611ac1433e43a8c4f07763c3c9138f6f2d42433c5e6557b979655ec81296a110ea313c7cb917b1e1e40c491393e524ea4a9c6c152c1a5825d42837d50d10e2414c5c6915b1f024cacb979713242a45945bc90f515de39dc8b890792c6254ac6a7887910d621a44368c7d10ee317cb578c0b291a2f84325971d2a9a135cb56858520de4dcc43c8f8110d24cacb97886b21ea5abcb8e954d10da197c26b922914c654344389053171a456cb89921522ca2de45778e7722e241e4b18952b1a9e31f462f8c0b26b22f84a86887120a62e348ad8f8126565cbcb89921522ca2de487a8aef1cee45c483c96312a56353c7ab917710d20a24b8e84d71a46)) (q (ReplayFast.packedGroup 6 0xd4c06c8eb09d37093474d4eb1845a0cb47585041a59a21bc8208f8310f221a42f295a922b65abc38b88552ca6468484a515b90f23e0c43492cd18fa21bc2f289e922b63e145319387242a44a4aab916515de58c48b3952f2e3a0f049a489f91eae2f2c62f8c0b049a4cdc7d5858901b203448388a752d4a2abca9094d3045a467c1968e5322a25124626835328663d3c7588d1d15864f5c8a48c6d17064432966d7372e394c6e123931a9eaf3e0c43c971d10d23d5c43a965307720cfc966971d049a4ce2966c86f0c96134c332824d25993d5eb8e8f57203e33dc43c8f83208221a47c2886f2e3a21541268d7b10da5194a43841f2e3a09341e0866510d2134c9c5822d07a20cb4b53950300c601948fd972923fa380c7d7802f1d1644840538d46a8cb3eaca904cf7849a33dca32971c99ef3eaca904d7b90de134c43c95a90bca35ea80fd7372e393d5e7c188792e3a21a47ab97372e393d5e43794630b1209349b3c3c1266d41064398f8310f25c74434904126ce21c47ab885510ee407c12683c11d353d5e9b38b8d10e221a482084d3269227e44398f57179a3e0c5f088792e3a27a48ad8cf71f064d9c43890410cca21a4269934913f221cc62f88792e3a27a48ad85e5284e505453193871ce244a490a955722ca543c55796532a4246ccaa792a9237253dc8b38f8d10ee21a443c90411f06134ca1393672a1e3424a904f8d95de3e3498c909f1e1a4fdca69887718fa193ca8083c107a638d47df971f05125d449b78c4d278a52ecaf78f891f9d33de67b8aef1f0a57dc5318aaf2a424da495493871ce24f348c1915f2aae50b4b27923328923ce47b78f4f17aa45dc9588e312e3a21a443c84d31f0a400c6268c7d2e0653fca708c0a9d373eac99b95210b12518a67bd7372e39543e43484d30bca5c74b9b950ea6cf4d9cb8e887310da21dca43824707a24e2c116832d1d6233dc74d5367a6ce3e0c43488792e3a21cc82093a110ee091c269948307824cda9b3d71d26ce21ca820c86f2e6e5c729b3c87707a24d9aa69caaf10d24d244fc89e927994d9e43b824727164d9ca694f8390d65c7443b83d323c1400e04d83c510e6103410a90031f060c7c82090dd2cfe50248dd91b11d764d0caca886c9a135c741e08e3507a634244398e23049a0c7c1448edd26de4b8c18c930d1c0e4f14197939f28fe3f4cafc802f02e2561ca19510da21a364c5f0917b244e506c93a9243254e56cc86c939520555a6eb9b971dae3a5a6c0a6887726563e04767961f10d2543487a8f1910f1587eb0f8ecf26563e04a86887110d243d443c887524f23c74a8a4ecf90d243d47c0886b1d9e414cb7c886aa0a721e487a88691f024cac325950d10e25c74aa6887520a62f349d993c31bd65c02829d71d2d36414c130825f1f913b3e76796f910e9414ea86887120a62e345bc89e922b621ac53b8db9242a4594434971d1f024cac87a969b10f221d495490b92c1e555c8b491711e9e3c749a489f9019620a4b0f85592556313463e83d318be35cc60594f12a6a051c7e48aef1c1658c498096a124e24ef453194eaac3f5a6cb8e814d2c3e21a487a932b2a1a21e443b8f811e32587c43a88692a1a21c487a932b28da3e02b0fc87910d6587c43b80cb07a63da49f595351b663e827b4c86b10ee032c1e9969b2e3a3da41a990972a6a09847e45097aa1a21ac434971d1f0221c499590f52d3621e484b90632c3e21d43258deb02ee05d46c484d327b2377ca5a879d21bd3e867c08875105243d4995950d10e221a42698f1d1f421554ab78def0d8e5b8a7b4d71d2d3621ac43b8f6904c2097c7e4506390d6587c43a88770fde418ca5d944508be469c82b8f1d24e218c4ae9506390d621dc7b4826104be3f2284bc8791f0221ac87a961f10ea20a443b969b2e3a553484b8db304c2097c7e4569b90d2543443890f510da5a6c43490f510ee3e048318ecf10ea5be4435506390ee21b4434950d10e243d4b4d906306a2482c14684171e65482eb8e906310d60fac9058f68a0c721b487a88691f025c74aa6887920c621cc7678797299a21d443b974b29760eec0bb817321c5418e434886d2a1a21c487a969b10ee54344389053171a2de47c0886d20c6456c5618e8110d629dc6dc921520f245a48b893ef14c64534954960f2dde54ac6a793b515de4f94a1b96f910d243d4995886d18fa137426c950d27222de45c0955b1d5a21c443c8d73181621d46269493179a2f54b588c5f2216489aa1bc86b2df22de4a868b8d22b621ac53b8db9242a41e47c093ef14c64534954960f2dde54ac9da8aef27ca4e445c0955b265643d44368879107e50dc5e68bd510e2414c8318ac31d0245a48b88d4f10d235cc6058c7d10ea31348858c5f2779442e43690f5265654344388f8110d23624885933aa76b43d4b8e954d265621a4a868871039e21ac0e393b4a7df21dc43593ef2df221d29f7c8691f024cac43588792a1a21c443b80cb10da43d4b8e93ef2a9a071c9da53ef89a6469c9f791f5242543d6b8e90f5029a3e044348b792e3a543499590f522b65cbcb89948d2c5655ac4389053242a45948e1916926ee2e34a958d4f10da4b14af4954d10d6197c92593912d0e2e048d2934b10ea3d642108feb10ee0d1c1ff91129eb31084b97886b1eb2553440088772c3235bcb368d7d2bad) (q (ReplayFast.packedGroup 4 0x50cc2698665223e445cb8e8877049a213c42989152e6e3eac1e092812a42394c323919f29764e34348924d24ce1fac81c5117a69e445ca5d971d10ee09341e0932f1ca6548288bcf83222e4d3cb29886910f221cc413871321361a443cb9122a22f21dc9a7971d222e54841e991e0a22f445ca1a934f10f250cc436866510d2134c1e893371a0a4ce4aa685ef0bda422cb8e824d063e4d3cb2994331f0621a4b9980d529e63504728831126360abc10882ad1d09422e84581e91f824d3cb2994331f0621e4b8e88692a2a5a1299cd3372866445c43484d32e3a093499c904c9a0b445ca1a934f10f23e0ca19886d10d25c741e896531a0a521c2f785ed2a2a5a12a43d71d266e50cc88b866510d2134c9a7943510da521cb298f83209a5cd40a3911929e63a4299bd433222e5c741e0824d0b124cdaa1ad34f2ca650cc7c188792e3a21a4a1a97472e663a3288bd71d222e21aa9a7c86910f250cc32585db2e3a21dc126934f250221ac1e991e0a50321dc434971d250216249b3534fae6e5c72a19d71d2e6e21ba98dc24507824c6ca198355005e4d3c136826aa86750cc98d4e5180f63942b42c871048a08b419696851a2e4cc2746c29f0e423a327c1c8772e3a3e0c4348879259a0f044378e9b208221b4b8e83c107a2091c72990bf06aa) (ReplayFast.packedGroup 2 0x269e3ef443b534fa69e21dcb8e973d2e0e5c7443b934f2e7a21ac12683c106a221a4b4d886f23fe518ab83d7072a414d3eb8e8877049a4d3c7d5886aa69f4d3cb8e943310f2445c7c18877049a3eac9d095209f074d3c43488791f0621cc3899653104e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000002000000000008000000004000080088000000020200050000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000002000000000008000000004000080088000000020200050000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000002000000000008000000004000080088000000020200050000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 30, 45, 53, 87, 91, 103, 122, 159, 205, 230, 234] 0x44000002000000000008000000004000080088000000020200050000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
