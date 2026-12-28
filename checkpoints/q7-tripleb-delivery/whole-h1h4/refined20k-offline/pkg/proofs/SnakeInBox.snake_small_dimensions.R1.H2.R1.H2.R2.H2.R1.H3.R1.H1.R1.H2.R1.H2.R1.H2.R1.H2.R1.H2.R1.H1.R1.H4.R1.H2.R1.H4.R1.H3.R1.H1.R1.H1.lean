import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c4c859)) (.fork (leaf 0xfe1dc33837) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ea3cc5a8b3)) (leaf 0x16e2cc51833))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x10c15f) (leaf 0xe45c124e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1d239c718c7)) (.fork (leaf 0x16228448889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xca58d240)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xde13c1780f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xffdf825e)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1be36c6789f)) (.fork (leaf 0x13623445883) (leaf 0x124e42274))) (.fork (.fork (leaf 0xca15424845) (leaf 0xba56d236)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844f89d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xf25dd256)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422644b889) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xd95ab248)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x133836)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(inc h 14 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 18 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021fc3b85f) (leaf 0x138840))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0xb255d2b8)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023e47a8b9)) (.fork (leaf 0x17e2844f897) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xeadce252)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd1d9c336)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xee19c1b827)) (.fork (leaf 0x1722a452889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x105603262)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e639c718c3)) (.fork (leaf 0x19e2444788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc357f23c)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2102202402803004)) (.fork (leaf 0x14227448821) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x12e8ac)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1b62744d893) (leaf 0x144e82502))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdf5b724c)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x10e1b1) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x110e1a268)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(prev h 0 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f637c6d85b)) (.fork (leaf 0xf61cc3583b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1b235c6a8d3)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe75c738c)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce38c53867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb615429813) (leaf 0xce595242)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xf616c1d81b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x102dfe260)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x116a2b)) (.fork (leaf 0x19a2744688b) (leaf 0x128649276))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbf57723a)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x4f01e)) (.fork (leaf 0x14227c48821) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12d82a)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b22e44c889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xdc5b1360)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xda1ac32863)) (.fork (leaf 0x1e22c4568a9) (leaf 0x15587a))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14426)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ba3546689d)) (.fork (leaf 0x18628c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb6565234)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xea19431825) (leaf 0xee5d53a8)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16e27c4b893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd5da4246)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1762b45582b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x10960b264)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d239462865)) (.fork (leaf 0x11518f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc6d8623e)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x14620c11803)) (.fork (leaf 0x1c62ac51883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xfcdf23e2)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17627c4d81b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12781e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762d459833) (leaf 0x2b7))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x11361f26a)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(prev h 17 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11762726c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1da394668c5)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe65c5250)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1de39c718a7)) (.fork (leaf 0x12e25449883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x121812)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xea1541a815)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1308b0)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be35c6785f)) (.fork (leaf 0x19626c45883) (leaf 0x126645274))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbd5732e4)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x85)) (.fork (leaf 0x1c22844f899) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xf45e1258)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1722644a889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xdb5af24a)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x154878))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12422)) (leaf 0x1aa3144a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 12 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x14622c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb4561234)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1be27c4d897) (leaf 0x14785e))) (.fork (.fork (leaf 0xd219431845) (leaf 0xecdd2254)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ae2644b893) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x123896)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22e454889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x106e06262)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3a472865)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc4d82302)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c629451883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xfbdf025c)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1b627c4d893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xe05b924c)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x111e1c268)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 17 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1f61ec3585b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3cc728e3)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14685c))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1298a2)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x122894)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x15a29416825)) (.fork (leaf 0x1622a453889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x103e00260)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2b44888d) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc157b2f4)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x5d03a)) (.fork (leaf 0x1c22844e899) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf85e925a)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023c4748b1)) (.fork (leaf 0x17627c4e89b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdd5b3364)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c440871)) (.fork (leaf 0x1e22c456891) (leaf 0x185703604))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x1348b8)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15226444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb8569236)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023f47a8dd)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xf05d9256)) (leaf 0x1da3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23a473869)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x124898)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1722dc1c837)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xee1d439833) (leaf 0x10a60d264)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea39462865)) (.fork (leaf 0x1a224447889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc8589310)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x15222414809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xfedf625e)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422744d895) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe2dbe37a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1762dc59893) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x114621440)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 6 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b23544c859)) (.fork (leaf 0x1021e434859) (leaf 0x1368bc))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f63cc5d8b3)) (leaf 0x1e62dc59833))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ba2844e895) (leaf 0x1458da))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1288a0)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1de3a473867)) (.fork (leaf 0x1a22c448889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcb58f240)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1005f93f0)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15623c45883) (leaf 0x125643484))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xbc5712e0)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023e478881)) (.fork (leaf 0x14227c4e821) (leaf 0x149862))) (.fork (.fork (leaf 0xda19422825) (leaf 0x12c8a8)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x142854))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x12581a)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x10c611266)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb355f2bc)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x12a824)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2744a815) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd2d9e33a)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722c454889) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x105e04406)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e639c71863)) (.fork (leaf 0x19e27c4788b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc3d802fe)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844e821) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xfb5ef25c)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x145683504))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdfdb824c)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 0 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1378be))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63cc6d8d3)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xe7dc838e)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de39c53867)) (.fork (leaf 0x16a2644a893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe615429843) (leaf 0xcf597242)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x7a0d416825)) (.fork (leaf 0x1111a7) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1035ff260)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2744888d) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc05792f0)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x5702e)) (.fork (leaf 0x1c22844f821) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf75e725a)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023c4768e9)) (.fork (leaf 0x13e2744d893) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdcdb2362)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xee1cc33863)) (.fork (leaf 0x1822c456891) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1fa3746689d)) (.fork (leaf 0x15224444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xca12422843) (leaf 0x11b806)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x10ea1b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x12b826)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd65a5348)) (leaf 0x1121bf))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x7e0ec1b833)) (.fork (leaf 0x10f1ab) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x109e0c264)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea3b472865)) (.fork (leaf 0x14224447889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc758730c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x12222408809)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12f8ae)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x148689288))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe25bd24e)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1e62d459893) (leaf 0x2bb))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x113e2043e)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 6 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1de39c678c7)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe6dc6250)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13625c49883) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xcd593242)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1025fd260)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15a2444688b) (leaf 0x13b846))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11d80a)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x87)) (.fork (leaf 0x1822844f891) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xf55e3258)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1de39c6786f)) (.fork (leaf 0x1722844c889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xdbdb035e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613424)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 12 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c23746689d)) (.fork (leaf 0x14624c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa611421803) (leaf 0xb5563234)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xeddd4254)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd4da2246)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1622b41882d)) (.fork (leaf 0x1762b4558a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1328b4)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3a472865)) (.fork (leaf 0x11018f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11f88e)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x11620c05803)) (.fork (leaf 0x16629c51883) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xfc5f13e0)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b627c4d88b) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe0dba24c)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762d459893) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x13583a)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 17 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xb155b2b4)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x112a23)) (.fork (leaf 0x1be2844f89b) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe9dcc252)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd159b244)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d22a453889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x131832)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2744680d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11e88c)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7506a)) (.fork (leaf 0x1822844e891) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf95eb25a)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2744d81b) (leaf 0x144681286))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12689c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2023f44087d)) (.fork (leaf 0x1e22c456831) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x110619268)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1922a444809) (leaf 0x13a844))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb956b236)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x14227c4e899) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xf15db256)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d239c54869)) (.fork (leaf 0x111197) (leaf 0x13e675282))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xd85a9248)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xda19426845)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x10ae0e264)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16224446889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x120890)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0xff5f725e)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ba2744d895) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xe3dc024e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x17a2ec568ab)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x114e22442)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 11 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 14 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021e43b859) (leaf 0x13683c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17a2844e895) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x128820)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a228448889) (leaf 0x13466127c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xcad8e240)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xffdf83ee)) (leaf 0x1c234467891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13623c45883) (leaf 0x125643274))) (.fork (.fork (leaf 0xca15426845) (leaf 0xbbd702de)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x2023fc60881)) (.fork (leaf 0x1c22844f89d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x12c828)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da394668ad)) (.fork (leaf 0x1722644b889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xd9dac248)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x1338b6)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 11 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1021fc3785f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb2d5e2ba)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17e2844f88f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xeb5cf252)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2d44e895) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd259d338)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x620bc1682b)) (.fork (leaf 0x1d22a452889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x105e04262)) (leaf 0x1e635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e639c718a3)) (.fork (leaf 0x19e27c4888f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc357f2fc)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844e821) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xfadee25c)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63d479873)) (.fork (leaf 0x1762744d88b) (leaf 0x145683286))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdf5b736c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x110e1a432)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 0 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 16 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1f636c6985b)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13783e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc6a8d3)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe7dc8250)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de39c638a7)) (.fork (leaf 0x13a2644a893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xced96242)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1422741081d)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x102dfe3fa)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023846e8d9)) (.fork (leaf 0x19a2b44688b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd212422809) (leaf 0xbfd782ee)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x5602c)) (.fork (leaf 0x1822844f821) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12d8aa)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023c4778b1)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xdcdb224a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xde1ac33863)) (.fork (leaf 0x1622b454831) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10e615266)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ba3546685d)) (.fork (leaf 0x13224444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb6d66234)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xeedd63aa)) (leaf 0x1da374668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e23a473869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141852))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xd5da4346)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xea1cc1a833)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x10960b414)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239452865)) (.fork (leaf 0x12223c46889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xc758723e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x18620c21803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x12f82e)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b627c4d81b) (leaf 0x147e88288))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12789e)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x113e2026a)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 10 6 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 6 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63746d85b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1be35c678c7)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17a2844e81d) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe65c5388)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de39c71867)) (.fork (leaf 0x1a625449883) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x121892)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x101dfc260)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x126e46274))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbdd742e6)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7)) (.fork (leaf 0x14227c4c821) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xf4de2258)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1b22644a889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xdbdb024a)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xba16c2a853)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 15 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c23746a89d)) (.fork (leaf 0x18622c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xb4d62234)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fe3ec798db)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1478de))) (.fork (.fork (leaf 0xd219431825) (leaf 0xed5d3254)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1d239c728a9)) (.fork (leaf 0x16e27c4c897) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd45a1246)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xde1ac1782b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x107607262)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x10d18f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11f80e)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15629c51883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfbdf03de)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63cc71873)) (.fork (leaf 0x17627c4d88b) (leaf 0x146685286))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe05b9370)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762d4598a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x111e1c436)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 17 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb0d5a2b2)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea3545a875)) (.fork (leaf 0x14227c4d897) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe95cb252)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd0d9a244)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0xea1941a825)) (.fork (leaf 0x1722a453889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x103e003fe)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13c848))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11e80c)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x6a054)) (.fork (leaf 0x1422744c821) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf8dea25a)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x143856))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12681c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023e440879)) (.fork (leaf 0x1622b448831) (leaf 0x15687c))) (.fork (.fork (leaf 0xf21d439835) (leaf 0x10fe18268)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19226444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb8d6a236)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xf0dda256)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d239c64869)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd7da8248)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x20230440841)) (.fork (leaf 0x1622b45582d) (leaf 0x152874))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x10a60d418)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ca31452865)) (.fork (leaf 0x14224446889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x120810)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x19222424809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xfedf63ea)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17a2744d895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe35bf24e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x63e))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x114e2226a)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(finish h)⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021e42c839) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ba354668c5)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1422744681d) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe5dc4250)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c63867)) (.fork (leaf 0x340580a012223846010) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcbd9031e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x130830)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be35c6789f)) (.fork (leaf 0x19623c45883) (leaf 0x125e44274))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xbcd722e2)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x5)) (.fork (leaf 0x1822844f899) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xf3de0258)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da3345686d)) (.fork (leaf 0x1422644a889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12589a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x10ce12266)) (leaf 0x1ea35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 19 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ba36c6685d)) (.fork (leaf 0x12622c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x11a804)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x12a8a4)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e2644b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x123816)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xda1ac1682b)) (.fork (leaf 0x1d22c454889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x106605262)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19e27c4780f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc4581300)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x640a813024043084)) (.fork (leaf 0x14e29451883) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xfb5ef3dc)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17627c4d893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdfdb836e)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16e2d459893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf21d432855) (leaf 0x11161b434)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f636c6585b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1d239c728e3)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14d693524))) (.fork (.fork (leaf 0xe619431843) (leaf 0x129822)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2744a893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x122814)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xda19416825)) (.fork (leaf 0x15229c52889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1035ff3fc)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2744888d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc0d7a2f2)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x5b036)) (.fork (leaf 0x1822844e899) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf7de825a)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e2744d88b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdd5b324a)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xf61cc35863)) (.fork (leaf 0x1822c456831) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x134838)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19224444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb7d68236)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x110a1f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148860))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12b8a6)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13d673282))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x124818)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b4558a5) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x109e0c416)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1da39452865)) (.fork (leaf 0x16224447889) (leaf 0x13e84c))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc7d8830e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1322240c809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c868))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xfe5f525e)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148689510))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe2dbe24e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bd))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x11462126a)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 6 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61cc3585b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1a233c668cb)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe6dc638a)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ce38c63867)) (.fork (leaf 0x1a626c49883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xcdd94242)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1025fd3f8)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15a2744688b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11d88a)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x4e01c)) (.fork (leaf 0x1c22844f891) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf5de4258)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023c4778e9)) (.fork (leaf 0x1b22844c889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xdc5b124a)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x20238440861)) (.fork (leaf 0x1822c4568a9) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10de14266)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x18624c41803) (leaf 0x139842))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb5d64234)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xea19431845) (leaf 0xee5d5254)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd55a3246)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x720dc1a833)) (.fork (leaf 0x1762b45588b) (leaf 0x151872))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x108e0a264)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d2394628a5)) (.fork (leaf 0x11218f) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc658523e)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x12620c09803)) (.fork (leaf 0x1c629c51883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xfcdf225c)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e634c59873)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144858))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe0dba372)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2b5))) (.fork (.fork (leaf 0xea1942a835) (leaf 0x1358ba)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 17 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021fc3d86f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xb1d5c2b6)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x14227c4b88f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xea5cd252)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x140850))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd1d9c244)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xde19c17827)) (.fork (leaf 0x1622a452889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1318b2)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2b44680d) (leaf 0x12be50278))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc2d7e23c)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x79072)) (.fork (leaf 0x1c22844e891) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x12e82c)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1762744d893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdedb624c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x2023fc4087f)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x110619430)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x11e23445883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb9d6c236)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x14227c4e891) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xf1ddc256)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13225c4a889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xd8daa248)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xea1942a845)) (.fork (leaf 0x1da2b45582d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x10ae0e41a)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1a224446889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xc9d8c240)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xda1341680d)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0xff5f73ec)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14968b514))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xe3dc037e)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1722dc5a8b3)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x11562326a)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 18 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 14 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x283444f40c98192254a128c0bd04a10a5e2be8572852b25741c189d1070d0a461c1895c8277369409d8da682270234089418592b2085c0c2428d861e0f4a145cd771af222ec45e8128850f04a436d87d4850b20fc3f0424f849e2572141c4b912a10a066608cd6826f34dc09b8d3884ef371413b427d861e0f2a12ac2551b9d09de12a8dcc84bf097c4ad42418612090213ac3df07a507c61e989b3079107b64ac81f1136207b2139c62b0c4909ae4a985c5018e170a064c0d701921702132c837104a0b4a131c3e5079d09064af83ff0481097e15389bf0551096e09482270e1a1b3c3a242599aee0dc46bc42578e82283c39f42559b9204f46e542538ef622fc3a1418592b206140f64249904a0922128c0a70b8505460a88954849f231c187838484971de43bd896a8137026c094424192be05c41204249906220dc4ad828f05a5044e0898128848b1db4507876a8473253c3468238840308044ad424187c20f420f6c1ed12b107de0fb8958847f0f344af423d8e1a1b443a04239929e2094272850e81d7255407583ab028d03de3ed80f70fc108d62c781248463173c2ea8210845f1bc43ed422d8c7e089a115c76f141a1dca113c77d0eee04a2112c2930fb5088e22c877d0e890886289894e843f0c6c10ec3ff079108463f5821084370ba4169821385320a6c091420184021f44108c7ef0251083628b894e840b246c1e842038f221e54092420192b61f3408187d083f70a44146812283d701b405941e9852e0a5409141e79bd637ea0afc15f187507960af8c3883c3057c61b41dd82be30d20a0c141169d076e0a08b4c83ab05045a541d382822d220e6c141168d05360a68b408393053459f41c1829a2cf20dfc14d167506f60a68b3882a7054c59141b982a62c820dbc153163d06d60a98b1c8367054c58d41af80162c4a0d6c183158106ae0c18abe8353060c55e419d83062aea0cdc155153d058e0b18a8e8333058c546416582ca2a020c8c16514fd053e5388191029e298a0c7c19114bd059e36e88a90e15057e61780011861051e0a3895482b72a5c54c807b894a01ec4ad4153962e04c458c414d966a2cdc076c95501da16444ab414b964a2664593414596a22d4c08bc11712a905065a18135168901765828b0315b6264c56e400b80162bc4580400b833201740c18ac303022ad40b38aa502c62a540a58145029a054c0ad8141001637e46fb8a248017002c5194141828229020adc15b1495054e0a98a58829b05345344145828a29e20a5c15f150d01760c1818102aa058c0b28ad715b22b1c5608ab115662aa45508a8f1502063c0a7814b14c2298c52e8a5100ba293a0c7ca71031e29b20ccc183030205545768aef15b62b740cb8ad315822acc54f8a97130e2a620cbcadd15b62b144c78ac683230644526812b149d06460a58a50831f149c4a84183956e04cc55c418182aa059c55141558302060c0aa814f029629cc53a8a6d14c2298c52e8a5100b6293a0c1c165150506060b18a9082cf059c0b2815f1509059e0b18a9282cb29ec0018a7c82c72a240968a8a82bf05140aa8a76828b05340a28a66829b054c0a68a5682a7056c0a98a4882b7056c0af8df71bea288a0afc00b1461056e0a08a3e82ab05140a78a64828b05340a28a54829b054c0a68a4682a7054c0aa8df51be628820aac00b145d054e0a08a3c829f05140a58a52828b05340a28a44829b05340a78df31be2287a0a7c00b145905360a08a3a82970514521814b029a37bc6f68a1a829b002c514414b828228da0a2c145029637c46f78a1c8297002c5154145947205064a58a348017251c51340098012277c005413f80122774005413d8012276c005413b8012276400541378012273c0054007801226ec0054005800a25ec0034135800a25e40034133800a25dc0034003800a25d40034001800225cc0014131800225c4001412d800225bc001412b800225b40014129929a25244b341279296251c4b24125929225344b14123928e252c4b041219272002a08fc91f00150476429800a82271c2400341078e0a001a081c701000d03e637f800681ef1bec00340f58df2001a079c6f7000d03c6364800281df1b1c00140e38d82000a070c6bf000503662d3800681af169400340c98b42001a063c59f000d03162cd80068183166400340bd8ad6000a05dc5690005029e2b380028137133c0034097899a001a049c4cb000d02462648006811f131c003408d898a001a045c4c3000d02262608006810f12fc00340858912000a041c485000d0206241800680ff1204003407d88fe001a03ac47d000d01ce23d800680d311e4003406788ee001a031c475000d0186239800680bf1114001405d8882000a02dc43f00050166003843b0009015e00384390009015600384370009014e00384350009014600384330009013e001843100010136001842b0001012e0018427000101262108008808f100c00440458606002201fc253000900ee1288004806b08b4000403381e20012018c093000900be04880048057023c0024029811a0012013c08b0009009604480048047021c00240218106001200fc059000100760028021000d006e002801f000d0066002801d000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xd6c0dc81db039205940b18b3086b706445b6434983222daa0d5cdd5035509566e38254865f36e4197433d9b6e0cba19dcdb306b504ee6c7813a8667363409d41e59b1607920f0cd2703c1077669281dc826f348c09b83331a6104de09b8d3e83ab312c0ea41d39892074a0e0cc47038106fe62181be82bf30440af41b5981e06d20cecc0d033906666048198866f2f1419acbaf06632e84196cb8b039b2ddc0dec10d16c506ce584818e821b0cac08681cd037a2ca458381b2821b04345aa432b95ea079e5648ade828b29740a241ad94b605120d5c1e7035606b46f041ab835637a20f3c1e7065606b46ef432b8356379a09dc13b1b460cc46cc413b827636b20f2c1e51b420cc46cb41e5827636aa0f0c1e1066634d20f0c1371a8507760ee83331a65077609b8d4083ab07540ee832d18b1077619b8c6683ab0cd463a41d383a607541968c5683ab0cdc63241d3866a31ca0e0c1c103a60cb462a41d3866e318a0e0c33518e106fe0df81c1065a314a0e0c33718c106fe19a8c6e82bf057c0df8349183d06fe19d8c2c836b07940da8349183906d619d8c2a833b07840ce83491835067619d8c28833307740cc83491831066619d8c26832306440ea8165165a07020c8c10d16b1063e0c781d3037e06d4595418f821a2d5a0a2c19d065605140cc8191031e0cf21e5cd9b119a3672065c131022203940654065825a01ac032428d92be0f7c146429782620a5a087c131021e039c06542c3929e137c1614167800a059a10fc21f12bd06be0d7895c83e7253c28889eb041907be4ac81ef135207ca128c95f07a227341e6413384a2254a04ac13301290f261e8895e878f0f4c4af43c58c46255a1e1c61f12ad0f063108956877b18744ab4007800e1af21ddc5cb12a50a8e151895a876f0004366413d827a248a1dac0050e150ece09f841c816b02d44a743af8a1e253a1d6c50d129d0e96288894e874719e44ac43a18cea25621cdc7d312b50e563e7895a8467000411943918fa2256a1c7c13101950a96152895a854f0a9c4ad42ab8556256a09ac1350b550e360968064816302c44a740b38166253a05bc0b7129d00b6095802c829305244aa438b871625721c2c38512b90e1e1c3895c871304c42b94229800e08a21c1c38d12b90e062e3895286ff17044a9437d8b92254a1bdc5c312a50026004894086eb19ec4ac43738796257a0fac1f512b10dc629a895086df04b4248436d8a7225421b5c52f12a10d9e298895086cb19f44ac41b78cee25620d4c67312b1010e021845f12a505960db81a9161a2c3c02e816503522c345818b050a8a25420b2c94f15e22bdc570816501432b140508ac683532bc40d4426d99de0ae4678412f825e254a133c26704da048a1b1c5db04210d86189812286bb25741c589c707110cf619e8a6e835306a457d432f865e37021adc32f1b7d05160a28a9a86570cac55541a78346266c0d34289993e0a24650435997ae18c45ec435592ba0e64466830707150d3e67787f119e10d363a48747118611744a98043129d0d2660a815b18250d165f28be717ae2f645e589b917850d0e64f877f19410cfe30d8956863f0b444c682da85fb13bc339421d88ce254210cc3ab035d07c6113831f025106be1c589c10705066e3f687e912d5065e3cb8183843a257a0c0c3b102020e3a0adc15b0d5a25420adc9590432255c358895082ab0bf44a88153896e14ba0a6c1f112bd052e08481ee828304ac22540a98f3a1e64092400b82960cfc0a0814d02c62ccc0a9819b02b6002c0aa818103062c4c58a8197035e2b1c5628b0516062a5c54c80a909f2253a0d7ca9f156606bc5638b051552146c4a841af95822abc55f8ad515d22bc457e415b82b62b3c0d7805d15c9066e0d7805d03362ba457f800b16290cfe0868b5c82972dc45b7833f16be052c5b0433f82c62cbc0e481db037304345ad416383720cfc0d48aff02c6066c575433f962206a45788afa8353058c5738ae5032e05960a78aca82c7053c0ad8ad0829f06a419f834302c6059419e814e8687051454e433f86562ab219ec95114d6119c536433b9842001c611433798b6001462e433598d21c4c635433392a234a44268d2a866336441648d92865f257c6de83e31b7506b66ed813f1bb906ae6f180091bc9066e0ad8ad5035a0cac0c08ab082b706ac0ad81450335056e1958aae828b2a5c0ad894f00f22a62086cb51021a2d440a289590b622d4a086c95316a604344ae432d989a1bd4627432b954e0a0c554432996062c142b0855b02510c9e64c8cab195a327c6508c931392322a191c4550b950c7e36d8748863b18b43158226860b0c04320824a86071f2c4ad43018c86191c11342ff879e257a17ac5c512a5045e08b85b112b10b7e4a8853305be0bc629f812882df05b40b7812285df1bcc3f242eb8a2a253a170c3250646048a16fc9510a66022429742dd8f9a256a089c7e502261f6a0e3c1c7024d0b6603b80b285ab35dc4568d78834306844c181a485930e6c4ae42c592ba0e2c4e283848587126428742c18bb217544b542bd8bf217dc38a8124857320043fd8128856f089c3a142b5971a2e8a0e5cbd703962f62159c4ab0c410ac64f38538855f1f944f887de855b257418d83a905210aa63ea895a84eb0c2413a42a192ba0c6c1d5829083df07bc4ac429f9136) (ReplayFast.packedGroup 6 0xf2c24742f785ee100209bc2f7026d06b60d683488333133c0cc41c1899e07020a2c1ad028a0cac5fc41d3899e074a1f1c4cf07c506460d6819082cb06b40b2410d828a06b40864163835a058a1adc1ad028a0d6a0f3c1ad028a079a197c145035a0cba22ec145035a0cac5f941b3835a05140d9405d835a051402e41cd835a05140e68bcc879f002c1e7433387960cca09dc3cb02750cf61e5833c83cb0f2c0f2440588ba1012201c45d0805077617b81dc83c30bdc68b81e08a7311746a7453788ba3542123c4df09c604920fbc6e3048e256a074c0e9071d07d64ac81f5132207da29ac1cb17c914ce3248645025113a64668290816f02dc4be80b4872b1bbc2744391872a281c1c841518756039c0a3403b8076049a0a4c14913560542298c95d07620464148452f895e1f7a296cb050a8a2c0a050cac5158e028426e894e8a571a6c1bd4529828a06b45ba81b28a4320f440e42898512324c63b8c7e89ff0ef44ff833e879b1c34388812483df027c0ff841303dd002e0d683cd09fe2dcc2688521001513fe0c8800a89a305745af445d92ba351418a8d46835b2c9406e8b26828b051427f894f08ba06b2267c4cf09a2256a17bcd1b1a320bdc292c837129d14860b28162890b12144ad403792a600dc1cc812f81b604ba243c09f094903d608380f50fb9040e243895681e7040c07987e48a3b00dc016451b8af60dea1b5c37100c60daa16fc9510252118c16f451792a214f4255837081031d0c07c874080fb020403e83ac8a2b1bbc092451392ba0424288c39907091276113849d0251132611384c88a1f089c09486dd0e91131e263874889ab1df426a450d87fe0f52284c4b70fb514166b8841b091e140e6bf8d8104b2359c6b54169970e05a45c4431d97ae18e45ec42b396ea0cb20c7cccf19c633e20a7c957044e0c74159405d829e01740c744ff835a010c0a244fd98fe324a27dcb870ba62e220aecb8702ba2e2227cc211055e1f8437584ad025113de3f784ad0fc113d66ad8d6a89e72eb45da44ed97ae18f45ec435781b60d5a062c3c1018a0cfa049c2a901260b72274c6d1076d05de0ba81770245136e3b78a0b0ee1135e231876e89ab1164463848889a7331c66744d1987a091c61f42f79a320bdc68d44cf987a1b8c61f408d8fca02343ed44cd8dc221f2265cbd70c8a2f6225fc629097d132609481f10db6131e4f2874688db255c315846c817f2c1458180bf0186049a262c1290422130e37387e68983045c4a944bf8c5e25aa25ecce719f911de4ae826908ed12ee1d48382849b093411944b9844e04a43738774895312bc23a44a585ce0b4a24ec6dd0e8901d61bd807506f9124e6af84919ade35fa247c33303ca095419d81b904ee076a1b3c06901020d9a246c62d02510b5e16b89c305a5122e5da8bca887710ec4ae44898e86281c3a2447992ba0eac23c409b92a212dc3f080f701360dc2243c62d095e0f0223ac21102521b9c3f242eb929e115c3a18475010227a4175408388b21d0c04182f4850f1d0403e87488403256c100821109420a1a242c21102521b6c1cd448392ba0424162c95d07320b12240c9510a7a12b41b8447f87ca0dca0c0c399030111f64ad86e112320b7223bc47712b911ee4a7883108b6253c251869b075d11e64ae8115052111de08a83b1052111d6040807d074910fe21f895688e7026404e812288e323341d8876a88df06240c3842a88db16341e2446b835227f41d1446982fe05f421544678876255222fc105024507e610b81f888ab0a844aa444f8b5e16b4092444b88a60502185c30d0616048a16cc03705b1112606780fb071d022e045809706e10a5e2d6829684e7255c2c68272888f04a411386e90ee9111642c885b0249110e08a810112a61a1c08b836488830e5c21d443f895618b41e0443d915222ac094407b80f6253a01cc261013a00e221dc38513560e0a1b0c31106c10b664a7820705b103fe01b809d01fe00b213ac27512bd10e64af83e502fe0bfa21bc6a712ad10d60c48187024510ce11d8232886303941c7442f80ee0a8a01cc039023200b2216c4e706dd0bde17b883312b510ae1378271024510a637683b6884f256c41082dc884b332c6724423994a32e2210cc7b191d06fe63d8c94833306640df441f97ba2fca20ecbdd17f10d6e0e68bc6866f2ec45e3433597622f320d9c1b3174504360868b7e86632d945bf432f821a2de2196cb6516f10cae0f3833717bd079e0e68335179107360e68331176507360d9832d174906f600086ef0eea1cac36641b3836607345c741b3821a06f45bd410d836604345b3413f8d3a04fc41788c5122e24ea0a7c14f06b5063e0a78af7031e0cac58541b3829e06cc0f38af8827704ec197433d82760cf2199c3330679106e6ba8d84881b35cc6c244099aea360a203cd731b0510166a98d648807354c6b144019a2a07821fecced1a050fee6758d0287f333b468043f599d634021f8ccc119b10fae64d8cae87d3327465743e7993a32c21f1c1d5190d057e5ff815e87b330040af43d797aa2fa21e9cbd317d10f465ea8bea879f2eac5de400b80162e6a1e6c00b17310d6e57b81b2829f0d6c0a78acc86b72b2457141ab9ba606aa0edcdd1035507266e98dd6837337446eb416382c62e0a0c8c1631701002e0b1800b170905960c88b6882c7))) (q (ReplayFast.packedGroup 6 0x1cc110436f896a0dba214c6d7085111f6251847c8b9714a44ab4177814a05da2e0c17d0b811726425800880ab015402c829e8b8f014c02b829e8b8b1b5c37783b686db016402b82f106da279c28b41d797ae075c5ec429f887a228414f86e90b87163409445c1819e0e3a2dfc58d053d11fe4af828f08fd16f6244845703e116c62d881288b7722cc45c896a8b4b1dc44f387748b431e0409445298de6211c19dc4b7012909de19d82768693370c1a4415f8b4a370c0af40a18b420284294432b9b860caa211c5a50845051605085a102890fc62d283f085031694140410d814204321adc0a10b420d6a0f3c0a10b42079a197c0a1065d117605085a108b906ce05085a103650176050805c856b168415a41cd8b4202840e643cf8b420f3a005c5a100162eac5df42559b86095213bcdc304ed16e62d28cbc8b6f16845d445b58b422e9a2d9c5a5197d11f6418847c8b631ba422389e70ee10ac64a886a705e20ac41b84305908e118c25c40f9908e11943b5407d80fa084409480f9073508b6182822d049516ae4af83c7136e0dca246c62b09190346068838e8903036c1f0835085bf254426c884709020b7a2d4c1cb1781169e5f18bad066d107620e819c8b0b1b842c24497892e322a2d2ccb30b4a32cc3cb8cb48b4b256c1498cb4868b2f441a2420d8442278c10641d989b225420e8c63103a2255a0ebc1d903ae049a218c0d10861168e4ad86db060516865ce8173173d167e4ae839f087514d64ab8bc3179e14d20bdc95f07be0a3c1b9417382f625642fe817312ad09f64af840f051e09f20d3c1c5034d117e2a68d6e8217042c22f441f883e06620e7cbd7039e2f622b2cbad03962ed42b2459d861e0f841ab459b85920e1a2ccc95d061e103c220459781a6032a2cac825106e0b6a282c505014302844a84551976e2f2c2a84593894e325a181c95b1062128c181459187be0c3c13e89b7078d071e1d081c686af0e641ab45898bd617b4092448392ba0c3c20884828b0b256c41082a88aff1c7439083ae8af3044408c8212820b042c08282128807257c18d8562841725640fe895902f2052a0dac19d17c22fda09ac633026905ae0b581f4833b082c0ce415f84160e945e8815f17ca0f8c5fd83eb036a0a0425383f5192e008c6558407197e100c1954199841606622bbc20b03690f6610583d88837082c0af43499ace07546b783490836356c1958d5505aa35fa15ec717057915d60fe81f88ae70b241cc80810ae3116c4a9456f84d215b61d8829489e72f941a2835909e515ae11381f108b2122218ac31512b915765c385db1711155e64f8785194115460e58be08a97225c50b889886f335dc6bc88bd06f111de4ae8477134e0ab21bec3bb13ca0df206ec0dd06a115064aa8217022a03aa29bc94f0abe115c1d6451b8aae1574145420b980a082c601416382c62dd45be43799aee0de46bc44f1881e133e14784a480ff01fc09444bb8a9615440944499896e0daa0f5c94f024611cc0f54477863612ea202c4e709d604921b7c49906dd02563ed8a110fb900a6424883d05b5009642389508043009401480210129100e6698d7f19ce35bc67e83a10a9902a636880a9076d07e60b581f887af084409486eb0fc90f464ae841708ed0e961eb83d117ae2f645e78bc313722f02047c3a5011e0eba087c0d3021d04ae28e8953025600b409280430a350bde17b840483c3078420241c183c2100a0cec19d038106460c88b9482c7058c5cb44058a6e10120eac5371ac1074e0e984cf03aa322226ec1d31909129e0e98c8283bb344c0ee436381460d8a107c4dd12a1082e1058953041e1a7c4a7442f89e225421f7c95b07de10ba1cac70d07290546088815088ab045c22a446788ce2572216c5ed093610b2220c95d04c211021bcc3790a810e461c8895a829305244aa44958bce1254253836e88d711ac4ac43898bd615ec2d68388866306b419844ff89fe255a2b4c95f05c20dca2a9c47b12a514e622b874684670b8411944e1872e0e121d0cd1103b90d8e0528122862f15fc1c44137862e0c64091402385ee100a00ec01d069e256a010c0210046068a018ccf9005714e46868136805300a401881a2804b009401581a285772e1c5c484fb06c502fe2fc85f70249007667782bb19e1006e00e801b017e253c2968950836f06dc50183a0892f327c4e48ca0834b138424b85e70aa502de05b894e804f067c01381a48acf255c5e083590acb2f2c5f0452b92a6116c2954493814610aa0e3c1e50a6e124a0accd7f03c904e601e8159027107160e281c685b3253c173894f013a0b622b1c95f07fe05c4128455b92ae0dac062809a8aab1e943d481248aa71ea425a836e868b2f9c1a28bc1179513b621e889e863b0c7427681288a672f5c2998bd88a830ddc09388bb0a81153e6bf8d111ade07742a6c5371abd109e03b8079084d152641e87da8a8f256c15589850549150e353833e80f71a2425183ae80f301e403d4541800604a2286c6f1076d10e60678207033d0a1e41e82ee8473253c22d8238820f1d24143810702510bc629e82f08067067c01981a284fb257c1ef827c8793257c1e4832508720b821e4c95f07ca0f241e3817d03d110e60f484388a0b2bc402e448f87c21432225c1fb0949100627585af08ca112a1e5c3e505450d261e585048657) (q (ReplayFast.packedGroup 6 0xaf63f4821108b20af21c6c8490ab5072608a81c908850a0e141838c8473253c2518238878713bc1e1436d85920e0a100c20104220db21e1c5e30d4e110a1dec2030bb90d9e08c84a0833717440cd4035806a2542160cd8703c90af616082f480e30ef41e18a0312ad01960bf8064806b103c1d88071129e099c01a830f04d20a6c289426787c20c3c26c868d081e16ac1b9895704ce1a9c15e42d7896e084437587e6857b041c08b8290820f05cc0bc836480e309a4207830f00e20a6c14c851280e30f84187810704d2103c18f85ab06e621244ab81730d4e12dc06283c1012a114437586f100e1022e3f0855b018a10bc10882d708b20d9c176873e80e310141b5808b025100860388020820f0c3c207826909de07dc1d8878f107e158c35384b707c2166441083d105220e0c15e85790592205c2d5837309ee1f840b980c5020d158e20782690762255c148857907c216aa15ec46b057a2072133c17d02fe099a21bc17302e210dc23542b386620acc2da41538d4e054a2a8c11102fa039c2ea4545822e0a42289c3b10a620a44250c1110245124e5f08576883310644ae44518c36255a223c4a70c31108e4a784e308a102e62a280b888431c3c4ab85e3088d0c0e5088302873f32ac1f8435b83320d6c1ac841e86eb1b84240432785920e7c188c6e10e810b1618782c4842f322c1a185da839327e41ba41bf87c205e41b9412f840e04ba0d5c26f06220e120b5c1c9035500ae4a9802b061e0e6424040fd87e616aa067c713070900ae4ae830f12ba25541d583b1042e341446685630942254c0ae8171019e04040b581cb0b3e31dc6c3802b17da03f4249851280570d3c66d834319162d840b281630016254457885290aa201745e18bad0be60cc419b83d3177217d420f82550a6a159421083eb0bf616f421184a718fe0c9c0df83f10bee33441fa802a853f171c14f822709b601843a345518de6211c216824508c611942228395024a162c10887e1095a1542250c56312ba12844aa4551844e0672250c95707560ec44a98101119a106c076858d0b1e170425086f30e2610ac312812d024a14bc1138551033912861cc843a8553246425085d88127024c08382a8888f2104353843f06c7089c22384630455077667c81dc830b25641b18184842f25744aa85630c560c3c4a98101042d167e130859e842f0e641f08385058e16aa0b5c959042e05aa315c9570a522542067c0cf0195184626e8c96801324bc4218008893f127c308462590b20a120c4c189043d188e36b850c8c43178c246861283b70fcc1b941b98372076a2b3c5670b7911464a7883108a201ea131c47f13aa098a30fc05d0659186664b85fd995616da2fcc2130305098e14782628b67010417480b28ac7103c4ae441b8de6152a19acbad176a0cd42fe43e399d233f20dfc1bf068616e21cdc30907c2158a0cccbad03ce107c2d4819886df0f942b1436d93da0e6a186c7ef0fc505d626f836e81530db44a8404f8e2a013c054410f861a05d408741d38836074a1ecc3d907c5095620d83e2839309540e441b984aa06e21f8c5b307e117de2d98cd48b6f16cc6694191832216da0b1c1630b6d15de5fe85768b6b2e4c2da407d80fa256a2e2c61912bd169e2fc895885fb0bf44ac459190b21712214c791085115ce2c8895e8adf0e5c2b943198ade257207dc31901f50c0642d830088fb11f44ad420d841a253a200c711080105460a88954852f17dc42d858f052d0d261a485a68bd30fe40118ccf19d233f421285e8822735dc6bc88bd022518764108520827b066c32188b70279186e2c78542833f05fc035819e8c030a3c17382d68b7716ec6bc454392ae12dc2a1438d80f20e322c5c8ab0b16227a2bac3e106e5154623084da88bb254435382de805736c401540fd81fa15d20ccc45d033104de14d8213026e03ea1a4c6010aa100ae6748cfd074207841a4802b19f2182e66d8ce2833b084421e860b025105160a2819c80f701ec4a7461987be07a42d545e592ae163c2f283c28c2f0f8409b83728be333f42f8416b92b207f40b5451792a212dc28b837106d610f444f88a10b1a1bac178461580be049206cc0d91131115e20384568c231fbc1cd460f856a0cd2306cce319fa17a2028c05700a1182e37586df076918063008be08c132bcc02e460787e60f7c16e46058db61ddc3a34603887e11b4094460186b22f0a0c3c8a90dd2228207dc0fb030d063e0c7802a85fb1a9c17e45a183aa35ba180c5e50601155e64f8ca10aae1682039c073075d17ce5b0895312aa2dd40ae85f28bff324c2dc45fd8b4e072c5f045fb97f615da2fcc5e30d120e8a2facb910b6916e665485b88be70cb415a422982fa05fc0914215842a08a2218c831086117a61d08cf90bd117c61d084908bdf0ad45db45e980560d22255c2b5066d0db6255836c863b32a42dc8cce83af075c002831c8b4f2edc2d345e7800a0ca22d3cbc10ace2f2c2d345e199c600c22decbf703391246203854d08af12441954431844e16f218bc4570e850c062c78316830f061c218422d860208b22efc917122a25aa2eec125085b12cc21645db8842108a142c6d10a1901460288211095a0a122ecc7ef0721175e4af828f0b2107465eb81d117b11756069838e8b9b0bc40f9452f8fde14ba1b7c5f906dd088645d83b480e7) (ReplayFast.packedGroup 6 0x9bc1b3830705ca170c1138489045608742158a0d112a054409883ed096a049412d846312a10fb64ad815b138e089419f85728703255c2eb429382b6255c25a833e81e70a4c07942e58e2609a411386f30ee9009e01383808413223c445877483e7221c442877480770fb410482e5007501364ae840f0859012e4a9804d0096230c22981f28a930a741b9437587320dd217fc8cb0d5624bc2e442f392b60bfc015426585e609920f7c1ef12b10bfe0fb82dc847f0bfc4eb823e84ff087413f824486eb0c3c1ba43e98de615221c6c2e707190f9e1f383e9092e325a289cbe50a262f3a196c505065914ee25b88470a75177613782710451176e389848e862f089c18b850e8bb311442aa412196fa17d208fc5fb02f22fb208ec121023a047c4b5422f800e08ba2eacbcf17c9174e64583430bfd146625185188ba310f4450447788c611da2b6c3f306e506ee07681bb0a850ea6369850c846308c44a9406980d21dd204dc9510d4e12dc04d40c592ba0ea406242ad92ba09a415640f7896e20fc07b40c584d20a42061c9570d4e12dc06240b1818602c207cc0f9088911262fc895e81cb0394224426592b601dc1f2826489c308744668146898323341c5437b92a6113c46185870a550cd600d84fb0bce0582036c9530b5a01b2118c45b06f5066e3cb857481d308c40cd40a7929e254c346845b066a20c41eb823d0db6113c05340d789c22572069c0d301d1031e06380d70c2509761c184c10521074612e856c8007074400145cd860e0d72013c9fd06fd0056069801504520f8401345b192a2211c0a9453392ba045418c41cf929e11ec34d84a313e60eb2001c3590a66255c00181cf024d12be25787ef0fcd053e21f846d029e16c22e3c95708421a9c23641a1896e06821b8c951096e20fc35384ef06e107be0bc81ee830705cc0c145c3859223341c545bb8206089a25cc1030971135e504874685db0e6417644778efa08aa230c3250425048e18a843a81a3048c1b080d0889b1df426b431190420c421a4c95d04d211da0a0c44d08c20502195cccf19d20ff4011840706920caa2d9c5810ba60eea2d4c51b08f107ce4a9844f06f501fe0f9808f00fd167e4ae83ab06360e2a1bac1f706e9165e01a895286170c2c2ea45858af20a82286c50d0e9115d62ba895e8aa3116c3468518891f089c115427b909209ec122419183222e1c0b1816516c22d7c4d68b8880eb01d44a9402f805e253a053c0a712a50806100895a836705c4247414583660512041c08312a5022e045895286770cec4af44a18c2e257a0e2c85903890dae1b5895c81771e3c05d415382a62542190c3210aa106260c4895e84c7098c4af449f893e256a154c2a912b510b62cf895c86df0dbc4af42858f220a1215ec2bd12b50c4e18984a0836f06dc4ac439b8736257a0bac79502e9013e3ca842c8033013402740178032005c0b04577808602ca1c1c95d0522269c1c1426584ca256a2b2c3670541158e38982d08ab7257c114847e8a8b0c3c0c040bd817a1852205c84712a10ece080895284cb08dc15140b788560992036c9530af614aa01dc40b076500be4ad82e700da151405b82a7005e00ea2a2c95b05ce01b4151450d93c61d121a9c23b06a513fe4ae8397061e10ea119c2330245002635388cb001113ce4ab84bf0bc60f021a4cd7f1ade15341d0860b19fd0b461648384845f1fdc3ff896a838b1b4c2864145828a16f20d0c83f045d03564ab86a709fd008610381c5004203540d0420f976a14d45e884f2839b0b4418f820f129d051628281ad16fa17d45db81cd069205120d5c95d02020e640d543a792be0f8418483728727257408083a707260e1a29cc3cd085114963be853888f316ec6bb441d8b86189a19ac94f10620b0a087c95d060e105c087842b08f105be1b0816e85db257418383ab0715085e63b821682d30bb42924161970e2e244aa816902c104be0978952806f254c1038036856b1bcc04a41e78de6211c3b541458a0a06b45be85f5065a0ad419a8bad03ce05142d4841c886f230c188403584d200d21d6c94f1062116c1d640bb8e1e187201ac03512bd022e418845b01761b4404540bb89be1a34227824701760dea045c0f10e8100d601a840f063100d62078579006a0c3c0b983e106e500d61d8840f052a00d4207895107c20c3c2bc854506e616ac000808b086d151618781190af20cea04dc83f013514c64a782070b65144e0b88bc089d70a041fa436b80260054275409b86d6026a275c3250a2510de0bc8436871b11cc16942bd8f1e244c3f68584849b2164311403592be0c3c01a40758fda0af201ac07504d210641d8829112a215e42988811006a093419dc2290ae90936134824d0676255c1f085aa80eb2544187859900e9099e4ab80bf0a85029e4a784d90d1a09ac2ad4075876209a420c8075129e099c14c829b0a2501d6134841903020ec41b685630a8a0f8403a82990536144a045c451080901d61348419063e16ac1b9884912ae05cc2a186a7096e03141c6808b0fc2139c275864f0da2084409280a700e9158e14e8269083200d41d8826707c2253c2d58373063e255c0bf8849096e025412685128ab7253c34685cc804307140108126894305b42cb416f824605bc2cb43d79062116c12b4035806a257a0b0c161024d0f4627d855d07ad)))) (q (q (ReplayFast.packedGroup 6 0x256a0c8c269081e15120afc59912bd007e4af801f081e257200fc95f02be007c4ae830f020214440d58271026e0cea0afc9570d4e25420a4c2690a69031e0fb82430a19007e4a9845b0466256c00f86570a32148c4a8401f8466256c41889530d12257c00f80670a820b9426f857b0b32091c1e68524803f08cc4ad830312ba257c1878db11aaa0d3c662801f19162dd45788b5f0c3e0d0c66d835116fa124c0ad821d0776139432f8d0517da0ecc18784a312a6116c5ba819100161a2402b84cb09f609ac15180c70516361c2cc85ef0592052463b843b02be11a46b3836904090ece1d9813100da0b2421d826f04e2084c19d43bb8466256c4a9845b0a32148c4a843b389c6256c418824704061b4410040c792a6160406383ba846708cc4af436b8b720fb2151c5b312a509e641687790e85092641b82e704bd08ce147895d0ae6255c3538950803f257c3ae875312a6257401a836b12b60a3c1d8826908b60c64187859907be04641b687430a1a20dc124859503ee09e4151801f04650606134818085131844144437798fe0eca001cd67198a355466d85930bfa339c67e851b074216e42a68c9308ae31fc6bb8d79036a0ddc45d8002866b17bc19a837c8adf11941de44978bde183a1adc0fb0b890186033806106fd0ca66b38cc71916324c2dc832b0bd235dc6bc8217117a22ec194835a87670ecc24b4519906214622afcbed0795149636880f28657331c195432380ce254c227832281bb09ac12f40838106019c29282c905ca07dc06e41f583ea254a10cc95d063608620fac58703e914464ae830f0a21150603180610a31146e4ad8cc5069e333c3064479881e175a23ac47512b50fbe28d828b0abe11e2144c5fd05120fba1e5c1cb03690aae03b83ca80f30aac2a382a5129e01e441b8689075d0586187895e8037006c0b04539862e2eb4107453592ba0ec41c1436b92ba09a41b545198d121462299c3df0b5514c608081388a430c8421585648a0b10bc16940cb801e10d406542b7908e142212fc25f056d12061cc848089bb254441f84ef09331a9c24c411b8236255226bc40f03d9133604c844a892f17f41f78497192510e621c895283eb254c461823083db257421582a082ef25640fa817703d912ce4ae84170a650cc619885b516ea0cb2253c95115e214b419744938bea134402e43f189561344050430d895a0c320a6c8c3099903e62218290812b02544ae888f11160534389826912a212cc07c414d92ba257c207831507e2255c1ff8955058a05321f8c095096e25421b7c3810a6902564ae895f081e2544447831507e20dbc4ad8951111e211c04a43f192b2257c0bc847f108e0fc223ec84701290dbe4a88891062a098c1b781730a85114e3d483e8887f2f0425541359156173c09a443988b620943a1442d9796124a214c5390249017602e85b516ea187a20fc30312b507ee1be85ef03f62d7a181c6e112320c0c23e43f1812a256a0e9c33707020e9429a81d2821b0d4408643ef995a16da1f6ccad0bed0f9e65683f0876f32ac2fb43b589ba0f9a1d9c4dd19310e5e25383e6871f2f8c2de419183222eea005c1910015058e0b18bb88703058c5dd433782c6002a050c0a1066d0df60508bb68663141419841ad8a0a06b202ec05d06610d9e46183668393046c0e4420990920822162c9cd0b09042e1cb810a819b0444066426584ca25720f9c1f312b905b6162895c81a705b406941d183a225720d9c309036509fe466827e847f08fc4af40e582da039200ac00f002909ee466827a849b1e4412643678b0e10f4370891910f9071638a87a503890d56387852083a717ec0e9435180ba06b219fc9571786072c2ea431792ae2f041ac85d4804f009c4a9430b806a0eca172c37d12a5092e125896b11921dd2159c8cd04ca25520c0c1810b2d0a4e274836712a9086e03b83e502fa10e2048c2610435021e04380910781095e11384d7062d042e16483990ae2095a068c10b01a1037e01f8350800f1a5400340cd819a037c192838e84cb0e64080835c81df216421480ef072901a6034876a84bf253c22d808e8447255c2f186a7087d07ee0ae895483e70eac2e641d784ca256a00bc41f002e15740eb4189929e01ac29841698c120aca079c8310a49039e438850c80df2544037871304d2089c0f9822b08c60d8c0948a0d0db608441da406f860e271c4ad806f02e605ea037c0e7002609c44ad81fb060e1c4c134822712aa08ac10e89c700de039c009827112b607ec4e381890e2609a40b488950a862542037c959022a15044ab895108c60d8c0948a0d098201bc11182e701e5088e12f82b9041312dc3ee4169844e1bcc3ba40f382d215bc4a740e78e2609a4113822b01ce11944a840e792aa10ac073826f06ce09c40798173061503ce17289c70e2609a4130895504de0d9c1aa8953060e170c506822703e603cc1118129076a084413482e5141a0984113871303e603cc4e3895504de0d9c1aa8953060e170c1118129076a08ac10e842b112a054409882090526256c4e385d68527056c19f8293024a1f641db40f385ca271c389826904c22554137836706aa254c18382270456170c0fb83810e6a116c03081f1129e04a44ad82e701e60fba1c0c261138e1c4c4aa826f06ce0c1c17285c3044e12244ad838104c2271c389826912aa) (q (ReplayFast.packedGroup 6 0xd74067815080df255c4a8806113ce119400486a712ba05cc4a784b7018204042218953085e139c1118273012a01bc267895a818325740308469054100264a8846300c205cc4a8895d12ae0f0c10e8009076212dc06a80ed028e077c3538451107e13bc30186eb018225744ab83c303a1030636e82950e26142406080f500be016c07081a8801325444f3846508c6255c353806102e60024111870f096e1764071846d060a0f0430184c3125223243f984be826f1d543ad85d082470a344ae4095812a0a5c21440fb8702144c08f40f9818612e207bc3a11b62124202ac055091a1a9c2f1822307821744258851481cf12644a840c18aaa12dc0d080f70182123420e406192ba0184231895080c3039c07c812300c2039c07d8101061e0e6415980cf12a203bc379846513ce013c2b784450b160d8c256847c82470c3c23c8123009e2542091c9530b0e1a1c025844506ce066c15440fb806a06444a940f981ce03bc4a889570bc611442b740eb896a114a060c5550181039e4ad827c81c70bfc27789570bb21a9c25b83550b8e208c40f88c909e5032e164859e80c3038c07380eb12a61a1c461858700c203e407580e312a6161c46186870096018407389190196025421485ad060103e64ab895d0636065c154809506cd03ce1d38321053610ac16240eb92ba0c6c1d5826481cf257418d817a81c7257418d895b02f5036621786008197126c06587eb0c41032e24d87950721000e065800281a703cc3688246819713644a8400381c6000c01280d9106215044ae80eb004a257418d83ab0006032c0b9846f01f1032e01283ff12ba0c6c069818304a20a6c14c857909ae167c1a080ca81a700944ae831b0006110c150827101a6039a075c9570bc6110c23681030542167c38982c903e1039e10981b281b3257406c821902e6178c2bc821f12ad038e07184d912a1038e071800312ae178c081846d004a257422182a100de279c4a840e392b600941ff828f04e90386404874681b325742218218804b009426c8950818f25741858318804b000c0638957004a10642d3895f08222572012c0c712ae178c01288310a82000c236810312be25742218831044e067409486db12ba042c10886eb0442166418780cf099216744a940c792ba031c4af802512a2013c4f3846512ba20c4251830f01b217ac2c48203079a1b4414286070216048c2d58271056a04dc28f855112a503664ae830f0006110c06c802512a2279c41884a30aa2147c15a40d992a6144405b846f053615d2063c40f12bd030624a812480c7046c08081f4804b257c012840f12b900964af86f3000600942f680c708da255c08182270182137c25a82b102ce1fec36e895113ce256c147895d08860f7c187827d00c6166406c8775019e0d1c0ca82a481b31d6c2e1850c818f256c4ae85d68183257c6aa8343004a17b4663895b000603044ab8bc108da0d640d28b751a0a040c6d8800b07a6257413e80631916361c2cc8c7712a22bc42318351018e2df424940c784da336c1c0851307b2047c1f58593050217f41fa8ce70046056a031c00300c503064ad895d08f102de07d842b0a21018e0af895c804b257c4ad806312ba000c344830f010602dc42c885b088a175c123805f004a0d9205bc00312ba0c3c04185990de602dc2eb8103044e0304461886912a60acc45040c192ba030408082b30732228406780e681831a244a981f5022e0dec0b083a8816f257418780830bae11b2041c17302f5018e4ad806302e609f44ae406380c6257a03cc4bf0789019e06080d880c7000c4ad895d02be361c0758d0519b60a3c1ef830f0b32018c2d5827d08da040c033810108d21442033c22712b60f7c187828f0b56255c1ac8bc109b22bcc1a8833707a609f46d88c770686322c6aa8cc70d12254c5af845b00ba0e0418b811f07b20e5c2c982810bfa339c1fe802302b62dd40e98067085e0c3c336818d031602dc041406797da072456d85010106131c3a1840b022e113c07180e10b8606f2031c59912ba0c3c001895b02be1a24221806312b6257423c406388da040c012836500c606ac28882710ab5018e4ab830f12b60f7c147895302c2116c2278205044e1bcc4ad8689119623243b185c3018e14343a1825b04f201e4070883500c6019c25f822f0fc90816182895083a7254c344870d079a15ec19141c98c3e01746638c8b18ee255c1ac8bc100160f4c12a83eb050235546b383350ace31fc1bb8c930b720cac14583790aba00741944025800611b40af810308860c3c01283990566033c1828950804b000c1138443061e1bcc0b0827d031a062c2158295004a05420b0c3cd0ac601b20afc1d908860c620adcd6704da0a2c2f840eb92b603ac4af85e312ae11e44ae4151919a0ec43ba40eb92b6000c34486f30e1e20f44af895d0b3207240b084790632040c23682270eea0acc2e18438803f0c3c1ad4003843a056c00f81730bc6255c4ae800302a203ac08c895f0636103c2244003803e19545f68af106a22dd45be84930bc60dbc2fd81d30466194c5b0861f12ae2f0c4a9815d0bde2f2c2af83b50ca2081405d8d05069e336c4ae895f081e0d0c6d8817304fa057c0c88cc5060631dc64582811aaa0fd40118d87000508ce00f8651040a20c425185510a462542102c01f0bc6255c4af895d08f2) (ReplayFast.packedGroup 6 0xf8c06a40fd92be05e413e40f182e605c42a140c7818e0bc200ecd6719de00741a784d301e103d6120895e81c72b6c253894e80c335544ad8cc500c2333c0e88ce30046074c1d0800708be00c42068cef19e200740d2880501c606e2077c6e111860f5a074c95903fa052a015c78f005503561d0845f07f200c40118d5b081a35ac6c080d4818f20fc3c782d681070e842b3800700de063a028c1110661013e1f98568803712ac00d83f08007000c0f7404b8342020a015c6f3107a12ba00fc343076d002e0d280310b4203a2003cd550095000e4af895d081e257400389530732040418789510006013c3c7870f1042031c13281ab070a233401582cf04e20b1c07781f70de610d400f80fd016e0b74141847c800f25742078003009e25744a8883f061e1c3c01a813108ee1bcc27780bb125e24a409b86870f1e014423a800b061e1c3c0988137107e00d423b878f00a211d437984ef017624bc494815f0566079c2d2877b0ef208b423e80670276001c07a400b82e204ac1cd857508760ad4177829b05320b243f687e90526002c12581e700ce196431f80078a3e001a09dc6a301ea13e2098c035061e20fc4ab85e3081e1a9c1e1870f0b322084379822308da07aa095c26f04e20b1c19d40f58bbe04f44b5404f809e25740aa404f92b6257409b89570bc625444ae804f12a6000c07a826482431bcc15b411189a20482078cd5519c6074c1d0813b08be356c2068031034a33c40dc880101c7065c1bc815881c3065c0b540d5834a0382041c197037101d602e84d101a9013e4ad895f07be1a1c001828f12a213bc4ae8137061e09f420789570446020c1e383c30d4e06ec06180f5035e0c64210816109c211940ef80e306ca16bc2d68555022e1c3c20586f31016196423680c50eea131c2e181f70e86151c22c82b9050d012e6ad813a8007257402589530202000c4af830f081e14440d580b704e20a6c19d404b809601d43cb895112ba00d442386f30d0e000c4af830f081e0a6c14c8579061a02dc027839501e204444ae827102dd04460a38293052a093c1b1827f0b020c4c0b78473005a019c021837e81ef0fd425e802301ed03a66bf80e183da06e2027c40105320a6c4ae840f108e1a1c02783bd089e04c4109842b08e60a54127827f025501d64ae895f00060c3c20783e10b55012e001895d12b604da005c95300ea160407482e480072574001840f12bd000e4ab85e312ba25443538003018e09a418c895b02320444221842f0895000e4ae800312a6040400589570bc625444ae800312a6211c353871301c20acc187895e801714444af400392ae254429481f112a2211c3798c8b12ae0d645e08b750016088c2f180c30aae12dc3538d8712ba34140018d5512b6331c1738225094a012c2438099013a039c2218af117da0d84136828b052a0d44233844107560e6463b8d6716be095419883eb07020a0418b85fb023a0fe40118407034a06e466d81c683e3254442389570446178c0618451096e2574389840108ee07c410184c483e3256c4af85dd04f907b60f28196838f12f40e3819683d715ac26485c300d104ee6aa81eb0a0607940cb81b9027610340f682591acd07560ea840883db153420441eb8a9a35c20e9cce919fd074667383fa83930cdc1e9400b80160f4a0dec3cf07a506ce19b83a483530f3c1d241a59b620cca0d0cdb10679065e6d88276832b0b8c1244095812a253a0c6c56512b9004e00984cc8317135c4ae415f82020bb20adc05d066905260a4895c82ab0c3c4af414d8556256a0a3c2c512b904de23c895e81a7160c06940cd82fa033201dc39d00750186144806082470cc41be410d831a062c0f640f98d4e13640ad40ef908e11dc4ab85e3026d038622680f88007000c4ae40d5821a17d2037cc7701c1000e001840f12bd000e001830f12bd000e001814900062544379810105da0acc0918008809713bc2824009908e0912001c95112a61a1c2c3804b000624640278035108e111407786f3029a10a41bd838900de220c12240038006256c0a340038006103c4af400392ae05544ab895b000609a44a886a701aa255c00189510012257c1e182ac81ab048c4af815f01a9000e4ad89570bc6257c001840b12a2054c2d88223018610bc2ed84f082ab14a44a840d585ce0a3c26782db085e0552062c46d0b7500264af86a70bc60c6c06a80c48007000c004407992ae178c03c4183843a054a0b3c4ef0d4e11aa0b0c83d0e1e123a0afc83f02a72544277815282b7118c29f853a82a3255c5e083590859053e2d4855907dd051e4af828f0a6504de353814e826b0b241cc852a82470094037411d98ee322c1a1844681eb23341d885c681c331fc2e940d98832167a069c58d0269030658285611605025641880d300e50186645861100c102464a782e9046e07aa037c00912bd01861a185fc80ab25741d5830704c900260308171001225444ab86a712ba01840b9894f08c611940378223087a0254088811b02020464221830112a610bc2738527080a161c0488445078209cc377813700aa18a424682270dba230c28788c9119603040b3409592a2255c03089e708c61a9c4ae8173129e12dc379846d0c0602542948956812b256c14787dd01ea0ae409183bf0772025206ac30b088603644ad40c1823a21f204ac547068e))) (q (ReplayFast.packedGroup 6 0x12c20c80e08003255400d8005000200744af817112ba11a420781c500160404288400b929e13944a988c300e100064ae8d870036257c0b88957000231dc4aa8adb035a2dd40288bad02c6083c08f80551916164c06a805317da09541cb8343073e103c2348bc1176a2f2c00e800502e6253c4a88af100ea038c29680f901860fc4113838f033a01bc663801f199e028c00581010a21002e00d817312be05c44ab801d0186253c07c826d0a5a001416a8d6700a62fb46828adb002e085c212800a800325541d5895f0636103c00d846902e2255c0bf801d000a253c0c6838308760974000895305921a34118857d048e041c353895080ab257c00d846902e20074002805712aa103c4a781d912ae006c0b9894f12a201d42d880f9018604a43ae876900aa061c4a983150a69015e4af801b003a253c20780570692254a02bc40f08d205c44ab868d08aa076408386a712a10156461894f0d1a116c00d817309b21a9c07c808701861272029c01b02f2257a00ec01b12b205e44af401b92be028400d8055003a2574187894f104a1054409827d12b6128c11c895300c204142ba401d803a2554041807f00a900764aa807d0106359c4a780a10036105400e8055010234140298057051605ec0544083803610544ae80f28103257418c814904d20ec408d895306da1604295407d861e2572039c94f104a1a244ad84a308f61e3c039895306ea080203dc081011d00764aa801b082a015400e80f500fd007602a80a112ba09f44ad8423129e20c4251801b061e1a2420a8955030201ec4ae827d198a31dc5e08adb035a02844ab8359039225545ba805107020c5c1ec801b082a0154187895b03020d0c64583eb0502178c4a780a509ca197433884d91a0a2fb457985fb023a00744a7805509ca34140528d5512ba09f46628c7717822b6c0d680a112ae0d640e4895516ea01441c0831707b2006c20a830f12b606041a18c8b07d60a041a7867117da17ec08e83f900461364579815f1b0e254c5af8cdb065a12f40ad8082803b040c03e80c1065e07ec2b3806f1b0e336c00e407b88f601ec039820d12a601f41cc8101012e022406780b712ba006c20a815e816f009437982b30bca1dc4101872d093d02964ae894f014209f420f407d92b6084441884a3090a04a403e8548811f023c175812880ab257402a80a112a609f44ad81cf12a101564a78055104a25644ae8109003610540508951102609f44ad84a3039e018613e8399061e14441c582c70ada0bca02acd0512b225745f7801b082a028463b8adb035a253c4a88af10a5a361c13e848312b6331464581cf0686107c5b0833102460e041a281b307b217ec1f5828112aa2dd40ae8055028a359c66d80608037006c207895c80fb0fcc2d1401b929e257413e895b10620284251830f00361a244aa807d0e261c3421d82c90732037203ec94f12aa006c05b8d67014a257413e895b01a2341403e805300ae0a2c03f80a880fb255400d80b700fe029405b86f3129e02844aa801b004a257413e895b1062128c187868912ae066c2ba852f00fa15e4064843081bb042c03682470afd02a60d6895516ea01441c081b3129e028420f8d5512b60d3c6628343191631dc4ab83170bc60f6423683eb0502336c6c380f7023a17ec0a88bed0152197c2a940d189ca02ea064c5c309b502de4ae80f312a902a64aa815d035a2dd402880e30bdd006e4ae895504fa006c4ad406199160182052c0a5015202dc4ae819112a902de4a9895d006a2552054c95909662552052c95d04fa256a050c0a1081e2572051c60b03a5028605180a100aa2552051c0a312aa02944ab807e814b02942948950814b257418780a4814f22ac2df40a592b611fa043c94f0a7a021a051c0a112ba256410580a312aa25740d580a4814300144a9894f014203bc4ad400b87420fe40f08407001502864ae827c80e3255c4a788250e1e01c200bcbad16be2f04050895712a6005c0cc400592aa00142cc895e8037006c4a84005800a25544a8839b12ae015405b895f0d4e029c4a78953016e13644af895d081e257c4ae8321051e1a341848575020e05fc08b818a814f256c05382c912ba103c05440b792be0c244ac8179016e105c4ae40b78aea0a6c08740a992be0c1c0f9843b023215e4137833a811710cc1af8352800b00144ae407589b20322002c95112aa00144af801b0a52022a00dc95f061e103c4ac811502f214a42ba895705320c4c0c2400598ee2b6c0d68bad01aa058c4aa894f12a214b45788075041e0f645da8d671aaa256c66380b709b2257c09b827d081e255c5e0817302f2047c35380a917962fb41cb828119b604842d880f901860b7c5ba8465051609b400280e30bb2006c682838f06ee361c07b40c98d4e02a205bc95b12b203f2052c959022a07f40bb839901d202941b080d102860d72043c0870419022e4ab807f12a90216207830f0b5501fe37983e112ba103c1878137062616ac4ad829b053215e421580b700fd0186037806080ff253c4a9868d1062116c161843b05260b4411e844f00fe022c1238133112d01fe4a788310592042c13582f50db601fa038c94f12a61a3422d83af01ba097c227858d0192021403840dd929e254c22d80dc82230be417d8968803b35540e880231ace333c00e40d582c606ca00ecce3003a) (q (ReplayFast.packedGroup 6 0x257c00580db07320f84187813900f620f402780130426033400a401392be20f4027830f081e06ac19d400b92be103c009895700fe00a4409880b1022205c0278033002e002c130802f0056141c1b8402b82020c9c06c802b04ae1634053841b062a1302017c95f081e256c131847f062a029c02a400b802e004c4ab895f00522044027805f0066205c40d880b1026103c080807f054225441b884dd02a61a9c283821d005e14f403f850712be103c08082a10dc2002c193804d0b1a0e1c18a88cd09d900be4ad8047005e000c4ad821b05ce01dc1038041007201d40488473017100be23f81f70e820c542cd88cd0a2d005e009895706e2004c4ab895f081e000c0148811009e00cc02f88171016204c03f8207020200bc370805b04c20afc167803d016a02cc00b806f069a18144a8815301961d2c3a780650975016e03f8003005200bc370801312ae257c2078811009e00cc02f88171016204c08082a100e609340268315064a0b84239812d0312016c46683b10de612bc14f405b8b361d044a8815300b6018a026c95f081e0404150804d08fe076c16882910126233437980658b1a152a02fc40f02020b1c1098461028e170414880ed00e1013e009895700fe09c40c180fe807b01ac0278426805f257c03f820712b601dc173828f05b200f4017803380e608a2014c95f00a6004c4ab807f0006081c01487ab0f1e1ea440788150f4a256c03b82e712a20dc40a986a700be142c01e82d912be014c03f802f02e603c405e82fc805f257c4ad83e500ee103c103856900660264017405f836e0e8c02f80be8053004c4ab812112a1004e009817112bd004e001807f040e019413882c704de0b3403c895f0025007e6458c7702ca058c0d9825507d613ac198820f0bf6047425e801f19c60c7427e802916ea0cb203cc07f0006081c03e80db073205bc298806b034d0196032840f12bd01961cc843b00f10166001820712be103c032856905c20162032c95f00d60a6c04c8065034606c411f407f92be0006207800080fb01f4187895e80fb00fc4af407b8732036c06f835680f30c3c4af407592b607a40eb4073883206ac4aa4071919a106a037c04300820c42009c3e10942004c0cf405380a62572036c3db07ee0c3c1ea406392ae08d4133405392aa0c3c209805300c6254404f841303fe0454147895b03f2172a031c95d081e0002001c003006100f601e80b08093254c1cc812e808f256c173814c807f167401f8480808b011c024804480c30c3c2ba40018002255202cc0e50425001e1f0800680032574000826109fd00c64af89550b32000200fc1c1003d00761bb84fd097a0c741d08ce30062007200fc40703ba007a00ec1e10b42075400e401f88be007600e801f032e015e0dc841902d501564a884ef0135014e0df895e8007000c4aa404b80962572022c04512d1014615c82088007000c4af404b861e035a014c497079610fc1c74015802a049a009c33906960dca006c00d002500966c081a080473604160401f9afe0b0200ecd870349006e1f381d0802f15dc4a7400b8a7e031a003c08512bd00160b389588003006c000817112bd00064a78001002e006c0b9895f003a256c4ae840f061e00144aa846d0096254c2c0847b0cae11a409a843a800b00a4682895f129e000400e841f12ba0c3c0058017081e361c6aa895712b605d41a784a3198a0d6456d81ad17820724344801b18ee25545ba8051070214e407d83d9072e047414083f90046012c4a98b5f08f60eb40e7832d15e6056c0038d67003e0094354865f0cba2fb409f8567029e01bc00240258002255c00d81730206002c062894f002e2554003802512be00744ad804b12a6116c37984a310621a2412984c90ee2122404a8537119623142c78078803f1c4c1e6843b059201b2003c94f00360004005801712be00744ad841f12aa012c5af8953039e2bcc56d8b75065a056c6aa80291a0a0d3c66281ad12ae0d6402880fb023a31dc5e081c9070214e41ec839705020fe4011895d081e361c00f8bed0ace01bc66783e30742001c0188cdb19c5012e4ae830f081e0e64234843a805325744a78001003a257c00b84e500e500764ae895f081e253c00b800112aa0074012895f061e255c02580290e261c3421d82c900da091c2d84029929e012c4a9845b12aa00744af830f0de6005c00080290b02014c00d846912bd014e21d8055023604d2014c04b129e254c4aa801d002e0004012895f051e0c3c4ab801b00a626ac234894f08b6002c1b68029129e005c02c845c8053089c1158743106e00a2029c94f002e00044aa801d004a012c4a9895f051e0c3c379801b08d2014a02ac2d109d2019c0134053929e116c00080170d120a44168847104f6014c01481cd0329012e4aa895f003604042348510803b006c000895f051e0a34025801d12a9014e4a78001002e1a2441284e500f5012e4a7801712be25541d580010d12006c03184690529007e0f1810c803b0f7c18d819302fe11a40458520802f256400d817912bd002e00b800b12a600744ae803512a900764af801b02f2256200bc95f002e103c4ae401792be25740b6810112a90016667840707c6153c002400b92ba257c207895b0bae253c00089550016256400d817303b20c6422189570d4e2542005c95f02f2006a002c1a503ca) (ReplayFast.packedGroup 5 0x4af895d12aa00244a98951000209c4011840f08d2005a000c00912a6103c1c980030012254c0ab800f12a20004103800505ce02bc4ad80110b950016379800912a6055c007840f000200144a8800d00460c7c424820700420b4c04c842f015602b400889570a52006407381731366030c00a40038012254c000840f000a25440068023063e004c63b805317da000c5d68b6102ca058c0d4825515e2017410785fb072e0d0c00d852912ae001c16a8101081e0a846b38001063e000c4ab800b02e201640368c8b07ba044200dc40f0002256c173807707ca00ec1e48045054d005602882a68023070c10a400f8012254c08080490001002e2c98d0500a62fb45d689571786072c0b8848b036a002c66d84fd12b633141b5801b069e0072006c00912a6040401b80008013004c1a18001000a34140298bed0006008420786f307c20c3c006801702f60a6c00f85790532256c66280350012103c006801705360004002801912a100264ab8bc3039605bc201809d04e2359c12784e912a22bc442382af001213dc3f5821d08c604a4016828b00ce010c28e8cdb069e322c63b8bad037a09541f584eb16be00542fd811d097a0e8417b805d091606d420380270b060042006c40f000200140be817108d2255c006852912a10036000895b05ce0a3c007838c8017103c000800d081e000414783e5001615a2011c01f08c2084c09080e512ad00860f7800180022572008cd5508be31dc1a184fd063a004427a802500ae008c0cb401f853a257a00cc95f081e14a4090895b053a11fc00582e0802f01844af401582ca058c19f820f024205a2009c95f061e257c207844112a9004666d834f0bc1003e11d814c8017003c00882710719001e00183e102e20c3c0188207073200fc06d853100410016009895f081e014c0058953061e001c2ba895702e60054409800512a100564af8013000e255c09089508027257c0298bed000607bc2078bad0026002c5af89530f560b1c165828f05320a6c2bc8cdb12b6331441e834f006a00541a1870f028e359c379801712be0b1c2bc840f0095005e00c86f312b61c3c4a98821006a20f421b82bd0086005c4ab829502de09fc01640199aaa0c3c1c2808d07a21354145801e802f1bcc05d892f12521c3c41e80eb052e1f94227812507d21fa40a084a901a6092a00ac95f0dda1c640058953000607bc147895b006a0d3c41e8cc519b615e416387ab00a62fb42078bad16be0d0c00c83150522051c4668d6700d216440898d5500961f9415d801e8027257c029895909de2542005c00b12b2014c4af400b92aa01fc00182070202)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4404800080a000000040000000000000000020084000000020000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4404800080a000000040000000000000000020084000000020000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4404800080a000000040000000000000000020084000000020000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 86, 91, 101, 174, 205, 207, 215, 231, 234, 242, 246] 0x4404800080a000000040000000000000000020084000000020000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 123 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 58) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 58 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
