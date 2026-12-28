import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xe65c5250)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1478de)) (leaf 0x1de3ac7386f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x11b62f26e)) (leaf 0x1d636c6588b)) (.fork (leaf 0xee1cc33837) (leaf 0x1ea3cc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x102dfe3fa)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1776e72a2)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0x137e684ce)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0xcbd9031e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xf4de2258)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x14c868)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x13c848)) (leaf 0x1ea354698c5)) (.fork (leaf 0x11e23445883) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x134838)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x2bb)) (leaf 0xde19c27847))) (.fork (.fork (.fork (leaf 0xae15429813) (leaf 0x1438d6)) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ba2744681d) (leaf 0x12589a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 15 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 30 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(prev h 23 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 56 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 19 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(start h 5 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xecdd2254)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x14a864)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x12363f272)) (leaf 0x1a233464851)) (.fork (leaf 0x2022043f87d) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x109e0c264)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x184f022aa)) (leaf 0xde13c1780f))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13d673282)) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x13e2744d893) (leaf 0x123816))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xfc5f13e0)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x16bed029c)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x132e5e27c)) (leaf 0x1ba36c698cb)) (.fork (leaf 0x16224447889) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x114e2226a)) (leaf 0x10f1c5)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x17a2b44e88d))) (.fork (.fork (.fork (leaf 0xbe1642b817) (leaf 0x149e8c288)) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xdfdb836e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 17 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 32 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 25 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 40 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 21 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 53 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 37 3 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 28 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 43 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1298a2)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x156ea6290)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x11f637270)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1be36c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x106605262)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x17def42a6)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13ae6e280)) (leaf 0x2023846f8d1)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x122814))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xf8dea25a)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xda19431845) (leaf 0x14d86a)) (leaf 0x2023e4748d9))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x13d8ca)) (leaf 0x1b235c69857)) (.fork (leaf 0x19a2b44888d) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x111e1c268)) (leaf 0x1aa334628c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xd219c32863))) (.fork (.fork (.fork (leaf 0xe615c29813) (leaf 0x146685286)) (leaf 0x1d239464869)) (.fork (leaf 0x17e2844f88f) (leaf 0xdd5b324a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 47 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 31 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 24 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 39 5 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 20 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 27 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 42 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0xf0dda256)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xce19431823) (leaf 0x14b866)) (leaf 0x1f23dc798e7))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x126e46274)) (leaf 0x1b6354698c3)) (.fork (leaf 0x18624c41803) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x10ce12266)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x1578fe)) (leaf 0xde19c17827))) (.fork (.fork (.fork (leaf 0xc214427811) (leaf 0x14167b284)) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x124818))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xffdf83ee)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x150870)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x134e624c2)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x340580a012223846010) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x11762744c)) (leaf 0x1d232462889)) (.fork (leaf 0xea1cc32855) (leaf 0x14227c4e89b))) (.fork (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x14d693524)) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1c22844f899) (leaf 0xe2dbe37a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 18 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 33 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 26 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 41 4 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 22 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 29 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 44 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xe75c738c)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x1546a128e)) (leaf 0x1121ef))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1388c0)) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1da394668c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1318b2)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x17a6ed2a4)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1408d0)) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16e2644b893) (leaf 0xcdd94242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x12d8aa)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1656c3298)) (leaf 0x112a23))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x12ce52278)) (leaf 0x1ba35462855)) (.fork (leaf 0x19a2444688b) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x110619430)) (leaf 0x1a632c61883)) (.fork (leaf 0xea1cc31833) (leaf 0xb215c2a853))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0x145683286)) (leaf 0x1d239c72869)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xdc5b124a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 15 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 46 7 (by decide))⟩,(bitC h 54 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 57 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 51 6 (by decide))⟩,(conC h 8 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 35 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 27 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0xeedd63aa)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x15e6b5294)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x125643274)) (leaf 0x1e234466851)) (.fork (leaf 0x12622c41803) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x10ae0e264)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1568fc)) (leaf 0x7a0ec0e81b))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x13ee76282)) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b62744d88b) (leaf 0xd55a3246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xfedf625e)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x14f8ee)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x133e604be)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1a224446889) (leaf 0xc658523e)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x13683c)) (leaf 0x19231c62889)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1ba3544e895))) (.fork (.fork (.fork (leaf 0xee1642b817) (leaf 0x14c691520)) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1822844f89d) (leaf 0xe0dba372))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 17 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 49 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 33 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 25 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 40 6 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 22 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 54 1 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 37 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 44 5 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xeadce252)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x159eac292)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12163b272)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf61cc2d83b) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1328b4)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1816fb2a8)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x13be70280)) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1722644a889) (leaf 0xd1d9c244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xfb5ef25c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x1696cb29a)) (leaf 0x2023f47a8dd))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x130e5a27a)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x13e2444788b) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x113e2026a)) (leaf 0x1ca354648c5)) (.fork (leaf 0x1e61cc31833) (leaf 0x2023c440871))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x148689288)) (leaf 0x1de3ac5586b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0xdedb624c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 16 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 48 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 32 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 39 7 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 21 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 52 7 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 36 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(inc h 28 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 43 4 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x12c828)) (leaf 0x17a2c4568ab)) (.fork (.fork (leaf 0xe619431843) (leaf 0x161ebc296)) (leaf 0x1ee3cc738d7))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x128e4a276)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19224444809) (leaf 0xb9d6c236)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x10de14266)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x2b3)) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0x1a214427811) (leaf 0x14267d284)) (leaf 0x1de39c53867)) (.fork (leaf 0x1ba2844e895) (leaf 0xd8daa248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x101dfc260)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x173ee02a0)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x19a13425845) (leaf 0x136e664ca)) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16a2744a893) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x13783e)) (leaf 0x1d636c668cb)) (.fork (leaf 0xf21dc39857) (leaf 0x1ea3945a8a5))) (.fork (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x14fe9828c)) (leaf 0x1da3945686d)) (.fork (leaf 0x14227c48821) (leaf 0xe45c124e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 50 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 34 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 26 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(start h 1 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 41 6 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 23 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 55 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 45 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xe6dc6250)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x15369f28e)) (leaf 0x10d1ef))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x11c63126e)) (leaf 0x1ba344668c5)) (.fork (leaf 0xee19c2b837) (leaf 0x1ee3cc5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x103e003fe)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x152874)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1386694d0)) (leaf 0x1ba3546689d)) (.fork (leaf 0x16a2744a815) (leaf 0x121892))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xf5de4258)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x164ec2298)) (leaf 0x3ec3f87c0f71e43986b076))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x12be50278)) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x10fe18268)) (leaf 0x19631461883)) (.fork (.fork (leaf 0xf61d439863) (leaf 0x2bf)) (leaf 0xa213c2684b))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x144e82286)) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xdbdb024a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 15 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 46 5 (by decide))⟩,(bitC h 54 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 30 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 23 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 57 0 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 19 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 51 5 (by decide))⟩,(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 35 3 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 27 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(start h 7 (by decide))⟩,(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xeddd4254)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x15deb4294)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x13a8c4)) (leaf 0x1c234466851)) (.fork (leaf 0x2022043f861) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x10a60d264)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x185703604)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x13de744e6)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1b627c4e89b) (leaf 0xd45a1246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x12f8ae)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x16ced229c)) (leaf 0x2023c460881))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13365f4bc)) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x14224446889) (leaf 0x11f80e)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x11562326a)) (leaf 0x1ce324638c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1da3345688d))) (.fork (.fork (.fork (leaf 0xee1642b847) (leaf 0x14be9028a)) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14227c4e899) (leaf 0xe05b9370))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 17 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 49 5 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 25 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 40 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 53 7 (by decide))⟩,(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 37 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 28 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 44 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xe9dcc252)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x157ea8290)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x139842)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1ec3983b) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x107607262)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x154878)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0xa213c2580f) (leaf 0x13b66f280)) (leaf 0x2023846c8d1)) (.fork (leaf 0x13225c4a889) (leaf 0xd0d9a244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x12e82c)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x168eca29a)) (leaf 0x10ea1b))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x12fe5827a)) (leaf 0x1ae34c4b857)) (.fork (leaf 0x15a2744680d) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1358ba)) (leaf 0x1ca354628c3)) (.fork (leaf 0x1e61ec39853) (leaf 0xee1cc33863))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x144858)) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x1be27c4b88f) (leaf 0x12681c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 16 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 47 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 24 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 39 6 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(pinD h 21 0 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 52 6 (by decide))⟩,(conC h 6 (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 36 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xf1ddc256)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x160eba296)) (leaf 0x1fe3dc798e7))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x13b8c6)) (leaf 0x1b635469893)) (.fork (leaf 0x13224444809) (leaf 0xb8d6a236)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x10d613266)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x18c7112ae)) (leaf 0xf61cc1d833))) (.fork (.fork (.fork (leaf 0xe214427811) (leaf 0x141e7c284)) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1b627c4d81b) (leaf 0xd7da8248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x130830)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x172ede2a0)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x13666527e)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x11862926c)) (leaf 0x1b6334658c3)) (.fork (leaf 0xf21d432855) (leaf 0x1be36c4f89b))) (.fork (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1468dc)) (leaf 0x1da394668ad)) (.fork (leaf 0x1822844f891) (leaf 0xe3dc024e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 18 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 50 4 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 26 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 41 5 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 55 5 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 29 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xe7dc838e)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1488e0)) (leaf 0x2023c4748d1))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x11e635270)) (leaf 0x19a3144684d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1ba36c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x105e04262)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x153876)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x13a66d280)) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16e27c4b893) (leaf 0xced96242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xf7de825a)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0x165ec4298)) (leaf 0x2023e47a8e9))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x12de54278)) (leaf 0x1aa3144a855)) (.fork (leaf 0x19a2b44688b) (leaf 0xbfd782ee)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x11161b268)) (leaf 0x19a324628c3)) (.fork (leaf 0x1e61d439833) (leaf 0xee1cc2b853))) (.fork (.fork (.fork (leaf 0xe616c2b853) (leaf 0x145e84286)) (leaf 0x1f23a4728a9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xdcdb224a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 15 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(inc h 31 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 24 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 58 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 20 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(inc h 51 7 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 35 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 27 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x12b8a6)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x15eeb6294)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x125e44274)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x18622c41803) (leaf 0xb6d66234)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x133836)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x188f0a2ac)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1428d4)) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1b627c4d893) (leaf 0xd5da4346))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xff5f725e)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x16fed829e)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x1346614c0)) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1a228448889) (leaf 0xc758723e)))) (.fork (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x116e2626c)) (leaf 0x1a232462889)) (.fork (leaf 0xf21d439855) (leaf 0x17e2dc4f897))) (.fork (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x14ce92522)) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c4e821) (leaf 0xe25bd24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 49 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 33 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 22 5 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 54 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 37 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 29 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 44 6 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x12a824)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x15aeae292)) (leaf 0x1f23d4798b5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x12263d272)) (leaf 0x1c2344668c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x10960b264)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x15587a)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x141852)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1b22e44c889) (leaf 0xd259d338))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xfbdf025c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x14e86c)) (leaf 0x2023fc7b8ef))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x13e84c)) (leaf 0x1f23646b899)) (.fork (leaf 0x12223c46889) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x11462126a)) (leaf 0x1ca33462845)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x2023f44087d))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x148e8a288)) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0xdf5b736c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 32 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 25 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 21 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 127 [128, 123, 119] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 28 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 43 5 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0xf3de0258)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1626bd296)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x129e4c276)) (leaf 0x1e636c698c3)) (.fork (leaf 0x19226444809) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x10e615266)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x2b7)) (leaf 0xea1942a845))) (.fork (.fork (.fork (leaf 0xae15429843) (leaf 0x142e7e284)) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ba2744a88d) (leaf 0xd9dac248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1025fd3f8)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x176ee62a2)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0x19a14426845) (leaf 0x1376674cc)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x16a2744c895) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x11a62d26e)) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1dc39857) (leaf 0x1da3ac568ab))) (.fork (.fork (.fork (leaf 0xc21642b855) (leaf 0x150e9a28c)) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1c22844e899) (leaf 0x1288a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(inc h 19 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 50 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 34 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 26 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(start h 3 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 41 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(prev h 23 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 56 6 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 30 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 45 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xe65c5388)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x152e9e28e)) (leaf 0x3dc3f8780ef1cc3385706e))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x11be3026e)) (leaf 0x1d636c6584b)) (.fork (leaf 0xee1cc2b837) (leaf 0x17e2ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1035ff3fc)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1776e75cc)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x13866927e)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x121812))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xf55e3258)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x14c8e8)) (leaf 0x1ee39c5b877))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x13c8c8)) (leaf 0x1aa34c62895)) (.fork (leaf 0x13623445883) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1348b8)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x2bd)) (leaf 0xee19c2b847))) (.fork (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x144681286)) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xdb5af24a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 15 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 46 4 (by decide))⟩,(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 30 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(prev h 23 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 56 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 19 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(start h 6 (by decide))⟩,(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xed5d3254)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x15d6b3294)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x13a844)) (leaf 0x1c234466891)) (.fork (leaf 0x2022043f879) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x109e0c416)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x1857032aa)) (leaf 0xba1540e815))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13de74282)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x17627c4e89b) (leaf 0x123896))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xfcdf225c)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x16c6d129c)) (leaf 0x2023f460881))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x13365f27c)) (leaf 0x1be36c698cb)) (.fork (leaf 0x1a224447889) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x114e22442)) (leaf 0x1ae324638c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1ba3344e88d))) (.fork (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x14585a)) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0xe05b924c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 17 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 49 4 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(prev h 25 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 40 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 21 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 53 6 (by decide))⟩,(up h 128 [126, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 37 4 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 28 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xe95cb252)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1576a7290)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x11fe38270)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1ee3cc6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x106e06262)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x17e6f52a6)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0xde1442784b) (leaf 0x13ae6e4da)) (leaf 0x2023846e8d9)) (.fork (leaf 0x16e27c4b817) (leaf 0x122894))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0xf95eb25a)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1686c929a)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x12f65727a)) (leaf 0x1ee35c69857)) (.fork (leaf 0x19a2b44e88d) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x111e1c436)) (leaf 0x1ca334628c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xea1cc32863))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x146685508)) (leaf 0x1d239454869)) (.fork (leaf 0x13e26c4b88f) (leaf 0xdd5b3364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 16 3 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 47 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 31 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 24 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 39 5 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 20 7 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 52 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 36 3 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 27 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 42 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xf15db256)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x14b8e6)) (leaf 0x1f23dc798b7))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x13b846)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x18628c41803) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x10ce12422)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x18bf102ae)) (leaf 0x7e0ec1782b))) (.fork (.fork (.fork (leaf 0x1a21842884f) (leaf 0x14167b4f4)) (leaf 0x1d239c53867)) (.fork (leaf 0x17627c4d81b) (leaf 0x124898))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1005f93f0)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1508f0)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13f8ce)) (leaf 0x1c23746d89d)) (.fork (leaf 0x1a625449883) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x117e2826c)) (leaf 0x1d234464889)) (.fork (leaf 0x1ea1d439855) (leaf 0x1ba36c4e89b))) (.fork (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x14685c)) (leaf 0x1e23b4728cd)) (.fork (leaf 0x14227c4c821) (leaf 0xe35bf24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 18 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 26 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 41 4 (by decide))⟩,(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 22 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 55 1 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 29 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xe7dc8250)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x148860)) (leaf 0x2023c4778e9))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x11de34270)) (leaf 0x1ba3346284d)) (.fork (leaf 0x1021e434859) (leaf 0x1ea3946a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x105603262)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x17aeee2a4)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x139e6c280)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16e27c4c897) (leaf 0xce595242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xf75e725a)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xd219431845) (leaf 0x1656c3584)) (leaf 0x2023e47b8e9))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x12d653278)) (leaf 0x1ea3746a855)) (.fork (leaf 0x15a2744688b) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x110e1a268)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1e61d439863) (leaf 0xea1cc2a853))) (.fork (.fork (.fork (leaf 0xb615c29843) (leaf 0x145683504)) (leaf 0x1e23a472869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xdc5b1360))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 15 7 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(inc h 31 3 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 24 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 57 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 39 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 20 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 51 6 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 35 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 27 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 42 5 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x12b826)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x15e6b5568)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x125643484)) (leaf 0x1a233448851)) (.fork (leaf 0x14622c41803) (leaf 0xb6565234)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x10ae0e41a)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1887092ac)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x13f677282)) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xd5da4246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xfedf63ea)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x16f6d729e)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x13466127c)) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x16228448889) (leaf 0xc6d8623e)))) (.fork (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1368bc)) (leaf 0x1a232463889)) (.fork (leaf 0xf21d439865) (leaf 0x1ea3545a895))) (.fork (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x14ce9228a)) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c22844f89d) (leaf 0x12781e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 49 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 33 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 25 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 40 7 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 22 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 54 5 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 37 6 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xeb5cf252)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x15a6ad292)) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x121e3c272)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61ac2d83b) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x108e0a264)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x181efc2a8)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x13be704de)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1b22644a889) (leaf 0xd1d9c336))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xfb5ef3dc)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x1696cb594)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x13165b27a)) (leaf 0x1c23646b899)) (.fork (leaf 0x13e23c4580f) (leaf 0xc357f23c)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x113e2043e)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1e61cc29833) (leaf 0x2023e440879))) (.fork (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x148689510)) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xdf5b724c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 16 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 48 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 32 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 25 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 39 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 21 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 52 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(prev h 28 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 43 4 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x12c8a8)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0xe619431823) (leaf 0x161ebc576)) (leaf 0x1ee3cc738b7))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x12964b276)) (leaf 0x1b635c69893)) (.fork (leaf 0x15226444809) (leaf 0xba56d236)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x10de14426)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x2b5)) (leaf 0xba15426845))) (.fork (.fork (.fork (leaf 0xb615c2a853) (leaf 0x14267d4f8)) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2f45089d) (leaf 0xd95ab248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1025fd260)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1518f2)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x19a1742684b) (leaf 0x13766727e)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1378be)) (leaf 0x1b63346588b)) (.fork (leaf 0xf21dc33857) (leaf 0x1ee39c5b8a7))) (.fork (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x15069928c)) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844e899) (leaf 0x128820))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 50 6 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 34 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 26 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(start h 2 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 41 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(inc h 23 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 56 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 45 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xe6dc638a)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x153ea028e)) (leaf 0x1101ef))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x138840)) (leaf 0x1a23346284d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1a2334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x131832)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1528f4)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x140850)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13e2644b893) (leaf 0xcd593242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x12d82a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x164ec2582)) (leaf 0x1111f7))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x12c651278)) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x15a2444688b) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x110619268)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x63e)) (leaf 0xda1ac2684b))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0x144e82502)) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xdbdb035e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 15 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 46 6 (by decide))⟩,(bitC h 54 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 57 1 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 51 5 (by decide))⟩,(bitC h 58 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 35 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 27 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(finish h)⟩,(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 42 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0xee5d53a8)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x15deb4566)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x124e42274)) (leaf 0x1e234466891)) (.fork (leaf 0x2022043f841) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x10a60d418)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x15687c)) (leaf 0xee15c1b817))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x13e675282)) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1b62744d893) (leaf 0xd4da2246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xfe5f525e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x14f86e)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x133e6027c)) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x16224446889) (leaf 0x11f88e)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x115623444)) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x17a2d44e895))) (.fork (.fork (.fork (leaf 0xb215c23817) (leaf 0x14c69128a)) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14227c4e891) (leaf 0xe0dba24c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 17 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 49 5 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 33 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 25 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 40 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 22 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 54 0 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 37 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 28 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xea5cd252)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1498e2)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1398c2)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61cc3583b) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x132834)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1548f8)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13b66f4dc)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1422644a889) (leaf 0xd159b244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xfadee25c)) (leaf 0x1101b1)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x168eca592)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0x13065927a)) (leaf 0x1ee35c63857)) (.fork (leaf 0x19a2b44680d) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x11361f26a)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1e61ec39833) (leaf 0xf61cc35863))) (.fork (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1448d8)) (leaf 0x1101e9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x12689c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 16 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 39 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 21 3 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 52 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 36 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 28 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 43 1 (by decide))⟩,(bitC h 51 1 1 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xf25dd256)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xd619431823) (leaf 0x1616bb296)) (leaf 0x1fe3dc798b7))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x128649276)) (leaf 0x1b635c698c3)) (.fork (leaf 0x15224444809) (leaf 0xb956b236)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x10d613424)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x18ff1862e)) (leaf 0x1722dc1c837))) (.fork (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x141e7c4f6)) (leaf 0x1de39c638a7)) (.fork (leaf 0x1422744d895) (leaf 0xd85a9248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1308b0)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1736df2a0)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x136e6627e)) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16a2644a893) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x118e2a26c)) (leaf 0x1d6334658c3)) (.fork (leaf 0xfa1d432855) (leaf 0x17a2d4568a5))) (.fork (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x14f69728c)) (leaf 0x1da3946686d)) (.fork (leaf 0x1c22844f891) (leaf 0xe3dc037e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 18 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 50 5 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 34 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 26 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 41 5 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 55 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 29 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 45 4 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x129822)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1566a5290)) (leaf 0x1ea3cc69873))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x11ee36270)) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1ba36c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x105e04406)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1538f6)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13a66d4d8)) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xcf597242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xf85e925a)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x165ec4586)) (leaf 0x2023e47a8d9))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x13d84a)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15a2744888d) (leaf 0xc05792f0)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11161b434)) (leaf 0x1ca324628c3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x20238440861))) (.fork (.fork (.fork (leaf 0xe615c29843) (leaf 0x145e84506)) (leaf 0x1f23a472869)) (.fork (leaf 0x14227c4d897) (leaf 0xdcdb2362))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 47 4 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(inc h 31 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 24 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 20 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 51 7 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 27 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0xf05d9256)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xce19431843) (leaf 0x15eeb656a)) (leaf 0x1ea3945a875))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x126645274)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x14624c41803) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x10c611266)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x15787e)) (leaf 0x7e0dc17827))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0x140e7a284)) (leaf 0x1de3a473867)) (.fork (leaf 0x1b627c4d88b) (leaf 0xd65a5348))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xff5f73ec)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1706d929e)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x134e6227c)) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1a22c448889) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x11762726c)) (leaf 0x1b232462889)) (.fork (leaf 0xfa1d439855) (leaf 0x1ee35c5b897))) (.fork (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x14d69328a)) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1822844f899) (leaf 0xe2dbe24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 18 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 49 7 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 33 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 26 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 41 3 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 22 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 37 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 29 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x12a8a4)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x15b6af292)) (leaf 0x1fa3d4798b5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x122e3e272)) (leaf 0x1e2344668c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x10960b414)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1558fa)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1418d2)) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xd2d9e33a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xfbdf03de)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x14e8ec)) (leaf 0x2023fc7b8df))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x13e8cc)) (leaf 0x1c23646a899)) (.fork (leaf 0x14224447889) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x114621440)) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x2023fc4087f))) (.fork (.fork (.fork (leaf 0xee17c2c857) (leaf 0x14968b288)) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xdfdb824c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 32 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(prev h 25 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 21 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 127 [128, 123, 111] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(prev h 28 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 43 6 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xf45e1258)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1626bd578)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x12a64d276)) (leaf 0x1e636c69893)) (.fork (leaf 0x1922a444809) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x10e615428)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x2b9)) (leaf 0xbe15c27847))) (.fork (.fork (.fork (leaf 0xe615c2a853) (leaf 0x142e7e4fa)) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13a2544681d) (leaf 0x12581a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x102dfe260)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x176ee65ca)) (leaf 0x73066))) (.fork (.fork (.fork (leaf 0x19a1742884d) (leaf 0x137e6827e)) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1aa2744c895) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x11ae2e26e)) (leaf 0x1d636c658c3)) (.fork (leaf 0xee1cc33857) (leaf 0x1722dc5a8b3))) (.fork (.fork (.fork (leaf 0xb215c2a849) (leaf 0x14785e)) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1822844e891) (leaf 0xe5dc4250))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 19 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 50 7 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 34 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 26 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(start h 4 (by decide))⟩,(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 41 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 23 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 56 6 (by decide))⟩,(filled h 50 (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 30 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14f426684ca96db2db45b7843c98ff15f41d2858f18fb13e42b44c7598ea19ba63dc3a7078931e6075867498ef12cc33b4c75878a1bc41e14b87970e2eba639c11b0cf131c608b867898df09b4361826e98db14f45d54c6b8cfa31a4360819a98d3067c33e4c67978e0c32632c1210cf1318e170868098c305a40b18ba8988705b46214c5f976a1194203840298bb02dc1334c5b8c4a184a62ccbb5080e10ac2014c5782421ad408d4c55840607fc5d64c5381ca19d2628c61f0bf6196a627c49d0896130a626c4af096a1a32625c6170d01312611682e8988f0f243374c45879a19ba621c16b1751310618182dc987f0b7461ec1d1039e2ea261dc2f308e930e6337821700b6021a61bc1c9038e2ea261ac1a503562eb2619cab7158d2fde5fb892098632fdc48f4c2f97ee2472616cbf7123530ae5fb891897cb2f944224c2997ca210a613cbe5108130965f2883e98472f9441e4bd997b220da610cbd91069307e5ec8832983b2f644184c1b97b220ba5eecbdd103530665ee8818982f2f7440b4c1597ba2052609cbdd102530465f8880a981f2f6c3dd4c0d97b61ee2605cbdb0f6d30265ed87b4980f2f9c3cc4be197c21e22602cbe10f0d2f8e5f1877a97af2f8c3bc4bed8ed62fb45eb875c98072fb43ac4c018cfa0a9c0aa819697ff0fd41fb868c97fb135c2e285a096132c245d44bfb926624d45fcc1570cf92fde48a8bb7122d2fd62498495092e12645d785230a4e1a325f9c0e10ce92d2e02d805697a719cc22286e108852f363c88793179f0e1433b4bdd901e2ed44084bd9905620b45eac6750172106c33f4bd1908e21245efc0d10ce92f9641c8bbd10752fae3fe87fb0faa1ab43eb4bf197e21fac3fc4bf197e22fac5ed87bd17d21ebc5f2879f17c21e3c5ef8bd117aa2f645ee8bcf179a2b14561871e979b2f343964bcf979e1cea5eecbdd0e892f665ec875297ab2f543b14bd197a21dca5efcbdf0f012fae5ed8be917ce2f845f187d10fa61f043dd87ab0f5a1e8c3cd87890ef62fac5eb8bd30eb61d743ab874b16961d225f5c76b17d61d9a5f8cbdb17d22f9c3f387e90faa1f5c5f787cd0f761eb43cc87910d4a1e4a5f7c7d70faa1efc35587c097db2fb43a38bb10e912fb65e9874a97d70f4c3384bdb8f622eec3d94be997ce2f943ce4be797ce2fa45ed8bd717a61db43b787670eb61d743ab874b16921d225f4cbe30ef92f9e5f0878a97cb2f945f18bdf0efd2f965f0878c97c71dd45dc877697c31e0c5d9878497bf2f445ed877097a32f545e8876097ab2f645ea875097b32f745ec874297bb2f745ef8ac315821c725efcbcd0e552f765e7873897b72f445eb875e97a32f545e8874e97ab2f645ea874097b32f645ed8ac1157e1c6a5edcbcd0e512f665e7873697af2f445e9874c97a32f545e8873e97ab2f545eb8abf157a1c625ebcbcd0e4d2f565e7873497a72f4439e8bd317aa2aec55c871497ab2f343914bd3979e1cc25e8cbd117a62af455d871697a72f343924bd18e662f3e335872e979b199c3904bcb80121b7c0054bc980121b740054bc780121b6c0054bc580121b640054bc380121b3c0054bc180121ae40054bbf800a1a740034bbd800a1a6c0034bbb800a1a640034bb9800a1a5c0034bb780021a540014bb580021a4c0014bb380021a440014bb180021a3c0014baf8cda19a43444bad8cd6199c3434bab8cd219b43424ba98cce19ac3414ba7801619940044ba58016198c0044ba38cbe002a5d0c65d00152e7e32c800a973b19440054b9b8c9e002a5ccc64d00152e5e325800a972b18340054b938c16002a5c8c59500152e3e2c9800a971b16440054b8b89e6001a5c4c4f1000d2e1e2778006970b13b40034b8389d6001a5c0c4e9000d2dfe264800296fb131c0014b7b898a000a5bcc429000d2dde213800696eb10940034b738846001a5b8c421000d2dbe20f800696db10740034b6b873a001a5b4c39b000d2d9e1cc800696cb0e5c0034b63872a001a5b0c37300052d7e1b7800696bb0db40034b5b86d6001a5acc369000d2d5e1b3800696ab0d940034b5386c6001a5a8c361000d2d3e1af8006969b0d740034b4b8686000a5a4c34100052d1e003833f00092d16003833d00092d0e003833b00092d06003833900092cfe003833700092cf6003833500092cee001833300012ce6001833100012cde001832f00012cd6001832d00012cce001832b00012cc6001832900012cbe004832700152cb6004832500152cae004832300152ca6004832100152c9e1858008964b0ae40044b2382be0012590c15d00092c7e0ad8004963b05640024b1b826a000258cc13300012c5e0638004962b03140024b1381860012588c0c100092c3e05f8004961b02f40024b0b81760012584c0a500012c1e0518000960b02840004b03813e0002580c09d00012bfe036800495fb01ac0024afb80d2001257cc06700092bde02a800095eb014c0004af3809e0012578c04d00092bbe025800495db01240024aeb808e0012574c04500092b9e021800495cb00a40004ae3804e0002570c02500012b7e0028023000d2b760028021000d2b6e002801f000d2b66002801d000d2b5e002801b000d2b560028019000d2b4e000801700052b46000801500052b3e000801300052b36000801100052b2e000800f00052b26000800d0005) (ReplayFast.packedGroup 6 0x1a026e5c2dd0d01372617386809b8f099c33f4dc588f219da6e1c4770ced37065e084c29b7f2edc2654dbd8b7619fa5e3cbc70ca536ee5e4831c9b73022c3374db7878a19ba6dac3c70cdd36ce25286789b63128433c4daf97760e7a6d6cbb7026d36ae5dc83709b532f0c2cb4da78a3619ea6d2c5190cf5368e5da80a69b432f0c1144d9f9766015a6cec0850cdd366e047866e9b33021c3374d97811219ba6cac08d0cdd364e0c4867a9b232ec40154d8f81ce19d26c6c1870cf5362e5df81609b1309a433f4d8784e219fa6c2c26f0cfd360e136867e9b032ef40644bc5978a0aea6bfc0e30ce935f65dc80509af72ed42014d79978204c26bbc1990cf935d60c8867a9ae7063c33d4d71888619ca6b7c43d0ce535b622286729ad710fc3394d698a2619ea6b3cbc90cb5359628b867a9ac7068433e4d61832e19f26afc6170d012f2e5e586609abb18443404d5b88ea19da6acc6190d01355e30a86809aab184c3404d5385be1a026a8c11f0cf1315e62b86789a9f0f7c3384d4d97660dd26a5c3e30ce135261ec86709a8f0f843384d4587b619c26a1c3dd0ce1350625186789a7f2f2c18f4d118bea336c2ce4be1806e19ec1ab8672982f305c5f08805100e2fac33887eb0fde1f6c6888d3d8f7e0ed43e04be18fd62f8269dc17102ee2ea269cc67f060a19fc05b8cde9a6f1594386856a9a6b08dc5d44d0d9a1a1da25f0cbe10fe534066808a8a9a6734045444bcd979a1e5267cccf90f4934c628a867a9a5f0ab4151868a9a5b299c3008a689a57261c0d689889a53230424d88c29a4f19dc24a840b08f9349628d85f50ce5348e47d8d1311f1348646688c10d6e230a68fc3b1093d34760aa8270960319ec0c8869f03192c0e5818b0117e5346e07486749a33187c30e868c9a2f13f41a685129a2b10ac2188baa9a2713043384c11820a040c5d44bef833a19f25edc433086a2eaa5f4c26b0cfd337e1578cde97cf2ec41a24bf183e22702606c67708fa1be423c4c0f882e12542444bdd8a6a14c45d54bd9840207f43454be5930e06e44c44bed8ad21c3c2b24d0f9a1e2fb45f28bd9183220a45ee8c0f181a2fc45f38be917b6202c4068bef18221f043df87fd0ff61e443c98079076e19ba608c7990f5a30443e087fd0f460f3c3384c118f761ea43dc87cf0fc61fac3fa4c0d981a1f246088beb0fbd303e6088beb181e1f8c3fb8bf110192fb65e888529a1f21544314be397a2214260ccc1917c62f843fb8d0f181e1f925f1c80917c21fac3f94be19a1e1f843ef8bef1a23302c3e24d0f981630343e54c0b9816343c6888be117c634345f64d11979a1e5a687ccf90f4d343633e86750ece01043b24d0b920e2f044844d0992822efc4a14d07929e140c4a84d0593fe32945004d038ce629742fc8a5e9a032a1c66d8a84980f2a9c5e48aa899ff2abc5e58ab0981f30343e78c0f19f22fa43d54c0d981a33fc5e68c0699ff33e43d44bcd8f221e4c5e6805f0cdd2f464238bd10cf210dc4244cfd882211d267dcc6d0c2133e63d08cb30f4533de0de813b03b92c3633a80e1161a039267ac67b0afa19ec1a984f50a2533ce340862308be185a678c14f02e204da677c677082219dc31184b708f533b61be847e99d711ec33b4ce9882211ea673c5ed0bbd33962d0870b0b45338e239867699c30b8c3404cdf82aa099a66ec4410ce52f7e5ef842f0cf1336e317867699b30f9c5d74cd785260a643454cd5879619ba669c27904f62eb2668c06f00e22ea2667c249048e2ea2666c5210a562eba665cc3503153326178823305d1331e1ff84010d1933162e385c30b8217145d783fb07fa1a32655ca410b92290a5c1c67f029a09e45c0c2710d6209aa648c1bf19212db622684490d1931de22584510d1931ae5868bac98db14fc6364aef89ea2eaa660c53d09ea159a570c6af01cd2b8e5718ae119822bbc635867515c600b4018802f0cf619cc5708cc10ce219bc63b85f115de2ee433e8c6903360adc5fc8b6d0cfe2e0437d866f0cf615f433f85bf170632ac5d74b818cde19ec2be8cab17022eba5bfc4f70a2532560cd867c991721ec4464cab98ea32ac3374cc1805a19bc3398c77005e19ec2be85f100622ee45d88cc10cfa089c1118671074a322c64a84f916fd327e1168c9e99870bb43454b7f8ada2d845bf8baa998319bc3398c770cf615f42f88671074a0f1c27c83e50a2a144c3838bae96ff19ec5be8b7f0a2532fe08c8678997b19d463c86b118a52d96157819c96c72d8c5b283de997729c45e28a72997308cc1734cb793aa08144eb4cb5837e0b8a659c3930ce132c64d589bc995f282c5e18a0c99532a446544cad847a0b7264ec6cb05c92db66478b6d193932ae5b28ca297032e045c18c9c9903320454d4ca999022a62653c5c30b821a32652c2270cf9328e1d283c6994318d4318868c993f0bc41734c9d8b7a19fa5c1c67b17122e2c2884b818cf62e045c18510993719d4132826301cd32660838677192f12542474c8f991e19ca64ac6730856101421f4b6d96da19ca645cc8b0cdd324e1d0837499230bc41704c7f863231fa647cb7716e610f2646c40d175d322e2be8c7718e9322633a8c53190e0adc2f884f90bc52e1e0ec86bd03b52da65b48b86990f19d41558c52990b290413e8a42990715743464c81952a2f1c54b4b6f89ea)) (q (ReplayFast.packedGroup 6 0x4fc5d44ead93e608744fa4e8584ee3a12755c4db0b4d3aa609281230d153a9e2028d7a9d2f124c74b4e9d9d3a19fa6d2c6e51b49399624a8e649d4b10443394ea38ce6049c67486769d431ff43fd809501362eb274fcd7b17553a760a98b809d372dcc6754e9981f22f1274bc4990d193a564e689de9d2701646cf4e9193be27aa747c923028e2492746c0cf18e12d565aa8b4d1a892d5e6b58b571ad93a2e68a85dc9d1328a451c8a489d0f299c1598a689d0b09d43454e8396a62d746a24e81892e2eba73fc12d0d1539f633985f10822134c68a8d709cf7113c6b74e7986f2353273bc4d116b139d61a48be69ce719ec2f584db16b335a45ac8da69ce317ac72b4e6f8cf60d4c2fa8d689cdb0a841474db78cde0e0c2598db69cd719e4091812918ad2d9e6ad8b6719d539a633783e506fa311a72bce451cad399e33984110bf2168a732c4170919398e2f385e29cc32e5c3464e5f828607fc0ee4e5d89b2166a663c66f198e39141a78dd69cb70d345f34e598cde0dfc1f28c46992f105c64b4e578b4a168c26b840f175d39562d18b890b39394e2b8857b194d39462078dc29c9f134c6df4e4d895210b42534e4b8716125c724c48f0df6122a6abccdb05e2355a723c0ef01ea3152722c5c51c87171c5d74e418c46355271fcbcf0cdd2b8633a8ae118a534d611a8d349c7b04ec6d64c9f993e1a02582cb07160a372a71dc13f1b5938e60598da29c6f09141218ba89c6b08ec719c2f105d138c6285850f0b392e065c0867e9c5f08642bf867a9c5b32dc4ef4c518cfe09dc17d8d86979315ec5e484b518a1366e3378d9b0d46365a715c05d1b712f465118a34979b28644fb8bcc982727644f24de79362272a6f6c9b1138937be4c689a29a0f341c4bb4c2d92c625da684c96312f9342e6858d089857231c46c4c27918e237a6f5c89d1161348e44e88b69837306c4464df390b221ba611cc2310d137de42c88689beb37d46fb89da9beb37c46fa89c69be337c46f989b29be32fec6f889a497f72fec691898e97f7341c5fd89789a0f341c6f58c27185624aa683cd0712c937ae6f58c2d1bde23c26f5cdeb1bda236a6f5cde91bd623226f4cde51bd222ca6f2cde51bce227a6f2cc1b1bca223a60dcc1b182621f260dcc23183621aa5a5cbb3159e30dc5a54c2398462f4442d4e29976601bc02d80ff00ad313e2578bc1189d389e25a8bc90b0617ec315865a9c4b19243234d018cae181a603c6570bad340e32b84569817195422a4c17982e302a67ccc170fde33e468188029847305c6118c070fe132ee65d8d009bf337e46804dfd997637f2711cdf91bf9388651e8a4e9c3f28fc5264e1d947a293270dca1f145d386650f8a2c9c2f27bc5eb4e1593a62782709c9d113c138464d589be9c1f260c4cc4e0d930a266a705cc1512dd2fde4728bf69c13239c5fb4e07917e2342702c8bd11a1380e45f88d2983322544544d0f9a1e2212605c7ef1845305e60b8c0b0f8d305e3e187dc98672a7c6194c21953a30ca614ca9f15452f8e54e8aa29c0338044384d0f9c02343c4394c25984a2172700ce0117c630a46108c171832209a700cc2510c137fe612885e98672a846194c8195263202680ca831a0137f65408d009a6729fc6994dfb94fa34ca65dca5b197537e652c8cba9a1b295c6864d0594aa3432601ca5318052f5e4fe8bd6980b27ec6024caf93f232bc6828a04995f32bc5084df7938637d64d78df3934237c64c58d2392ea2fee6838960982b24c460a4c1d925e307260fc92d183d34264948c269a0f30ac6838d09124e2fec49b4d099a122512683cd0712a52fde47b8bf6986323d46184c2f91e630ba685c8ef185930ae6f78c2b1a1623b469188fc9a17342c4854def91ae37b64628deb915e37a644d8de79116379643c8c1390ce306e5e888569847200467c4bd19a062f446118c1b10421ffc6094bd197a2212a681c7ed180f1f0c3ec4c098eae302267fc755181130ce6198cff180e2ab267fccff156930ce6198d03180e2aaa681ccff156532ee65d8a6f1a06299265dccbb14f134366868a6d1a06298a686ccbb14ed300e6018a6b1a062982601ccbb14e92f5e5eb8d0514112f5e6578a14980b30146828a06980b32bc5094bcd979a34145014bcd995e283a60acc15179a2fec49f4bcd9a12253260acd0712b5307660e8c1517f624f260acd09129530766838958983f307c60e8bfb127530766848948983f341c4ab4c27984e307c5fd8938983f34244a34c279a0e25525fbcbf7184e348c4824c279a16244a618cc31184e348c4814c279a162442617cc2f184e348c4804c279a16243a616cc2d184e348c47f4c279a162432612cc25184e305c4128c1e984b2f444274cf999f2309460e8c15104533e65e8884c9813302467c8bcd180a2f5c6018d0c9bc7104c33b4de186aa2f843374ddf881211946bd4c3f8d020bfc61f4d1d8cfe0bfc68e4ddd8bc20ac433e4cf1976e33c265cc68105e232e2648c681037e0bc464886b505cd33166488680998f17042e18cc71989376e5d9805b0382015a6eccbb5019602d40534b6f976e2dba649cbb3192532660808c9895ff1a04311861295f32be457f81f49baf19bc1e386e9188937562b386f50add374e33c8cbf0d6604726e8c67708fa1bac23d4dcf8d020b9c35a82e096c72d8c3384dcd85ca) (q (ReplayFast.packedGroup 6 0x2cce59d8b329eeb090c7ba4f4782d608fc7a34fcb846a06f409f8cf09aa3354433c4fc988ba0ddc1c48d4c9f8f3d7433484de9be737fc6f94fc59a2612f462b4fc38af20e942b54e2b9c5619ba7e0c50109fe2eaa7dfc6391ab13ef611f824117513eee1c184db0c5a153a7dcc4db0cf53b6611f8ed89f6f27ac6024fb5819a3ece01f8d909f6338dc76c4f618a5e3d827d7c07717513eb6722840f0b3d3eae339834b1e853ea62048d7a9f4f1a0418c8ce09f4b18ac6b34f618c4a117c7b04fa386323dea6cecb33175536566ca86a91b39356e11c823b175138d67198e3504722ea2671c67719c6356a780c677096e10446718f0096672cdc599845b1dc53e8626d8e6e9d5b3ab470c4f93995619fa7c6cf8d1f261a2a7a0cf410ce93e7e4ee8f9d9e7a279c6574d41895a35027cdc87518ee21da7ccc87501fa21da7cbc5490a9616727cacb77175d35066a087031b613a467488c049f27261c7c589889f23133c6df4f8f89aa36fa7c6c989130e06cc33e4f8b836e19f2609cc1317993e2627f8bda95df13ec5774dcd8d02354c3668dcc9edf19d40678f6e9f0f3de45d584ff0ac93e161d3837908ba3dda7c1c4110bda16727c0c67719b60eec1dc8c3b19c71bfc6714e859d0a024c04c8cd296432c845d64f7f915a34a445a88ca9e4719cc1a98f229efb1224376848c9d13341479d8e889ef715bc37985649ef314dc29d8baa9eef14ec1c78d4c9eeb071c09d81631db13cae3118f2a9a43233c69088ad1169325633e8167180135466a886a918e12fbe33e8bef0d7e32527b9c14f037a38ea6dac66f096636d278dc5331e3536d6337857d06a636d2665c67b052e332a7b8cf3b14513dbe1558bf29edb32cc7af4f6b9eba3d6a7b4c6bb03b13d9e14285c90cfd3d960a18f5a9ec738bc2ba81d89ec318f430d4f5f83ee1afc0fa4f5d828e137433d4f5b83ba1a8c0eb4b1d963a06c45d64f5982862eb271fc05f1c7d3d5e77e8bb91759332e33d816719953d5605a8dc69ea72ee45d74f5189ce36fa7a7cc0f175d393e27a8e4e9dd33ba45d54f4d9c5e15d40ea4f4b8a8a017c0ec4afd86020c246af4d999b322bf46cb4e6d852239b2620c68102023102775c1bb00e6088c7754cd987ca33626a1c6711a861bb46a34f498afa15a27a3c1bd02a638f2591cb2317593d1633984110bf235aa7a1c673082217b46b54f41808219f279fc7eb182d385e2698d109ae719ec6c686c71ae537e60e986c903a934b66968df89d5b3ab470b4bcd942e3ab45e64c039a5a300a657cead195d37fe6f18dfe9a173a3c6854c1f9d1e307a60ece8f1839382e7478e0a984b378c6124e019bc638026f8cc091d1e378c6f889c49a0f30246f18e8f1a0d37a66f18c091bd12fee6048de31d1e2fec4d14c239812378c6114c1b9bc6302460d4c179bc6302460b4de59bc630246f288b698333c2460c4e239a5a388a65dcd2d197537f66968dfc9a1b34b46864d059a5a341270dca171c35386650b8e18980b3ab46024bd79d5a27c45eb4f3d942e286a79dca1714393ce61d6853f0ac93cde06580cd17513cd644b88a09e6732942c5867d02aa07ca798c49718193cbe33d81ab006a35ca796c7fd07da1fea795ce450b453ca626a85a69e4f19e4067812b1aa13c96339834b1e4712cc6b54f2194823bf45214f1f9812378c4328c1a9e3b069c0d4868a9e3715d42b34be786b20d1c5f34f199a5625ec4ae89669e2f26444c98d2b12ba30b2785cc811bf632a47854f15890e1bfc2424f1388c219da788c5f11d153c3e24b838b09113c362e482870cfd3ac66528d6099ff0aac15b84f91d0f17ac2f14d0f89aa1672784cde310aa3c246874de3903a378c40f4d2d9a5a19fc7438674981319cc6048de119fd3a3e7478eb10cf53ab64fa89f31d5a3b5c3374f0b954a30ca784cc251c013c1e1d6838d1a992e1633d834d1a2e2e146984f058d0218ec6254f03854e0a3a780c1271d4a356a77fc03915c6364266fccdf0cfd327e34082ff193d3bf62e985d1175d3bee07d803d19793be6109821b0d153bde06780d10bb93bd6717820f1ba92d9633e815516c9397e75d8e5f17593bce659839103e93bc631d861a9ddf32942c581fa9ddb13342728dbe9dd7083c1054ee989a61672773c6711dcb0eb41d78baa9dc72eac20c8c589dc301fc03e81d49a8b19cc5d58d15080e2d5a5adcb5116b635126a4ce2f041e15b25a7cd4f169e35225e7cbcf0706076a76fc6e71b6939461f483eb0d1933ae67586e71ca13b76154828e99270e346494c758cde12cc1a98c749ca319dc24a8e5099d719dc24a840f19d53b6e33a803f0cea0abc05b80cd17e53b660a88dac9daf161c10c867a9b572db46d54e9380c23a4a76ac2f905d60ba26d3c3f107de1a326d2cda51b4d3b4e1c884909da306bc5d64e8d8cf204ac7464ecf90ea03ec43b4ecd8cfe02c413d8c6e9d9721946fb4ec985ea319a67cc677092e0e046e24beb939227726e2c6771b861bdc6e24c17982e2fac67c4ec797c20d4c6cc4ec5975a01740ed4ea59d4a19da761c9911d83259c4bd4aeb90ea111c43b4db99b72366457c8aeb17593afe52085d314853af66dc8aeb1b313aee02e8203170d2fa633f8be90d82361275cca25146d3ade44c88a09d4f34547534eb58cee102c2578cea9d6705d40b78ba89d63248c26e89249d5f) (ReplayFast.packedGroup 6 0xe9c1d48baaa12b0bc46e64c8b9916348a849c57509f215ba848c58b1dca15aa699cd051a65423e0b18dac97d72fac602504f9326413a654c3a3097a36ca82ac31920a9416e69488ca96d72dac2a74ec39d86416a750c4f91d0d41c63fe87fb20e23a82699ccbb180640fc6998c29195230ca846ce4b1cca2eba845cbbd17c9342e2f585e0985730ac68550898cf2354462b80711821421e24e8daea10b1a0408083192041347e25e8d1ea107305451c50558446059482a50399ab640e2615d069185542060808cb49f53116c7d4507f92be19ec33e89731a5637ba83ec0971d0941ee4708c30a0f329047468a429b6711642558db296432bcc590507790fe412a701ce030d01408e0e89022a0eb0dec8364fb1987a3ec45d450739322413a78dcfd31e3541c65de8feea0df2ffc722506d88ba3c1a6c5c1a51b1541ae64588a2a0d3322c6f55067930e26245a985250d19419660190639a6632a2830c96912f5417e4bd89c920bb264482dd04f13693c5e78b904e9943328430d4f0b9ee229ec7854c2f91ba30ba591c1fb15f62c8a785ca39149234147854dad829e36b2593c2f9164e07ea82ccec3209d3ea620c8fa8984b30945d450578c4a3bc282ac1cd042201cc105505389b617ac316859ca0a334ac4ae4def985a37ba640c4b51acd37d622d845d1755378e27c85e499fb19dc3168cfc9b6319e421684631b61375e1a783e71bad30266898d509d1f19dc3168bcd8822338a7fac675055619f2761c9730cfa19ec4af8d2b1d85311e6088dca9e2f25cc33e896912f63c5a817c4d9205d3b5e5dd8baea07b40f476b8c469a0f341c6f74c9388ba324a69ec12918e5309661e8cf09da319fc5188a371da137ee6fd8ca89f8714b42c58fc2a07740ec6124ff39fe634f481d8ff5179a3a3c6048de31bea279278fd03b1a7a3c7a6f7cff31bdd38467f98e1099633fcc6584df19fe634f481d8ff51be1341e69e903b1a0d37a669e903b1bd1308e69e8c22983734f481d8c1a982f34f460b4c8ba076322a6f2d03b1a7a379260cd03b18313c2681d8f09112a22aa81fd03f190132a681f8ca8a09f3fcc4d3504da076224a825d03b112141267f989a89d0312547404ed79dae364a5fdd03b1fe634f44b98bfa9e1740fc6fe8f0aa08f3a345dd8efca08b188c33b50439d1a362273ac3591ce9309e6138c2ea08317b42f04e4d897a11647264ae795ce2bc465e4d3f844a34fa81fd03f0cfe2a343218a8ea07f2a341838a8e9a4322ec6904e479c8e3f645ec503d988e1b8c6224e9b96f23a6a81dc8871e26222281cc68105e207146a950218d0240846e5503795e22eb280cca45139228dc4ee9018a06b277c81250339ee228e2818cde11b2540be2e285a4982730ac6854ccb8cf62eb401a8cca9bc337843394e2980ca07047144ded9bda304a816c1f90d4e07ea815cbab1ef236fa79fcf3f1a7b34f43384cb5860632d2814cbdd1ba9409e79e897ea04b3edc744502380ca07ca810c6d319c1407e1c885589f5f3ebc111900e9eab19fc71b81551ea9376671b8dd89eb33d6462a8bad19a6362a80ecc2f1196237280dc1bd17512c5658a8baca0333e745124c2f9fea30ba685cff51a1530c67fa8c309c133fd47044bf79fea2fda683cff51a0d2fee7fa8bfaa02f2eb462a814103b5405633f81551a3a2c446e34f278cf20c5c7935013816e09ca57dc1fb15f607ca808c2ff060e357a807c20d0376082a62dc6810a66316a806c3a30956129a75bc8cd1a4234a475b4e8d9ece3c345d64f278cf23c9c3548e8ca01721d422788769eaf3c347ab4f9596ae3e546b65009853617dc33d4ed1995629125f2c98713122f9476850079dca2eac27d856c977f2efc5d74f579ece3d5a802cb111b0d3096612886d10fe224444b88a0a00713e42ba8dd4a0032f5462c4fff88ca119c5d54ffd930e33344c44ffb9ff635ea78dc4f91e353bc622f8ef098bb317433f4ffb97aa106433a867f055e371a62ec2af18b93fe661a867a9fbb19bc7ee86e11cb13fde339862d1e013fd64758fd111d13806700886510d93fce4cf81c313393f567ea867c9fe3104426d859c9cbb18b424b84951c8a39745d74fef87e60fe45d74fed99b60b0c6af4c5d8cfe0c0462e4feb8b3e1c242d14fe98bc61bf42ed4fe78cfe337c15781550da236227f2cc111ab6368a5e5c63f17953f8e31d845f0c46186a7f0cfd318da15927efcd130256122a641c55b190535861ad8d609fbb19bc1bf83e519a93f6e5228d0c9fb303c407c8c549c3710c472d4c95994a3252701c6211ab13a2e2f68e8a978f189c5e34e079c0e380c46088c311721adc4564c1f9ab60bc46e74f3b8c461672730c5010bb92e8e5d18e60973316745cc85a09ab31a046aa87051ab13f3e0398fcf1b612d4e4c389891a5614a433d4b5d96ba2d4c6a34bd797ae3cea70ccbd71c3130be6178c1e9c0338044414f3b9e76386a60acf3b145532be65789d913d1307660e8e8f182a25c27ebcc1d12d93cf660e896a995f32bc79e4c0593da30127d7c0751f5d3f5615b86749fa70ed43384fd18ce612dc33b4fcf876619c27d6cb3f1f593ec65688fb09f2313947c84d359a762ea469a8f729f7716147dd4ea5824e3a946b64fcd824e3a946b54ceb99d619da733c2971ccd345e68b867a9a4b349433d4b4b95922d2a76cc1711db1)))) (q (q (ReplayFast.packedGroup 6 0x19ec27c867b0aea188c299867b1f4219bc78d8fcf09b610442d38e731f7236945c58b9d16f22ebc1c08b6a973b136c31184110b4e14cc5ce8e3f0cde389c6778b8d041e424a677ccef1d8d389e3118e2709b610442d38b8b0a662e741c08baf0b9a2e5434686230822136c2d38b8b1d6a2eba7e7c6370c353c6e78d80730cf212a42168fce973b2e542a7847f173a2e446264c6f816a31ba699cd3318123c52892c3811b5d40de58b90369f6701c40198fb298f319d468d86a118f1448e89184ff0bc5448e68a85e0a24319c41c8858b097a0ec46a74ed795d63b5c767511f98220ba2697c53d0a7e31b468a8e60965b0c5485a4b2f965e2cb469790b49eff040433b88971efd36ee0928dbaa19f19cc20885ed222a3454867511d9ef243ca88dce810ced35560df8d54a2331a0460890a0a22f28c42d78a32a22b10442f68e549d4b17b47524d5d84ca2fca7dfc6391f7e1c046ae4f6f97aa3dba7cecf9d196e2772850c68121423382584cbd5016e12127f2cde1188942de17c90b698030ddc1c38d4c99a7334c6004b43968a2d0c7f78670a06319ec0b39030999336c46644de58cfe0c1c3224cd782ce335a823d0470ce9438657790e0984f309c33b4e8f9d1e19ca81ed03d0cdd3a9e59b8ea69837306c6f24fb3959a3eca86ac53321a943b660d90ec9adb35b43394f558a723d52880cb3b2201404e15790129603059c5804acb95963f92859d0b30cf932ee65d8ed0a01b12f48064ae59faa180a64ec681193a372a650c6811abe1c4c6aa4e9383a204140378e929e0f14fc7834c2198421232678c1cf19e137665658dd89f7f3efc3404ad595b22b547674adb95be2b6c7674e638bfa398a68ccd1919412c6e58d8ae51611395e3118e56a22730d46345111969e2eba58acd1b15d22c52634c67d18d21a846b1510f8bda40ba886c4b91acd442e5ab8e9aa20319cc68a85f1220144267ae81d4a20f04ec0ea4cd382e619f283ec03b18a53a16742907d0122334a882c6730cee104422f8fd119de2d5c74051038ce612cc7a15101880e3c8a753c4151d4d43fe07b8bd29b6736cc33c504795c2346c01d904695d3346c5748bf2a1fb080c0ec50fb8822188c72a50f980b6076a87bc217006a405a87ac4110c46168a5b9cba91e6e00fc0764c018cfa088c6004dc782ce19f2802d0051b8d2dde5bb8b7317a543ce2698f509e0f11ac7834c4b8d02117c31d8c4a9b6319cc18b86790ce20ec433b84a91b6143c671f81d8a1df3da433d4d758cfe35d45d650ed9bca30ba5fcc5a717f209f45c04ebd9d7a3152635caf318d543ae0ff81491ddd3cee2088f3aa1d331b47f14d33897a3c52768ca31144e28dc7688a4b1a653a6e5b38e9b175d439e3628d7697eb1a0417f8e371b9d4346868851d17e933c61238cf0a0533f0481450e5975231847d9cf371f653da67b481d69d6f228445d8eb69e9313e47a44bcd8cee12cc5e6504197be410284cc3a52131438e0798674a1c32eac7728e5aa1bf19bc7548d9aa0b7055457d4b23a0222c8a6f2cf3f1bfe21b483b88a31bca416c33b50dd8bda177286dca310b6228ca613cde9184d43660da8bc4a19b1a046368d549d9f21d443b86751d9e433286bcb85175d43560e181ff1eb5434e62a8f5aa1a33a5c28f8bf49aeb334c0a58d86a18314948604c8d86a63372861cd13218539361d88e4ca153072c8544dd19962384a580c29303522c02823c0af175942f685e904696eb2bac8058bae9cff04a473f4e8f8cee3a3c208862d0702339472a8f949f4319ec2c28fa10cf53fc63168ff09adb19dc2058d6d16ea374267ec38319f940be72285a3205e323266bcf1d19ae35d2867cf950b453fc62fa8ff0a0270c140aa9012a19b03cc5d650cb8bda1672864cbe7175d431e14182810d153f9605480ab1fc943165d68c350076068a6d2cda50cf5430e5ea8bf29d97215476550158cfe0bfc80a50c18a521a3285fc40d0b8e168285ecb5516b635c285dcd611cb542e65f38baaa16f0bf4345506f8b82170c83750b585fa34fa765cdf31d96412a567c67f05fe2b3a5f4c67f016209ec5f450b3807606ac5f74c31919630c2858c49719d9384668289b5149227247084db3874636ca857cfd11b3541264ca9048a15b304c6948676a157419c5e08f8c9f733ee46b450a982de36b27bfc8a11efd30ce1c5848ea07f40fc6194e91936a3a42613cd29184d30164ee8c04a14f3f5c4bf508ba1163ff2612cccf18494296653868d0be61682610c6ef091d2f8e5f18c20a0470c0c81150a39efe30ba7f7c7fd1fde1fea850c6d51aa5427e60b8df69807265482650639d02370a806c459201932ee5138a371496341465d903f1866418c6018a45148e32145108bd09a1325746844e1193ba28e47ce8c14983b273c4ef4d099a12413c4b98c2ca06b273c81a4f558c7a186a567cacf15963d527f2cad3159e3f926ecc103159e3762704ce0918392fde5fb8c1c9c1738247054c2997ee382a81fd03f18512f8e81f8be2a0934124708509da09226ea826d04913713806700904c9863238c618504b9102412a84dc3070c8619fa7d7c1651f5d40e681c8680983f307c3404d1f9a3e19e26d9cdb30cf1375e6eb866e996b32d43404fad96863eb2654cca90cf141d629a907499270de46494c6f98de19fa748c9cf1d2142662c5856aa12f) (ReplayFast.packedGroup 6 0x2fa65f48d749eab188c7aa517fa2b245f610b805b20992d368538f18a2bb259c8ae4b5196a22d346b7517b85fe08b46e4515d984e45728bcce2922b135ae33984111ad545de34082ff047a37228bac14505e207728b9c2211b4141360a282f103a93c666018f19209945c64e089c8a2df19fc1168b82a2db0be41768dcea2d744e444c8eb6965f259c597503d846640f28b4c1bf04663324662516799b6188c89b4edd819e3b728b2c1291aa131c668984bd18e1424e0b680d32125360e33f8d890daa360a80dc1c12035458e717820d0ad932062fa86290af632025e5c5ff1795452e66d914a9c833904340516181aa19d282dc2ff20b53ff67fe867b1a5619f25f2cbe50cf9457e84f9068a2bb41348adc97312f532ee51c8cbaa2b33ecc5d44cbf9fa212a465f4eff81ae3bfa8abc31704660a3a6b1c67d034e08846b1515589aa3b926b5c6730bea35aa821c5b12085412e5ef8d8e9e7f3cfc82588651bed454e33b8d292039360666d862319c1438e87180ad1b012e365c68674a2a331540ec514f8ce21fac7968c22a29b215460b4b8d840607fc5c6511f90aa37aa755c5f51d55440633b83830c5a2f32706c67b06a615f46984c17982e412c432909ea28f30648a34bf79e12348c703913917ed39d627e8e74a09b265c826509d932e42727ebcfd71c19309e7eb89809e7b3cf47064b2f9e7a2602700ce011149348e70088a69e1338047844f1f9e3e348a6f5cf1f1bd537ce78f88a29e7f3cfc6f94dff9e7e37fa60bcc171be5335e66b867aa27744ec5d54cc1841e3302621cad1188540f60b3903ca12708ac8494b2996522cba7e7cc611f9d306e60d8c2699fb33f433b4cd582e6335282bc53320ad2dae5b5867a98030eb46004f1b82c63c6a624c1bf18913ece0b48fb29d4f2cec7534d959b2a19ba5bfcb7f0cf53b7e76f866ea287450c3404d8b8292362a886c5ef0b02443259bcb3722012c06580867a9597032c5654f898822414a879c4f50a6e43ca63ec57118f9451e703914697ef41ec5fb5147a28e2fda882c5f109f21772856cc171bfd44e64568d2922713b2e79f8dff1c023c2444b88a51c0e382c7658eb69ce306f47384db38cf212f46d94de99bd242b287dc6770ce643ec8824fad842e188c0ea8f5d028a3e0a7b2c1ff1ec937062578dc096f312c46e04ba5974a329a5b8cb7116f2123a869c1bf21a5311e62386809caf188c72b8baf0e123eb27b3ca41148617447b38ed70ce53e9e34081cd1f4d30b68a18db1047a0ba2827d04f12e630b2771c12f216939e673c866f05b60b4416c82cd0a0613e433d8ee30a7e19d433b8f89042e3f8c33f82af21fa40548598b1e9f1341d43384ee39e263b8c33c8f891a3e19c2771ce790cde0b5c16d82d105b20b34281810509f219ec771911f1f6619d2771c67b02760b6c16c85031b59441e10b91069cf339e433b82d105b23c4c33a850109fe3f043398c591dc62f5466f4e798ce20e3429f8671074a3c4c73c867698bb19fc0a88c5c9a8319e42168d40a03f190480f514b8c4642828a4c167019e40f26a0c6790756350266ac31b1dd53b7e76f8cd4972f2d0459e8b3f172e16a45c98f570ba933a633b84b319d12f4e33985ed17a541464b9867d1c1a383c8288f3ca28f3adc83d514587e236ba5bfc5eb09a62dfa8a1cce10dae318a67dc63b08be2ccc67d4c018a7e300261fccdb0c46373285ac2b521692b365698acd0d02090c61f514189ce40aa814d0750af240a2706ce0d12e625fa89fc13915b137de79f8df697370174103821303b530be2c48e9695b32b7c56c90d29a4b135c2e2912896d72dac6924f7f8cf223547bf8c2ea0ef21b483b4b8f97b23d6a5cfcb9f171e2e6c3464b1f8cfe2eb462a814d03ba2c7c5c051138cfa2b7456f91129b172b7c56c8d8a98cf1a2c63385c9218e19fa651c66f19b2328a567c67f055e2b3a89ec68105fe08b46484ec782ce3b1a89dc4e3099e40aa89cc8b9119944de34082ff037e373a646c5f11919449e893856b0a763f0289ac4f9224d2fd634081bf17e9327e34081bf193d40b611081fd2059330610b8e2f0cf615ac660853f1f713b5e8058ed6a227088c8894e3d8a024332621c57d0cf6310c71e513386f23c1a6aec2631ab944c6723907c9d0f13e47434ba5974a0fbc8374d8b98aa05046c5512f8a6644ba6f1c5eb1bc544be2bc856a995b32b43404c9d8d020bfc64e4b03960638e2620c68118821b3464e4dbd9b7a19fa738c14f1c7939d673a8e709f7f3efc340511da23a19d26b5cd6b0ce536f620b867f0b8e36f288ec2af17e53b4e25e8ed295df2eac577911ca25b3f545744d619faa358287fd0ff0d1603f45e9512b9e823f545f951298b4a1be42d051278ad21c442b34c0989f217ac2ee4eb588663ea2728c3e507ce39443138e70a22719f40b291129fdb426c7f64b958bea10447915095a12a1a02624c2f118913b1e14b8f02a1270a5c76e4b8d9c8e411a585c2f1037e2c2a81ec29705560a3a585c30305d12c4e5898b0b18f13f967f2903c96232c5c5888c789feb0a5c7fa828e9ad70d4c6b54cef9faa2fba713c2f11cbd43f602e90fc96d71c246984b9da1a234c2831ce3f20c52e2e1048e2f1ba93ee67728aef0ad139ce33f82a7047a34727e7cd5b175230f478dc13d1b59312617f8c48995b0bfc6564fa188be)) (q (ReplayFast.packedGroup 6 0x3cdc7ae8fd51eb619f40aa9159007e19ec26984d7173a1ad4092810b165630ea5ced0891f8a04b45ce838d1932360c6c781bf1eb6080410181fd15b2467c33c8fd9206e2c5c79190de9933467c33c81011e2619c45ea80b1193230cc7a990d2973b06fc7ad8201040607f456c8bb11e26467c33c8bab1af62f546c18d8f1fb240dc58b8b3721bf437c57190d2a06b388c4da903517c542b63f590ac9b870f541eb848e9877391c65e51d390aa3cfa6e4c67f233e19e435a8c9f22ce06fc17f8dc923aa17b42088101020a040c7898671222a168c33e82af1c56337c68e867b17aa172c2e784f91902385c62c8ee523a634541c68b09097e471c2c485710ad62d8461d8dc308762e728e9c67f233e19e435a8c9f082217b48b3867d055e347408181051c5619ec80a81bf05fe372470b8cdf09f23e0c7ae91d300e230942ee51d39e2610442f6867b23a619c45ea8c591dca19f427c85a30b96174c33f81551f063d7488a81bf05fe4624598838d19263de45b08dc3179a125c88d8f5706a22bec57c8ca516ba38bc5b55189a33e19e478984110bda474c5ea8c590cfa13e47c18f5d222a040408281030ce22eac85c90e117622d248c48baf184a12bc61985df097e3f1457280d91cfa1814605845296132f545b18b09091e16242498ba29927324c7e48ca50b162bec7ab4b6396c62dc48884c93871a35246498d4d1d7a076a885cfd1221547568cf86790d6a04140818eb30cf937661c58dd89d673acc7754b63892e2d8a8e9cfd116ae46228e8ca511a093e261168f8896ab17c417f8dd318923f447a184111b020d441a68b54a1733f0485c51cf96663f0468a90b8a39b105c6078f131a65472e5248d0c9aa719e46e98d5300e201bc6ad51c99fa63db26c6cd8d0cf530262c584f9181243cc788842b075a34de69b8e8908623de2685c67b042e4422895c0cf01a217727b7d0e121723d04740848917aa3dbc8958d0a986f10448cf8679019e032c79b9041186e016c2d7910897372e6c7ab4f49874a3d228e3c4bb097e1a328e2d0990782440a708ce111bf5470e7ba917ea3832ed405a912b21c146fe68691aea37b0d347e651bb97aa4472610c10107223c4c64c8c21186631645d7847120da44ea8c5cf1720e6462c60951b994423ae27edca25149228dc7ed91af9bfa46ba8dbce7b19792d566fa918896b72d6c5aa8d6ea0db14ec83650b99dca42e26c2cbd51faa36128dac6790196040c6a84fa58aee12d47d24e898be213e42ee4b778ce612cc5bb8b5719d938b62a39124a13b429c4b3909d12f63ab48398e1d1c5a3a227d4d0f31a2a17d47e68fa9069a2bba8d9cfc11d15313e66d8bcc9e9f2ecc02d9123222e44225fecfd10ce617b42088fcd16ae19042f6841117fa43cc1a68e811b3a37d4606838f06ee3d3a812ce1d136a388c60e902496532d34594517f959230dc8bf4ba7974e369c6275035a06a37ea8d8cdfb207d46be6fd8be2a35b085c8264d8d806a06ac6c651ab90aa305a785ce131e1546a68138e1318063c2e7568e951c3a3edc78551a7827e3d6a7d9cead136a387460e8e899c463edc7448be29653388c74a9025a04a40fa744ce891bf5468674a9025a04a37ea70fca251c0932be4ee8cae97a32f445234f719ee2387a702cf7114753c267848e04983330647024e079e12381a711ca7b1c4537f653d8dfc9bf729ec6fd4d4d9c7e3532715cc611c55435e21890d6a21333948845141a2822eaa821d09b20852b8657091a0960b2c143404cfb99f61a02621cad3188546068c086749eab117c7aa516d837e45b28bdd17b0d013b1e1158ec696572cac5944fa18bda3e827a5c1c31e9536ee1888dbaa227444c33e4eff82ee3bfa78fcdf31e3d30062338c009ce3058c7384ac995923eca5a6cb4d0cf937ce79f8df2991b323433951a597fe37025f4c67f055e2fa28d1ccb11c292e6e5cd90c69adb2d5c5b38d6d175d46866c78c5317aa344c78a4e7b8ce60d4473d4c5d8cfe38dc62e8ba8a33f19cc7268670a21344242d14fe599b23f92715ce7122b12be657c8e2aa33b3fbc6f54dbb852a0bdc10d8dbaa337016c5c35199982231228cbc4f90cf6452433e4e5f8c4635626abcd571dea397a8cac0b504e532e634081bf1971464e44b8de8a32319cc7268670a1af19ec2f88be721ad2efe7d98fce95d72bac8058bbea2b721546fb4f6d8b1215c42b44e2d938238b261ccf751872456264bcb3d168a3ff4845908d192e080c84d8f6ca01f088c0b2900e9c5b38b48ad89cca13b270465b8e12a2b7456c84e50b5862642d285bcbc3216d2d1e76b8c8aa3172d1456f918a9af335e45ec4add80c6080c7af4e279f66085c0df8fcf1596389a889c149222531be33f823118dd32ee33f822d1a3935560e18d54982b305470e8cba98fb162463e4adf95be2b745f24b3d967a2cfc7fe4b45968a2d1c7fe518f837e0bc412e829519720bf45c74bbf977e3b3a8c6d0d302823b3a6f6c9ad196e37b25b1cb631b85462e8388dea9867125c6194eb19eea4562873c67d194a439c7585185a30a22d28c4cfeb1caa3a6a6eccda71a9d457e339885515d6457a582cb051bb1461e7a08bd51b1d322e6459152a09f413c4da518590aa37ca7fac2331fe933b67408ceca3070de46715181977a03cc2294ced99da2eba6bad073213944268948cdb2211) (q (ReplayFast.packedGroup 6 0x29445108cb7135a28cc62c907d21ca10c433882ff02aa3bcc777919f215a19e444b8e01227234a44568f0911aa41ec7049051196225cc42a89e310ca1fac60b88a121462d3470a8ead1c3a388c81f8dfb1a0a29248198fb71d2a30744e089b51e2e41646098b3922be13e47d150e599a217747e684f91f822f84872867a9f473de47d187d722764672872cbb321c941f61578e4720fa3152898c1bf1eb644c48694ff981623bdc79b80dd0a0613e47498ff916c931c671f8dac9a7f04b469f4e9b9ba63f448858e9b17be2ee46388c551dde3bcc5ad4dad97b23be40ed4b6797b208840d88da0998b19fc17f8cc50cfa2b3c66f8bd508be2d9c8cf867918b236b25b3ccc50cfa34e422f867f05fe337c5ea82af1a3a467c33c9167037e3aac3388b67019e0c5c6648c2d0bda35441778d13025a04a461984110b3a2e6c87a4b67998a19f422f867f05fe337c5ea82af1a3a40540aa919f0cf2459c0df86710bda3d5462c8ef71a5e3bd45b38319062a0c3c16390fd163e00ec7f08ca521ce3bbc5938d770cf607f472381b51f1d3f862f685dd0862467c33c8ef7159e10440df867f0ce23f8479c8e6b1d162f7486590f5050243e25b3c5ed198a467c33c8ef70cfa19fc1578d1d05fe337c69c9167082206fc7558c4905d235445b390cb1caa43d4177812d00e62c227c7ce7f19112f7612d8275171d2d9e8cf8e6b198a17b433e845f0cfe0abc68e867922ce10440df8eab05fe31241748d51197e432c87a82ef025a2d9c5cdcf5d173536b627c8fc10cf62ecc7154cc58cfa19fc1578d1d05fe337c5678d39233e19e475581bf1b960c5c2f6830f062a0c64662916708223e0c72a85a31eba2c2428184f91b5a19ec8ac90b31b933a4c7464b098b96173c33f8281159e17b42088671233e19e477b85dd21f210c42158d151dca37d45d9838d1d6219ec6408f6d238e2c2287ccf5d037e19e45db84d316fa334433d8ef51cd645645ec90f89eaf3d5c71f84971b892efe0828103177d3aae755842b086217b4208867f05fe19c46e490750c5a2f7468a8fc11a1e13547c7822d17f13726755842b17be17b4208919f0cf2040408281031e2619fc33881bf1b920b241218e3719a22b6433e82af02aa3ac401f867b18323d745c4859909a63d6c68a8ee504060e3464c8f131fa2042c8db8e9a99333f145b18c99194a360c8258d771e1a2c8260cc9ad233e19e40808897215a380489c8d29115a306446a907b1c1219fc08181050cfa3ac44ae8f3d196219ec27c8dc91c6e00fc0aa82af15b23aac5ef824319a239ac16c91d513c608f4528822d14420b240df8cb7086219c47c18e830bda19fc6e4822d08222e647c18973135a467c33c8101112e42b470091391a5222b460c88d520f6382408181050cfa3ac44ae8f3d196219ec64086b509f238dc01f8155055e0b648ea89e3047a294451082c9037e32dc755842b08622f7c78982ff146619c47e881250216215459591bb223a32f472382611cf63bcc52090371672270470987eb1d5a45347bf915d213a30844c38989097612fc8605037948219ec640895d0cfe055421584310cf2040435a8f1314663cfc7bf915d1c2a3ab461084bb097e419c84e913b20563a042ab84889d073f1462b87eb025a45347bf915d1c2a3ab4741828304c23c3414282811df2412c87e9037175a2b8c6cd857d1cdd3a0e33d81bf196e17b433f82ff1b0630840588bb906a231546b28eef1de63a0a59cc3ad16723de48488d4d1ec5308635a8a331482360c70e8bd51c4630845f191a1938246828c6c1bf042e43f456a8adb23192b666e482d923aa278c33f823d14a208b451082c9037e32dc4d68eab10ca10ac21885ed233e19e40808897215a380489c8d29115a306446a907b1c12041408186b51e2628cc3388a4322523d7456c8f5b04063b3c83b8f7f1fae32c433e8eb10cf62574269915d1a2a3b9470a838d1d5a38747118be31bf6341452490331f6e3a544e08f79212235347a64dc9837e3aac21584310bda10448cf8679020a040c33f867122ce37241668c6d238619f41578e791d62347477a867b04fa43f47748c011ead470e75584310856372463682cd0cfe467c33c9167037e17b420881031e260bfc33885a70b463d747ad82030cfa470c73c8be90cf63bd45dc84d720c637e2755d19f0cf23aac08281030cfe2e741218f890cf6456433e4b9d9e263aac3168cf90ce241d45ce85ed082219fc17f867d055e055468e8ffb04fa3bf468790b89d5706fc5ce85ed0822467c33c8105020619fc75582d9059a188c33e82af1a3a405473c827d0bba432c69d8f5d1b5a3ec48698cd11dfd3aae8cf8679020a19fc6e482430bda08f433e810322b219ec27c85dc973b17b48cf8679020a040c5ce8eab05b60b647d090f50cfa3c6c8ac4eab973a18b48cf867120ea1044789867919f244042f6810502061ad433f82ff1d5633942d3867b22de136426a8d6d1d3a09ec12c827504ee45ec0e78c3d19a23cdc8448bb100662eac7538baf17722eb46cc8215043e39fa74ec67f045a1ad478982ff1d3a30445d89093175617846c28d7a9adb3f446b64b9d8bda467c33c8105020619fc5ce90f50cfa0abc65d8e7904ae177477b8d3b22ad2e760df85ed0822467c33c810502061ad433f8671193e372411e82c9048638dc89485e119a2) (ReplayFast.packedGroup 6 0x33443f58d351ee604fc5288f5b03d6080c4e08e13229a3dfc8ae89671d2a25ec7db8bd71c3a388c5f18dfb1a0a29248418f9f139226d4839898717ca064c7b0518fa33e19e433e9095177e19ec0818105231e467c33c867d212a2efc4ae88d5215a225c700913920f625cc813867b190233144d688ad1a523c247048f3d196213e42f88103020a3acc0df82f11eca324417e909b1e262ccc3388fd50bfe17f48958e6b1d4a2f1c6b68a51233e19e4662912b1956040c0828eb313c62efc4ae8f13193e28c465b89ad0ce2469c7328e491ffa0e446018e10a31f41047358e871a760aac8c74f61832a2c32801c39103d62ce45774bc78cf6434474b8f6d0ae23b942698da49c23270470a8e951f6e474c5eb8f7f1c3a259c711897b17c641cc70851a79e260bc40df8d130dda3f14244812517aa430c63c803f1c8e469c6084ea5a33e39ac2fe909b0ce219e45dd838b092e392c7878c491fbe3f145ea8627225a31e409291c7216f2eb407890b69d47467c7358cc50bfa426c33886791a261bb47e28489024a3a8c7528bd50c4e31e48e380fd216d320e65589ad233e42b47009139115a34a478488d520f638244ae8f3d196219e408181051d66278c33d8f13196e19c45dd84971c963c3c76784bb0b5a41dc7bf885522ba259c70a8df720d2304c68489b5183a3edc5eb8e1d1c462f8c6fd8d051492420c7cf89c91bce27046f78c83178e419a6b6cd3b231f0a3c736918ea083033c8204c49892e392c755cea31f892c1683b8f7e998b19f45678cc5160a1894755867f0ce2467c33c845f20ea3124116824305a644547c18cd1082217b426a8dd31a2a35b2624cc49160a19c46628533233e19e418c90030cf641d47b082d5061e0c5418b867d0cfe0bfc66f8bd508be189462c8fc1171637542bc8d1d1bb9312633e867f05fe337c5ea8cc50ce241d4582845f0c4a14cc755919f0cf231647e08c49019e354406f8cd3200619ec8a48c951f0645545f64c49998a19c483a867d0cfe0bfc66f8bd5160a117c62c8fc10c4a377433f8eab18913476564867f055e34740aa8acf05fe314413a8e851f9e01bc7498be9006a365c6ca8ea915ea08840f94ddd9f06135474550538fd646aa747c67919a232fc7474b05a33e19e433f82ff1d5633140df8b05062e44f466285ed0c5a1044687867120ea345433f919f0cf2414c67291b31d16377433d8bb508b63164281867d17aa42cc0aa8eb11b92360a582d19f0cf244f43168acd160a33447c18dd30a9a3fda662ceab0cfe19c48cf8679037e33141168245048633447d382d30596374c2f68f3b1eba188c87d8f01086210ac71f8c6d1f5a37e433d84f91de93e9e33f8cc5048a467c33c867d1f4e04ac7148edb18b93e9e8cf86790cfe0bfc75581bf18ae19f41578cc5045a17b42088245048633447d3826118e219fc662919f0cf20bfc75581bf18ae19f40aa82af045a17b420882450486334466d914b062a431c8cf867f198a08b411e8679048a090c208867d05fe3aac0df8c5704c2452c18a82af0bda391c8258e47040207f4157919f0cf233440df827f1e1a2f6473f8e6b16e63bdc02d84f91a15412e62a803b2096177428184f920d9431e7ad8f5d0b420a0c7868281218e3bdc79b84f900b643ba863ce6b218e3be411090fd1d1a2c7401d8d7698e3168c7c182831e1a0a047ae8c7103fa315473f803b165a391c6bf4c719eb60b146e98d3f024631c27d3d19f0cf219fc17f8eab037e19f40aa82af198a08b411e85ed082209141218cd1135a42b433888d51b0602c47d38e550b463e0c7ae87eb229a348c5fb913920f641446588e9b0cfe19f415781551b06467c7558cc50cf20bfc0df8c57016208f4121822d0bda3fe47c18f5d20fa036c06f812d082239541228cd11cd6294451089ad146619c462a8bd9177206d47408d7716ca088c0f0850321b22d2c86e8ea31d6210c46fa84d30cf53a6e7ad82c51ba63a6c780845d08b638fc7e091b303b62df477a4c7198e23c02836d0b30cf541f633c82af037e3544596907d058a3d6a62bc30f05de33827d3d19f0cf219fc66282450486334411e822d0bda19f415781551b063fe473580b117aa29042088a51144206fc65b89ad1d560bfc51990ad0ce2235466d862722963e9c18a830f13c6315c689810d01be036c3f5914d1a462fdc89c907b20a232c486c8f5b1de63d7478a85a120da117422d8fc123663fa459a8ba117262b943048e2520563792836cf1512e6294462c848f08e2225c45090a3169a38547568e1d1c4640fc6fd8d05149240cc7db8e95183a27044da85530aae41b482c8e4f236540ae2ab902aa1b325cc4f18a4102aa0abc65b820317b231545f281b521b235dc65281e3187227048d4515f912e228261cc95f12ba3d240c28c3898af19fc17f8eab233e19e466d8fa713c606fc662822d22960c3c18a8243047a17b433e82af02aa360c7fc80b1148242b469488ad1e1229445108cb7135a28cc33888d510aa225c700913920f6382462b845d08b63f048d98b3512e6414483e886519623bbc3f58c171142428c5a68e151d5a3874711903f1bf6341452490331f6e3a5460e89c1136a3c5c609915f1f45315e8cf86790cfe3314122824319a208f411685ed0cfa0abc0aa8d831ff2315c75581bf22960c3c18a82ff19b63e9c0588bd51482))))) (q (q (q (ReplayFast.packedGroup 6 0x324484d8cc50ce2368c2d68f7c9b4727042088cc51956467c33c912b215a22b46948f0911aa25746148c91227a28c452881bf196e26b43388da30dda325c7078cb123a6384c691913920f6409c6018e951f6e2f5c70e8e23207e37ec6828a4921063e7c4e489b520e625ec4b390a3112e22826d1c1bf05e23d9484d8671233e19e47ef8e490912430c5ea803b007e31e47238f5b1eba04fc12f85a71b46189c5d48cd1238e3a4c73590b69b9b471c6e04dcf8c4e225c45090a322ba259c74a897b1f6e2f5c70e8e23207e37ec6828a4921063e7c4e489b5215641ca6bbc1bf22fa389c10b9175007606ac0ef81e51aed327e8cf86790cfa45b485688ad1a523c240df8cb7135a331433888d5112e380489c907b1c12327c5108cab1b9e32746e68dcb187e28c4177909b05fa3e0c7ae8b01198a327c2f684111b9e30fc2d185c9222a06fc6e5909b193a28c46558a21233e42b433c88971c0244e44568d291e12235483d8e090cfa32dc4d686710b5a25cc8288865196246bc66289730bda104461f85a30b5a170c2e08dcb213637346558a21233e23548568e01227241ec3388bcb166619e46408e171dca3c546628c3f1f063d742f68b330ce2467c33c908f0a1a34345d58d151cea3f341c58dd31a66032c6684f1592ba34c422e86ff1bea3454870834d23a639d47e688a10716374c8518d331e2a01cc06784bb238e0f5c4f18a511e86394c833856b08da42742a89144a35f19ec4af8d2b20aa362c8138c0313c63b5c70a90771d5a228470e90a320b226d460e8fb7206629248d791bf1a0a29145288a37019e28946998f9f072245c2580d0411aa204a43f58f410cf6257c82a8f3d13c632c478e8a51229a2284851915d1c2a3ab470e8e2317c637ec6828a4920663edc60e905913693c7633d8f1d042e2c0466b8d731b5a2f64110807b1b413d0668990410bda10442d185c30b8244545e58b331902385c7728f411a260e3422e8b63185e3f7a7a0cbab1a2a43842f08e751e820aac1c58dd915c216245d38ca69a1b467c33c8bb3071a3cdc6994dcf993e17b42088cc5233e19e4338867d17962ccc0df8f13020604146e789ad233e42b433c88971c0244e44568d291e12235483d8e09020a19f40818e2b12ba3cf46588cc5193e17b433d8d2509f23acc4f18f13195628840df8cb70ce20bfc1608a311a1a410456a8071022233443f58bb7029e44fc5f290711dae27047098ead1c3a34d46128f5d20a6310c73750538fae414c7bf915d12ce3a547db9033149246fc5228a37144a3e7c4e489b51a12304c834886518452b568cf86790cfa327c6628897020a040c7158d0d20820bfc51882c105fa426c4d690ad1c0244e44568d291e12235483d8e0912ba3cf465885ed0cf6349475989e31e2610446558a2122da2ccc0df8cb70ce239ac56a8d3b05560a3c56d84f903da07bc87990031dca10c485d4adb9382384c7568e1d15b6467c73581bf0ce219e41c584971c963c3c7ef8fc517aa3f440928c79181a391c5928e3f1df2076256dc865146219e408181051d66278c4ae8cab144232dc4d68adb12ba06fc85f895d0cf6080c575908b20ee41cc7bf896712e625ea85fcf5b1eba168485f8e451ffa402c839907712e640d256dc9b513923e7c5128a37148a46fc52490331f6e3a547b98973204d2b5617f8a3105820bf427c89e31e2633146558b33037e32dc8cf90ad0ce2339c21890031382384c7568e1d1a6a21dc56a8adb20163e6421c8c551d023be48788c0c9b9f38ac7598dcf0cf6336c70b8d1109f232047f58ee51eba17042e18d3120823aac0388c2519ce34541c690c91c8a0d448688e491b8a12ec8e38b611ca616242b650c9892e0ddc6e24eab8cf6320427c85ed179631247228351239e43441c68eaa979712fc2c68bca9d573aac72450d1a1a219ea698c67b190213e42f685ff0b5216b47878e4506a2473c1c6848921a3124c8688e531a6140d67bf8ec09a1b0bfc51882c1213626b48cf90ad1c0244e44568d291e12235483d8e0912ba3cf46588cc50bda19ec6928679190213e408181051d66278c78984111956288459981bf196e19c42ff85fd12e621948138d0d05fe28c416089ad233e42b47009139115a34a478488d520f638244ae8f3d196219e40828cc5195606fc65b80cf1e6e29448e98855227e3dfc76b915d12ce37dc70a90691d5a304c70e8d09206934367b98d0d1c2a3f4c038811119a23ab45db8e1d17ca270474a8fb7206629248d78d0514a230945e38f6d1eba16845cc85ad238e1232686ccc512e617f42ff82ff14620b048cf86790cf6320427c8103020a3acc4f1895d1e2632ac59981bf196e26b43388d0d1faa0b0484d8f13037e19c48cf86791c963c3c75290c3227e00fc6084d0d9a1a426c27c8b33072243cc8018c0f1dca10c48644d0d9382384c7568e1d1d2a3edc8198a49235e34146868a51148a176451b91d3178e28947bf8ea31f3e259c64b905e97cb426c27c8b330722400c7b7cb3108623dba7b9d15d18063dfc56f8ed720ed34d665b89ad14a2388c5f18dfb1a0a29248198fb71d2a45747bf886520ed463e2d68f0e993f26b48cf90ad0cf2225c7009139115a34a478488d520f6382433e9095177e257479e8cb10206041475989e3193e28c41788c91037e32dc6628cab12e6463c0388111022a) (ReplayFast.packedGroup 6 0x25cc2e185c1112e380443289e3062a04040df830318ae32ac5108a51196e26b427c8c811d12302470b842b1a2a27047728f6d0fd63e6c6538c4d229a2f048a38eb711423e3483d8e0f1962384c7568e1d1c4640fc6fd8d05149240cc7db8e95169a322c61191830fad3b1633d82171ce2362c7158f37016638e45c6912d16263b12648cfe91d0e4104281867b042e362c7158f2f016638e463c8b131c8e3b125f3d19f0cf2327c71481011e4e19f45f38c9f0606467c33c8c9102022c2c18c867d061e0c54714812b037e3f547138cc51faa467c33c81011e4e19f40df82f11eca04ac33885f109f24414895843108562e346368ef51baa3aec5c38571208e38fc215843118da2f2427c85fd0bfe117c7788e971e0e346430e8d15095e12ec5d3844b1dda349c8d28bae9c4f19ec7138f1b1c5600ec79b8b0297cf3fa428184f90cf6389c10b81451e5d327e66286711666327c31d845f17ce06fc8cf867905e23d9433e91ad193e331459985f109f245f48cf8679198a17c464f867d09f244ac5e486711796117c31d8b33037e3f542fe8bbf062e0c6418a830f059e3a2469784310c36375430e85711d2e471c724848d19660e341c885b71ebe2eac6df8b6f1c8e1414284908d230e2ffc6d54bbf998a2ccc64f867d233e19e42f884f91faa2efc2fe912b179219c45e582f108be18ec0df8ad719aa36ec2ec8ed5233e19e46dd8fcb1faa13e489582f108be18ec0df8671020604141688c1119a234ec69f8bb1007e3bfc6c88e6b1cda33bc6368d569dab3b547198d5105fa344c5dd8e650a7a3bb430d8dd5211a18742b88bff16da1a3474b8dc09ccb331422f863b1cca467c33c85f109f244ac5e4867117962ccc7728c7d1d2e3924246838d1756438486b918707aa38bc72385651e96183c6e24ad7998a2ccc64f85f11a5e3f8a8bec5e5086243a28d6c67b235a45f47138217028a3c6c02e8ad71b1a3cbc8ba8f3719960a7414f850303fa08047f48e7f1faa2cb48984be7882217b487a90e9075e14042188be70bca463c7954d579aae2f845c78bbd161a3d746898d651c9633326bbcb6d1b812efe8cf8679198a44ac22f863b037e19c45df91ad22fa389c6bb8e3f177238cc8b48f07062a0c3c6978f1115c23bb4376908c993f32dc4d68cc5233e42b446a86790cfa327c18b831914a2278c6be8a21195610442f6886512e64324662919f0cf219f46be85ed193e0c5c4b98865082232ac510831913c6294465b89ad215a235479a8cc50bfa467c33c867d1afa17b464f831710ca32ac510831913c6294418783150d6a19c45e590ad115a34a47848b33037e32dc4d688d509f23a246928c09190244ac21889c1226e104466d8e170b463b946fa8bab0b8616b42d48f6d071a471c2425137a26e318c518909b22ba34ac4b98cb7135a467c85688d50cf244dc8c68a3120ee348c5fb91391c1e41ec6588e131d5a3874711903f1bf6341452490331f6e3a545a690a3112e22828aec95d178e30a48ae8c8109f233142fe85ed082219c45e5838b1e1e37d42698f830b422e6423785ad1b4e121c6d784bb238e2e7c5c88da49e1f19c41c581bf233e19e47878fdf17aa16b463c8f6b225145765ba90771a4644e483d8f3d1962384c7568e1d1c4640fc6fd8d05149240cc7db915d1d293cd633d895f1a563b2c7078cb11e6a336c88a85a3112e172488b8e011b1644e476b907b20ee409c4508c032146385482c8ead2049432674391230cf6257c5d9845d1a563b2c7158e0f1e6a32c466d82bd222a168c44b90c90b9238045ba913920ee41ec45090272146300c82c8e15136a3ab460e8fb71ee2388c81f8dfb1a0a29248198a31055e05548ca4f35935a19ec4af8ecb12e6383c6588cb7226e463451890771a4644e483d9027180638547568e1d1c4640fc6fd8d05149240cc7db8c1d136a416479a90a29ed7391c7b54d7da33e19e464f830f062a19f40df82f11afa430c8cf8679192219f47ea8d771b4619ea861d19f0cf2327c18b8e869afb19ec8be8e27042e051401d81ab006a36348ba829d1c8e2e3c04b8d7ca2bb25748ae90a3112e2282570c2f1037e467c33c8e27042e051401d81ab006a45d47238ae11afa0a9404b8b8e97773f540df82f11eca19c48cf867917760e2c24b8f0f1c963f7c5ea90c318f244b401f8e47175a3d6c56580f101de04fc5d48ef92335368e8cf8679193e0c5c662867d1d1210c427c85f1215a22b46948f0911aa32447ea8d7712ba30a44b985fd227a28c418c89e314a20c3c18a86b50ce22f2c8b68b33196e26b46558411181232044e08bc71b4619c46628b33233e19e433e8c9f063213e46488fd51aee17f45e58c81178e0c5c60489c1082232ac74484310be244ac85688ad1a523c2446a895d185221944b981bf05e23d9484d913d1462278c528830f062a45b465b89ad17760e2c5a18ecf20ee348c89c907b20a2409c6588e131d4a37d42698cf50fae373c2d385c30b5a121c25d906718063a543f588551f6e225c8c98c1b17f63fcc6f88bd712d234244db8de7195e3052752c67107162eec7ea81bf05e23d9484d919f0cf23c3c7528fdf17aa01c40378d1b225a391c5d68f5b15963aba6d1cda31bea134c8e98d23227241ec8288cb11c26373c2d385c31c8a41bc1a88b591aca15c47298b5f1b99368e7ea919f0cf2)) (q (ReplayFast.packedGroup 6 0x463410b8d2b159237bc64084f90bda10446628cab144225cc3388bcb037e32dc4d690ad11aa29444328b3120ee0c541878c091a462fdc8958cff138244e4707907b1962384c7568b2922122f645e08e6b2392329a5ecd1091bf207642e4817d0302391c5e28bd8966333146f7919f0cf219f44328a51037e41544f1918d1a56318464085ed082232ac51089730ce22f2c67090a11462376c06591b51a262cc47e991cd138232dc4d6919f215a235483b8d2317ee44e4707907b1962384c7568e1d1c462f8c6fd8d05149240cc7db8e95169a428c44b88a09663467c33c81bf0cfa318467087eb214228c482a89e31a5633146f78cab144225cc5998cb7135a42b433888d51ba6215444b8c171c022fdc75b88a11c1e41ec8518cb1169a38547568e1d1c462f8c6fd8d05149240cc7db8e9513820e440f58fa91662117459c51a199c22f8c0f591a0965332dc4d6805b17ea225c51888a11c3a428c59451cda13634942c5839103d6353c8e68b4f1eb62ebc7ae83ef07e22e648524ddb842e33448ac8ddb00b607a40ec4c61a33e19e433e8cc51bde17b464f8d25144225cc8568d29115a3c240df8cb7135a19c446a8f130d6a040c0828eb3112e278c700913920f638248288cb118c2257477f8071022204546688ccf176e381427c85ed1a4a2ccc8cf8679072219047b78aee9c0b27047098ead1c093bfe33e89731bde28848cf88d5215a225c700913920f626b469488ad1e1238248288cb118c2327c0df8eff1632090c123913f1eb628c4101886514a225cc8cf88d5215a19e444b8e01227241ec4ae9027135a34a44568f091c12414465886b5020619f40828eb313c63c4c6f78c810bda33146558a210ce22f2c0df8cb71ee6312470a8f7f1d5a259c70e897b1c462f8c6fd8d05149240cc7db8e95183a27044da864115de41cc2188b532116320c2f04eff92e6467c46a90ad0cf2225c700913920f619f46f78a21135a34a44568f091c1241446588c6112ba409c35a8103020a3acc4f18f13198a17b464f8d25195606fc65b867118223cdc5d8803f15de27047098ead1c0a08f414682ab1dfe28c47da8e1d1f8a392c5ba8c9710ca41dc6018f7f1d2a259c7db897b206641cc52489b5203246fa702ccab14a2235444b8e01227241ec81388651ee619e408286b51e2606fc65b8e951f6e3dc47118be31bf6341452490331c0a28c45128ea11f3e344c4e48e4b0fd626d48a68f7f12ce25ec8398b3d192e19048464aef990213e42f68d2508222f2c599858b072219048798f7915de303c7728fc90ad635345d78d490ae244241a885c10b8641bc65390d1238e35da630d19f0cf21ad408181051d66278c78985ed198a32ac64f81bf196e26b485686711592085c8ac918d1d6231846678bb7029e441c67b8a3114a238fc8af8b331dca13e40f18f771b3a345472d8d610bc1457e4e08e131d5a38747118be31bf6341452490331f6e3a545a68f7f10ca41da6f7cc9f233e19e433e823b047245fc33d84f910ca42b469488ad1e1223544ae8c290be233440df82f11eca08cc528822d146225cc3388cc5196e26b465582551eb6080c1008ecf20ee348c89c907b20a2409c6588def06320c541878c092256278c4e08e6b1c263e346018e951f6e2f5c70e8e23207e37ec6828a4921063e7c4e489b520e625ec4b3915f214537be4d6919f215a34a44568f0911aa19e433e8c9f047608e48bf895d185219ec27c8865037e0bc47b282551eb6080c76790771a4644e483d9051196225cc813820103fa094c1268cc5195637bc2f88cd1046629441168a31196e19c48108d5305fa07a40f5812502463b8444b8ea91696270442a8e471f1a1fec45082a5178a3acc7098c0321463e2c4f18e9512ce38347db897b0fd61f5c5eb918b1a0e3fcc70e89b51bce3e7c8418ed098931fac8a64b4592e6383c8288b4520f63b5c89c90771a4534de744843109f2162c69b83ad228137be64f919f0cf219f411d823922fe19ec8568d29115a3c2446a895d185225cc66289ad0ce2041479b88971c0244e483d90511962235433c88971c0244e483d86b50476041475989e304723c4c4328cd1037e0bc47b2823314a208b451888ad196e26b412a8c811eb6080c76790771efe2d344b38e1512f637bc4c3898916a6422c2928e4b17ce31226f7ccab1a5241cc4da8c1d1f6e2f5c70e8e2317c637ec6828a4921063e7c6f38def22b630aa7b9cf73168a300a659c1bf229638dc2d18ddb0b6616c46598d329f8b06fc6898fc5161a020404191509d432fd401f8d5c988332dc7db8c0513c627247598bf11bb52f9e31391c6993f467c33c8c9f025604047938e2917ce1044620862321963d7433e8ea1188233145f385ed233e19e464f81011e4e19f4208862321963d7487a8e29025616a473886230bda4414269843108563ffc6314e718cf639c47158f37016638e48da912d16260b1c8694ea19d4241047f4867b1aa2140c10b8e2b058e3cbc71c8b1321a5318e697861a98832f9c2f68411198a467c33c8c9f1c5204047938303025606fc6208c6318ae0c5466d8f830b463d742e4867d192233145f385ed193e467c33c810118823c9c33e8411037e0c0c6318cdb0b4617248098a311f063d7418a8c5722da38a409590ad0ce223547ea8ec50bfe336c88a85ed0822168c2e38fef0632) (q (ReplayFast.packedGroup 6 0x225c4504f4f9f6e3dc4711903f1bf634145249033146209147a78eb0a14326b4630867b12be3b2c4b9867d1a56383c658919f0cf241544f18217159237bc2f68411198a32ac5108c9f037e32dc85688d52142336c16482bf05da0bbc7c191150b46225c69f8f5d0b9238046c591391dae41ec8138c031c2a3ab474882c9233e19e4566824519a230da748ca311c3a3a4406791651e393a466558a511c4621945f190771d2142868cf86790cfa318433d905513c634ac5648def1442327c0df8cc5215a428412382491822376c67050a18cf646344d6895f1d9625cc7078cb1195606fc65b88d514a242844af8973196e26b446a8679020a2fd444b8a311c0244e483d9027180638547568e1d1c462f8c6fd8d05149240cc7db8c1d136a41644328b04a1434284518886520ee348c89c907b204e300c70a8ead1c3a388c5f18dfb1a0a292444b903311423edc8518ec318393a466fd88a11a0a428c52490591d2240ca630cdef0bda10443388cc5233e19e45e58b33193e32046308cdb05920b1470b8d110b463b9478480cf048e09246688dd31d5614348cf86791aa2344c2f68411198a19c46e98cbf1f9a3c0468a8377071a39148378b511a953aae755845d1bea34548de4f098cfa19c4662919f0cf22f2c6f78c8118c20bb417785ed193e104466d85a30b860b1415f8d3f215626b485688971c0244e469488ad1e12235483d8e0920a232c46558a2112e632dc5288e3121b625745688ad30486409c7598a311806278c70a8ead1c3a388c5f187eb17f9436e7188def0bda327c2088c6119b6168c70b82c50592467c33c867d198a19c486d89c1072219047d4806f19a23cdc8da8d330b5a3d0286dce3112ba33146f7919f0cf219f45288c9f18c20b1415f8d3f135a42b444b8e01227234a44568f0911aa41ec7049051196217b42088cdb0b46170c2e086711666385c77282ef05da32046558a2112e62f2c86d82ed058a0b24510919f0cf201cc7758175041e30dc5188c05025a42d286dc9e321b601c40378cd10fd638dc8da914d1462344c09488a11f1a428c84e858b072237648378d4ea1b738c44ae8cc51bde467c33c867d14a2327c63082c5057e34fc2f6841119b6168c70b82ed059228844b981bf0ce2301451890db0b662d546868d1497fb37ec8a68d0511422924851903312ce3edc4bd905d18393ea66628671233e19e46e98fa917fa11745ef8eaa9a7f0ad469f4c37858a0b242088cc50ce230dc6594e31998a37bc8cf86790cfa219452889ad215a318444b8e01227234a44568f0911aa41ec7049051196217b464f841119b6168c2e48d111c2e0b141648d25195628844b98cb70ce2415471885071b16278c76b90771142428c5a68e151d5a2cc42e185c116663b9464084f91796162c1c8864121223de42a884311cea339c24b8da70b5a36a48834b3193823a547db8f711c462f8c6fd8d05149240cc5188acd042e467c33c867d159237bc2f68c9f0822318466d85a3058a0b2466286711462445c86d8c371e823542630d19f0cf219f46f78c8109f233142f68c9f1a4a104451089730ce22f2c8568d29115a3c2459981bf135a23546308b3112ba30a45fb8ad1176e2b4c58c8243048e44fc7728a3114a23b5c4329077168a32c48d083191fd2398c5e38e8b1eda0e3422e8d311c922f9c2d151a1a33e23548568d23227241ec0df8f5b198a32ac65b89ad0cf2338475981eb13c627047098ead1c3a388c8d08b4d2146225c4504bf7a33e42b469488ad1e122354598895d1852318433c867d1bde32042f68411198a32ac51089730ce22f2c5998c9f037e32dc4d68bf7019e0c5c11e8cd50492450c6a88a3113c6334417e82f91a2604a46e9889710aa1fac0928e01182e3e3489c88a11c1e41ec8518cb1169a259c70a897b1d5a41cc70e89b5183a31048198a49237e291451b8a251f3e27244e090f31dca47325fbcb3112ba467c33c8def190213e42f68cc5195619c45e58b3314a22fdc18c8c091d12398c5e389c108623c2c7f48a31222e16d42dc912909a63a2c6fa838d09113c2e4f1919f215a2354785907b2272474c6914f0ba33e42b469488ad1e1223546148a2112e632dc4d6905119623c2c4d6919f11aa2d348518c49112e22825fbcc61233e19e46f78c810bda10443388cc517962ccc0df8ce121362fdc4e08bf121e607ac7728f5b1eba3e0c5a5806f19a23cdc8da8d1323992d2e3388cc5166643cc7728391233e19e46e98b4b1f523cdc22e8f771fbe35425fbc1bf18c242845188ce105f20bf46628def233e19e452890ad1a5222b478488d5166225746148cab144225cc65b89ad180a01cc4f187eb229a348c89c907b20a232c47098ead1c3a388c5f18dfb1a0a29248198fb71d2a2d3485188971141441e8e384869fbf11c47ef4c05a33e42b469488ad1e1223546148cc5195632dc4d686791ba6225c09281231c023e3489c8e0f20f632c48138e1318063a5470c8e1d1c462f8c6fd8d05149240cc60289c9136a41cc4bd89672146474c4504b31a33e19e433e8cc51bde32ac5108973193e06fc65b89ad215a19c446a8ac920aa46344f18b31048e441c44b8a511c02219489c907720f62fdc4509051214632c45a68e151d5a30244e08b289663318433e8c9f037e467c33c8b310492376c8a14b31a33e19e433e905513c6) (ReplayFast.packedGroup 6 0x401405a90cd1a5e0a145d88ed90ce233445d48ee518ca016c57b8db91e6633027ffcff10d02188c6ac4f059e0a3ffa7dcc4671d153ffe7f8868108be316c7ff8fb91fe21a0476681c31d76085c33d86731c5e14f429f867d0ce2080c22f9001213633ca800c67f02aa337c77790009d9b3fc4340845f1c813ee67dc8ff10d02117c7668b8302863fb486a4ecda33e19e47f886810cfe19f41578ecd1f7214f4339853f1a2a30d433d84f91e2236ec7e585f10bca19c40aa8c511cc22eb401d8c6d19a202d463791c11b1e09d409681291cfe2bc45798e4722e531b633f867d055e3b345d6919f0cf23fc43408fb90a7a19cc29f8d15186a19ec27c8f111b7619c422f815518a239846368ff1213633ca636ccdf1b0e2f5413a8c5918da43841a68efb025a3a1277dc03b0ce617c477d8c8915ce323466e8aed215d3a160948e7f1d0a3be45b34c35855e05543398c351eb242cc281816721b93ee67f8868108be3902800d0011f71323633984b319193ffe7ff919f1fe21a0433c867d19aa19ec3399105086210ac6368c9e9fff19cc7f8867d1ffe1a0422f8c5a9fff05948cf8679044608447f88fff19aa431467d84310a0217b42ee50c58cfe05541578ecd218a09e46c54c9f9fe21a0422f8e409fff06ec75d4d3d8cf2048c69e4e61a33e19e406880cf0ce63fc43408f050cfe104431185ed21ba398427f867d1ffe055486690111ff53c167f886810c46117c7824e5f9cbe1a02662cf5d028a104431190ca9f7f1a0429c8fbe9fe33fc43394fdb9f3e40cc7ed4ff1a33e3fc46628b33193e19c483a8fc10cf204047938fe89fe3327c6628ff120ae2e127f8ccc51666327c338919f0cf23fc4208862d0bda19ec6878ce51f0617042e18f5d20ea2f2c77291cf1a2a36748178e5d17620e2c81e80cf1f4a0c5c6d391250cfa157c155816719e2471c6088e8f232e0e2c6d38dd91a9616245a48c4d1e89465e124828ea07b41d459991b2970b467c64f86790cfa2e140678317046640f48cb867b0be215d473b8bb709a235a45f08fb51822425273bd19f0cfa2e143388cc5193e19e418b80cf207a39dc1198d1721293ed603881771f692e166628b33193e19c483a8fc11fd3104431685ed1d1613542d38fe90a6216ac6df4e778cf615d42f88b3320ea3f0473b91ce9a2f19ec2ba85f1020a3c4c59990751f8234546ce90e11762345c5c28c111ab63d7474090a91c962ebc20b8dc3200e15042a18dc49c970e2c7258cf907a238b264fccc5233e19e40df8c9f1bde04ac08083031e4e38a485682d31aa203440668f371c6a2edc82284110bda41042d18e610b5a16a47ff8ddf18c542b68cf8c9f1bde19e40808f2714a233148568671210a288465588651dc60c6416289e3231a467c33c8ee30632278c64f82c5062a33140df8def1c5204047938671210a21942f6841119562884095830312e619f462b8cb7135a3a2427c8e631a4a3a1c6048c8119fe2f7c2ff89c115ba2e347508f5b14623d743f585a11732453466285c9163219f48cf867902562e34181867122f2362c0bc80b3160e411c8598b15175a438c07880ef18ce2f0c74b8ca7174a37328a6c95d2299463633d918d20ee348c4d6867b12be3b2c4b9867d1a56383c65886791c522b245fa8a31196e235442a88971d6e228483d9027180638547568e1d1c4640fc6fd8d05149240cc7db8c1d136a41646fb8c8aa29b42b48a68d231c0e2354614867902023c9c528889710aa3adc450909f20f63cf48138cb11c263ab470e8e23207e37ec6828a4920663edc74a8c031e322b7c5a34ee3998a467c0df8c9f1bde19e471481011e4e19c484288650bda10446558a2102560c0c4b9867d18ae29444d690ad11aa3b8c65a8d51236a360444b82ed01a22c6c8208f371d663e0c88a85a31c0221547ea85fd222e2edc0a789e30b8e17247f78d630ce2467c6628c9f1bde421418181bf0cf204046c091150bda10442d185c71fde170c2e4812b1e4e38a433e91b51d66278c6a89041222e17fc42a90ad112e38040688cb505da3b8c4328cab144225cc62b8a51196e26b446a8c8123a63c8c85591471d6e1f5c707907b19623c5c4ae9027180638547568e1d1c462f8c6fd8d05149240cc7db8c1d136a41cc4bd896722a61fac78f4d638cf6257c7e38d2b1ac6362c76584e11c1e1fac76b8d031962453484f903b19163adc83d8f17213a1f5c2598cd9220643fc5e991c51f2a2d5c1df84530aaa15448434f1790aa25cc33e8a51196e23546c587eb1dae43b46f48b4d1e2e38547d95085837e19e4095830302023c9c714867d18ae0bc411d8239210a40847b28d5b22fe3cdc6688315007e19ec7358c651d1213e42158fe91faa2e346298bf3161a3d6c7ae824b04a234dc56e8f5f18d62eb40848e9915e23b2475491739df245ca6f7cc9f037e33148cf8679166637bc1658e570cf63eb402d867d1592333c2f68d2f1fc5395e6f7845f193e0b4c16c8cc5166619c48cf86790be213e48958d511a26392c72b8cc51bde327c2f88b33046634bc7f14e579a4a395c8748359075e386a6f7cc9f037e32dc4d68cc5233e42b446a86790cfa25cc6f78a21195610442f68c610cf6257c6959055042e3b2c70789e31962428418b82c514a2463443290771a4644e483d9027180638547568f4f135a30744da90592146)))) (q (q (ReplayFast.packedGroup 6 0x44542d1853721323e041de8d47191e2d445d74f998cea32a46b5867d18b63904567c67f1eea2b3c7d74ca98cde19c46d986769a8319bc33f8c5b1c8235ac33e86731a8219dc44b87d51bfe19c479687eb2356348c8c888d5228e403483d9101135a34a465b89c11eea34ac5198675188e2b3c80e88551f5e3f5c654867f18b60bfc33a8d3f10ca225c0aa81bf0cde19c479687eb0faa304c6f48f9310ea21dc7cc88ad01ee040465a902d18ae330a654c9e31ba225cc74a4c858cee0df47988f1322953a566138c031d2a3edc5eb906120ba27247cf90831c42388c6428be29c8319c462d866f1c820c5c6548676965f2cbc6ba89731d813906337867118b6390418c83a513c635ac33e8d2b0faa37fc79687eb2356348c703897319c63f0c89a858b135a257c33988550bda37cc7058e0f0cee225c6948f851f5612cc7268c4718623e1c46a901d204e2cec22d8b4d1d823514798905d1e4230747db8e1499c725cc4328c5b1c820c644f18d6b0cfa34ac3ea8dff0cde19c479687eb2356348c703867f138232dc89e8a210cee225c69491911d6e311c61888d5203a382482890a720923ab43398855220226b45a68ce30cde19c41d28f2d0fd628cc3ea90331cb238847cf8e23139240fc82e8dfb1a4229045218f671d7e17448768cd91d823e0c33b4d0f8ce617b433783a520ea18b42088d0e9c2b28cc33f8cb7227a38545108bd7236139063378671195219da72cd0831c42388c81f8c859bf6348464291d09f2f00ec87351b1a0663dc46fe8d21236145de0df917699c746e47db4d1f9a3e19e28e8ca4b23a137f65248dfc9a4329248e84e13944e28da613c969184d419652890649c4729447114d2d94a234b2824d0491c2538568248e149be737cc690506ba0d63482839d073136d3cc679886769da719047694c5798ae1a02623c8551e3d3d1e11e82ff037e3d1c623514ba296338a6b3c5810bd2359a89ac57d226936de6db866e9a1f19cc33784b31a1e3e5c72c90ce9f5719cc2598faa9b6f0d2c6db4f839b6a257a59bc9731699316e62d86769f5710c47d54c5b8d02117c62d8673166e3e0c33a867f0d0219bc31185ed1c82104457f90110a7e34547928e9f17aa3f9c33e4f838cde12cc33883a50d02188c2f68e4115fe44547c18d5f21ea14fc7e38d1509c234045d085e50ac239a25d0cba117262b92734ce69219d31ee33784b306a615f463d4b378d02117c34086230cde19cc59b8b9508624332798c37d1e6130460df81051822356c0a78e3a9cff19d40fe82011c8e39fa8dcc9c1196e3a526f5c7d50cde19c43f58f2d1bd53e4e33786711e5a3e4a642cc85237137b64e08dec9a870f9c6a14b7f9be622d2625c6810c46312a769c459092a105c769500d912e3ada5f5c9c1196e2faa5edcbdb201935ae33d866f0ce60d4c33b84b30afa31ec33d867306a612cc6b58b7f1a2931ee337837918f52e565ca86729f3b32145104de79bce3e7260eccb718393e4e3ea87eb223d448e2f891229a3f11a468f5149862e08cc8a4514f8faa453c3374c85990a3e4a57fc6810a7a2bfa73fce7f190d45668ac8ff10d0218ec6795159a2b23fc434085331c0545668ac8ff10d02188c339841121963d742f685a30cfe19f41578d59016e3c1433d8217233e140c7978ca11fe21a048cf846708ca3f02650cca11c82357c57e81c315ba0554821519fa33e19e433e867f1ab202dc09591590ce617b47f886810c4610442d182af1dee36247f886810c46117c6504d8982aa0c146c48ae91d1a2b7422f8d549e0b13e48ac8ff10d02188c33984112196134c33f8d59016e467c33c812b1e0a17b42d1867d055e3bdc6a88ca11c82357c57e81c302aa2b7457490429aa33c4c2338d5105163a2a6acd1591fe21a0431186730822432c7ae85ed0b4619fc33e82af08be3564679909b02aa378c33d821716fa140c7978e3d0ac610ac62f8bd50906120485e8d8896fb45647f886810c4619cc20890cb1e0a35645be85ed1caa378c7e384e1180e340c33d8217233e19e433e8ac90cfe117c650815519e6426c0e18f5d0b4614fc7dc8d15051a0904144823f20623ef48858b770bca35c47a18d9319a2016c57c8b93172e12bc8c090f69bc713e433e867f1fe21a048ac86231e0a117c650815519e618dc319909b0ce610448658d5916fa070c2f68e550b460abc8cf86791dee378c3399159233e19e433e8ff10d02188c20890cb1ab22df466a8fb89bc714fc7dc8d150516090411f8de322163c8c69f8cd1172631cc69e86711a2630cc142828705020a0c77c8af91eae36e2619cd8917aa31646198ee7219e31f462651599fe21a048ac845f18b54566782867f045619cc7f8868108be456433d84f921b945667f88f050d02117c33f822f046208ac33e8673233e19e45649159198a085c80d8bb31cbe016c6fc8ebb0a7a093c7f68d151fce44140588d8d202d3ee63408fb921bb437421886810c46437421590cc9e0b3c147f886810c46312a782cf051fe21a0431186730822432c7ff8b7d0a7e345433f85ed1caa168c8cf867908be40447308d13025619c433e8155055e337c7fd8d8717aa42e42e98c33175d39868cf86790ce63c142088ff10d02188c2f685a31caa432c7ff8b7d0a7e345422f910b0cfe40445bb853903863d74730867d02aa0abc66f8ffb1b0e) (q (ReplayFast.packedGroup 6 0x25cc8304f2da0ea19dc8c88679062e19cc33e85ed1ad634ac46a87d51bfe225c70088551e7e451c75b907b0fd619bc3388f2d1e3e34a480e8fd7138232dc88089ad1ba206fc6a08cab144212cc5998fab1ace2f2c8748b3f195a28c45e68cdb187e42041238249115a3ebc6f589e312e6304c75690a71e3241845f54bcd9a8219dc208866f179a44542d1837d1c852fae70e905d237227245f58fdaa0eb41d433b4eb58cde3e146a08eb51f8219c48908ed317b6336429b8f90a0eb4644338867320ea35043378e091f0a2ccc7e0858b1f7e0e946b591b3224e06fc29b84e71ea2407c7ae8205179e313c0ee4e099a82312c33786711e5a1fac69488d50faa382480e8897188d38263388e090cf20c643398db71c3e44cc33e82f10d6a0c3c18a81bf0cde0e946b58675227a17c427c857d1b6a31d463d912318fe44ac1f68e3f1faa41347b4818302fe05ec72390b317de31a462a803f03ca079c60f8d9f0226043c63c8b11161e2f146bc513d8ce2382433c83190ce636dc4d68d6b1c3e44cc33e8d2b227a28c44f18cb713821f546ff87eb0cde3cb48d58d231c0e23544af8c291be641ec79e8b2f1ba246e47db8bd71cb23e7c4e4905d12e63b026dbcd41166619bc1d285791b6e40a2899cd410ce619bc33891331fc5387e33c8e090632278c65b89c10faa37fc3f5866f0ce23cb48d58d231c0e35045e58d2911aa35ac5108cab1c3e19cc83a867d12e626b46958e0f0cde12cc6b38d41074a13e46da8e631ca1383e4af8c291c1e37447568df320f6409c60191b91f6e3dc47cf89c920ba3b0480e8897188d37ce6ff91ab1a4621546f94e1f8cde19c46a091331fc619ca704c9c11ad619f4695866f0ce23cb43f587d51bfe46ac69188551be6381c46a907b1c1234a433c8e1f05e2425c84088ad16fe40747eb8cb7112e447c6098c272092403c4f1913d146219cc4b98e94a12f3504339866f0ce244cc7f150758cde12cc6b384110bda35045e583a50af218b483a90971fba331c7944e958cde19c479687eb0faa225c880911f135a3a527f1cfe30a7a46ca807c165201e01d403b8c112071387e6b5867d1a5632dc4e08dff0fd619bc33891ab1a46381c6a08bcb11aa19e470f900d20f6382433988551a1e12cc2f689ad1ace3dd451890511ba2225c4b98d4110ca19d42f68a210cde19c479687eb1a5223546b587d5188e40745a691b91c3234847db8beb13c6417488990611d8237a44af8d251dad3dd60df8673167e19d4208866f09660e946a08d6b1eea0bfc6428e450b46336c3138d8122ce446401f8169019a357464d81111b2237846b78edf18ed2cfe208866f09660e946a08b3f16820d3c1f38ca3188a15cc7178e3f221217042e18ca7238e3a5c5b68b789c3f19c46a0866f22663f8c29e867323672ccc8d94edf87d615cc76f4f719ee2387c7114dd79a82375c8874d21944232ac7b890331c47388c6908dfb207d449e1068e2f224d443e316910e9d2b304c74a50979a822ccc3378579212e36dc6ce4dd78cde12cc6eb4d678c52359a6a0c6750cfa350433b862318b6337c6d886711c8245846b5866f2266117c33f823d074a059c7398ec71e0619cc79d8e6719d244342c685890b963a5a8b0d161019e347a66fcd4119be3d5433b4cdf8cea19fc62d82ff19be36cc33e81551ad63dd46958865229e0abc0df8cb7138239044f18d410faa37fc33786711e5a1fac8d58d231c0e28cc4b986771a52464446a912f194a43ac7778f9721ce416c7678205175a00fc83c906b202a38dc8cc907b204628847049051115a461444b901d1f26429c609904920c23ab46ba8e1d23723edc8198d211a5a2f8c8328a451d723e7c4e4905d20e626b483f85331f7544be6a08c5b0cee19bc3388e41226619fc1d2912f045a3cea897c66f0ce239041d28d41225e26b465b89c112e635ac33e8d2b0faa37fc79687eb2356348c7038cdf0cee464446a8f4912be30a47078dd11a5219d44f18a331a72225c456916b188e3e4c83d901d18263b0459b907f209e46e46f68de717d6420c5eb8e209e77188c22f86730bda12cc2088f3b2162433c5bd853d0ac938867108e1299bf350466f8f550ced3e5e1578f96a30b46ac8c24cdf8cee19cc2f6867d1a82316c16782d30cea337c5ea867f055e40540aa8b8105aa39043388d6b0cde117c311913318b234bc7e08f7b194a439c01d8b229b6719bc3388db30ced384e70991d11a5a2f8c8328a451f3a2f42720cd6b18b619f47208319159e19d2720c6710cde36cc33b4d419a8235ac720867d0cfe316c11e86750ce619bc33883a502ce0bfc0aa81bf197245dc64e8cdb05de3c4c33b85ed19d6104425991910cf23d1c0678edd1a7e00fc1498c951cfe44547798cd91a8e33b26a0c7d51bfe19bc3388f2d0fd646ac69188551be635042c583a50ce632a41c88e411ad619f46958e0718b628cc33f85ed0cee34a42598e4d0822235483d8e091f32278c7e189ad19c23c4c0808f7f1e62225c4568fd71f26304c6138c031d7e3c8482e8c1d1f6e468c5eb8e1d1c462f8c6fd8d21206644f45104ce1995219fc89e8f990cde19dc6a086731c82316c670867ea34732dc8d14f2192e6418275fc6711482290c75f8f210ba233646a3cb511a8d33867c28411096617b4338858b074a0e4417f81bf19c23604642914b219e) (ReplayFast.packedGroup 3 0x3d7410281dc96a319c45a88d429fbb19dc62590751a823f7418b8fbe9fbb312c33b8d411f7e41d47ee80cf0ce93f7633786710cee19cc1d285791fba35ac83a8dc71bae41d47fa8d6a989719dc6a08c4b20ea35ac33b8675232219e479691490cf93cb633786730cee12cc7968f1319fa26b44e08cb7232223546ff88971c02215479f91471d6e41ec7bf8fd71ba2288433c81011a5222b46f58c13184e35ac33e8d2b180646e470c9075062e17b43388f31020606fc2088d4119562ccc7d58d67179643a459f8e45179a168466d8f5d22ee33c45188faf1c3a278c7db90331bfa2f8c6fd91cb148a3ae47cf89c920ba))) (q (ReplayFast.packedGroup 2 0x19cc25984110bda2d44337867309660e94625858b1f0a3504320907505123eac5998bab1ef23f042738dbf203e3e446de8f5d16d23f927eecc4b0cde19dc7c28d6b20ea19f40b38fdd1a8219c42c583a50cea033c155828f0ce63eac80484b308222ccc6ce8b511ef23f042738bcd22c6450480f81bf19b6) (q (ReplayFast.packedGroup 1 0x41d46a086771fba0c5c7df4fdd9a823f7433b8fbf18953f7683a8fdd1ad619f48a486749fbb312c337867720ea3f7411e8d6b0cfa059c338858b074a) (ReplayFast.packedGroup 0 0xcee456475a90750cf13ad675a8c4aa2b3456433a50759896))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008240800400000804000000000000000000000a000000010100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008240800400000804000000000000000000000a000000010100040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008240800400000804000000000000000000000a000000010100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 52, 85, 87, 174, 183, 206, 219, 226, 229, 235, 250] 0x40008240800400000804000000000000000000000a000000010100040000000 hsat ?_ (by rfl)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j8.mp hpred)
