import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x5602c)) (.fork (leaf 0x1d61ec35863) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xf75e725a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xc157b2f4)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xa21342280d) (leaf 0x13b8c6)) (leaf 0x3bc3f8700df1ac3384f05e)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x20238440861)) (leaf 0xee19c2b837)) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x10e615266)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x12681c)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x142e7e4fa)) (leaf 0x3e8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1e61d439863) (leaf 0x153876))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1035ff260)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x122894)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xc214427811) (leaf 0x13666527e)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ee3cc738e3)) (leaf 0x2022043c871)) (.fork (.fork (leaf 0xce15c27847) (leaf 0x118e2a26c)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xe7dc838e)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x15369f28e)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 20 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 4 7 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 59 [51, 43, 27] (by decide))⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 41 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 38 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 64 [60, 56, 128] (by decide))⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 46 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x18620c21803)) (.fork (leaf 0xde1ac2782f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x12f8ae)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xc8589310)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x12fe5827a)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da3ac568ab)) (leaf 0xfe1ec3986b)) (.fork (.fork (leaf 0x1021041c831) (leaf 0x113e2026a)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xe35bf24e)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x149e8c288)) (leaf 0x1fe3bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10960b414)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x124898)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x13b66f4dc)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xb8569236)) (leaf 0x15626c45883)) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1398c2)) (leaf 0x1b632c4d85b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x12b826)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x15e6b5568)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 6 7 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 61 [63, 57, 53] (by decide))⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 28 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 14 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 43 7 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 2 3 (by decide))⟩,(up h 69 [65, 77, 85] (by decide))⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 49 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x610a212422843084)) (.fork (leaf 0xda1ac2682d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xfb5ef25c)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xc4d82302)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12be50278)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ba3544e895)) (leaf 0x1021e434839)) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x110e1a432)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xe05b9370)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x146685508)) (leaf 0x1da3ac728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1422741081d)) (.fork (leaf 0xf61cc29833) (leaf 0x15587a))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x105e04406)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x123896)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1386694d0)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xb4561234)) (leaf 0x13224444809)) (.fork (.fork (leaf 0xd212422809) (leaf 0x138840)) (leaf 0x1be3746d89b))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x12a824)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x149862)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 21 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 5 7 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 60 [64, 52, 28] (by decide))⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 13 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 42 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 38 7 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 1 2 (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0xda1341680d)) (.fork (leaf 0x10716f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1005f93f0)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x121812)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x13365f4bc)) (leaf 0x1ea3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da3ac668cb)) (leaf 0xf61ac2d83b)) (.fork (.fork (leaf 0xae12423843) (leaf 0x13683c)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xe5dc4250)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x14d693524)) (leaf 0x1ee3cc71873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1722dc1c837)) (.fork (leaf 0xf21dc39867) (leaf 0x2b7))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1338b6)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xdbdb024a)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13f677282)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xbd5732e4)) (leaf 0x3183304e09011a2284200c)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x124e42274)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12c8a8)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1626bd296)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 22 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 37 4 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 61 [53, 45, 29] (by decide))⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 15 3 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 44 7 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 40 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 3 6 (by decide))⟩,(low h 70 [69, 72, 66, 78, 102, 6] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 50 7 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x6604c)) (.fork (leaf 0xe21b43584d) (leaf 0x168eca592))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xf95eb25a)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xc357f23c)) (leaf 0x3282d04e09812a24842014)) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x129e4c276)) (leaf 0x2023846f8d1)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023e440879)) (leaf 0x1021e43b875)) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x10fe18268)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xdf5b736c)) (leaf 0x1161a5)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x145683504)) (leaf 0x3e8770ec1d6388650aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e61dc39863) (leaf 0x154878))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x131832)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xd1d9c336)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1376674cc)) (leaf 0x1de3a473867)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xb255d2b8)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0xb212423809) (leaf 0x11ae2e26e)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xe9dcc252)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1488e0)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(filled h 37 (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 20 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 5 4 (by decide))⟩,(low h 74 [73, 76, 78, 66, 90, 10] (by decide))⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 34 6 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 60 [59, 58, 64] (by decide))⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 13 4 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 42 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 9 5 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 38 5 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 0 5 (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19222424809)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xff5f725e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xca58d240)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x13e84c)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3cc5b8b3)) (leaf 0xfe1ec2d83b)) (.fork (.fork (leaf 0xc611421803) (leaf 0x114e2226a)) (leaf 0x1ea3646a895))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xe45c124e)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x14c691520)) (leaf 0x2023c4778e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x10a60d418)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xd95ab248)) (leaf 0x15629451883)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1418d2)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xba56d236)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x122e3e272)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xf15db256)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x14b8e6)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 7 4 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 61 [63, 45, 29] (by decide))⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 14 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 44 5 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 25 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 11 6 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 2 7 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 18 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 50 1 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da1b42682d) (leaf 0x14f86e))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xfc5f13e0)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xc6d8623e)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x12de54278)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1be36c4f89b)) (leaf 0xfa1ec3985b)) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x111e1c436)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x12789e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x148e8a288)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e61cc31833) (leaf 0x185703604))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x10760740c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xd5da4246)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x13a66d4d8)) (leaf 0x1de39c63867)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xb6565234)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11ee36270)) (leaf 0x1be36c6589b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xeddd4254)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x15b6af292)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 6 4 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 61 [62, 57, 45] (by decide))⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 43 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 24 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 10 6 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 39 4 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 1 6 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x7a0d40e815)) (.fork (leaf 0xee1d439863) (leaf 0x152874))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1025fd260)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xce595242)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1346614c0)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d239c728e3)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11762744c)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xe6dc638a)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x15069928c)) (leaf 0x3d87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xa213c2684b)) (.fork (leaf 0xfe1dc39857) (leaf 0x2bf))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x10d613266)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xdcdb224a)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x141e7c4f6)) (leaf 0x1de3ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xbf57723a)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0xba13425845) (leaf 0x125e44486)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xf55e3258)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x164ec2298)) (leaf 0x7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 8 5 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 37 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 29 4 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 15 5 (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 45 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 12 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 41 5 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 4 3 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 33 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 19 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 51 5 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x5b036)) (.fork (leaf 0x1d61ec3584b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0xf85e925a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x11e88c)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xda1742884d) (leaf 0x128e4a276)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xf61cc35863)) (leaf 0x1ee1dc33837)) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x134838)) (leaf 0x1101d1))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xdedb624c)) (leaf 0x3482d0560a814a28842024)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x144e82286)) (leaf 0x3e8770ec1d63885506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x4207c0e81b)) (.fork (leaf 0xf61dc39863) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x103e00260)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xd159b244)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xe214427811) (leaf 0x136e664ca)) (leaf 0x1ee3bc748e7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xb155b2b4)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1378be)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1298a2)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1546a128e)) (leaf 0x1fa3d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 34 4 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 59 [51, 27, 123] (by decide))⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 27 0 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 13 3 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 42 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 9 4 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 0 3 (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1322240c809)) (.fork (leaf 0xde19c2782f) (leaf 0x1508f0))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xfedf625e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x120890)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x130e5a27a)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3cc5a8b3)) (leaf 0xfe1ec3983b)) (.fork (.fork (leaf 0x8e11421803) (leaf 0x11462126a)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0xe3dc024e)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x14585a)) (leaf 0x3dc3f8780ef1cc3385706e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1622b41882d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x109e0c416)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xd85a9248)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xee15c23817) (leaf 0x13be704de)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xb956b236)) (leaf 0x19a2444688b)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x121e3c272)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xf05d9256)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x15eeb656a)) (leaf 0x2023e47b8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 61 [63, 57, 29] (by decide))⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 28 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(inc h 14 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 11 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(prev h 39 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 2 5 (by decide))⟩,(up h 70 [69, 72, 102] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 49 7 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x640a813024043084)) (.fork (leaf 0xe21b42682d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xfbdf025c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x11f88e)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12ce52278)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee35c5b897)) (leaf 0x3e03c8760e81a02c038)) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x11161b434)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xe0dba372)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1448d8)) (leaf 0x1fa3b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x7a0d416825)) (.fork (leaf 0x1e61ec39833) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x106e06262)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xd4da2246)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1408d0)) (leaf 0x1ee3bc73867)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0xb5563234)) (leaf 0x19224444809)) (.fork (.fork (leaf 0xd214424809) (leaf 0x11de34270)) (leaf 0x1ba36c6585b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xecdd2254)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x15a6ad292)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 60 [59, 58, 52, 44, 28, 124] (by decide))⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(prev h 13 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 10 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(inc h 1 4 (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1021c437851) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1308b0)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xcd593242)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x133e604be)) (leaf 0x1da394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3cc6a8d3)) (leaf 0x10817b)) (.fork (.fork (leaf 0xae13c24847) (leaf 0x116e2626c)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xe65c5388)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1468dc)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xbe15c27847)) (.fork (leaf 0xf21dc33857) (leaf 0x2bb))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x10ce12266)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xdc5b124a)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x14167b284)) (leaf 0x1101e9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x11d80a)) (leaf 0x10f18d)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x125643484)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xf45e1258)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x14c868)) (leaf 0x5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 8 3 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 37 5 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(bitC h 60 0 3 (by decide))⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 15 4 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 12 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 41 4 (by decide))⟩,(bitC h 51 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 5 1 1 (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 19 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 51 0 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x79072)) (.fork (leaf 0xfa1b43584d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x12e8ac)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xc3d802fe)) (leaf 0x115195)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13c848)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023fc4087f)) (leaf 0x1021e43a859)) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x110619430)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xdfdb836e)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x145e84506)) (leaf 0x1fa3b4758e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x13e26c0f81b)) (.fork (leaf 0xf61cc31833) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x105603262)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xd2d9e33a)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x137e684ce)) (leaf 0x1ee3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xb355f2bc)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0xa212422809) (leaf 0x11be3026e)) (leaf 0x3b03e0700d91ac3204c058))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xeadce252)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1576a7290)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 9 1 4 (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 60 [58, 64, 44] (by decide))⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 13 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(inc h 24 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 38 6 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(prev h 0 7 (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 30 6 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0xba1340e80d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x151872))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xffdf825e)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xcb58f240)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x132e5e27c)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da394668c5)) (leaf 0xf61cc3583b)) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11562326a)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x128820)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x14ce92522)) (leaf 0x2023c4778b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x7e0ec1b833)) (.fork (leaf 0xfa1d439835) (leaf 0x2b3))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x10ae0e41a)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x12581a)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13e675282)) (leaf 0x1f23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xbc5712e0)) (leaf 0x19a2744680d)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13a844)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xf25dd256)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x161ebc296)) (leaf 0x3f47d0f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 7 6 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 61 [57, 53, 29] (by decide))⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 44 6 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 40 5 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 3 4 (by decide))⟩,(up h 70 [78, 102, 6] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 18 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 50 6 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x12620c09803)) (.fork (leaf 0xde1ac3384f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xfcdf23e2)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xc758730c)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x13d8ca)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3945a8a5)) (leaf 0xfa1ec3583b)) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1358ba)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xe2dbe24e)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x14968b288)) (leaf 0x1da3945686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xee19c1b827)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1568fc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x108e0a264)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xd65a5348)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x13ae6e4da)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x11b806)) (leaf 0x13623445883)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11fe38270)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xee5d53a8)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x15deb4294)) (leaf 0x1ee3cc6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 6 5 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 61 [62, 53, 29] (by decide))⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(inc h 14 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 10 7 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 39 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x7e0dc0f817)) (.fork (leaf 0xf61d439853) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x102dfe260)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xcf597242)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0xe214427849) (leaf 0x134e624c2)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ea3cc728e3)) (leaf 0x1021fc3783f)) (.fork (.fork (leaf 0xce13c23843) (leaf 0x117e2844e)) (leaf 0x1ee37c6b8c7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xe75c738c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x14785e)) (leaf 0x3e87b0f41e638859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xde1ac2784b)) (leaf 0xee1cc33837)) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x10de14266)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xdd5b324a)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x14267d4f8)) (leaf 0x1d638c5586b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xc05792f0)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x126e46274)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x12d82a)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x1656c3584)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 8 7 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 37 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 63 [64, 55, 31] (by decide))⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 29 5 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 15 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 59 [57, 51, 27] (by decide))⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 12 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 41 6 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 4 5 (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x5702e)) (.fork (leaf 0xf61ac2582b) (leaf 0x14d86a))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xf7de825a)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x11e80c)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x19a14426845) (leaf 0x128649276)) (leaf 0x1101df)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xee1cc33863)) (leaf 0x1ee1dc33857)) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x10e615428)) (leaf 0x3a03c0700d119c32048050))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x12689c)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1438d6)) (leaf 0x3e8770ec1d63285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xee15c1b817)) (.fork (leaf 0x1e61d439853) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1035ff3fc)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xd0d9a244)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x136e6627e)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xb0d5a2b2)) (leaf 0x2022043c861)) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x13783e)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x129822)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x153ea028e)) (leaf 0x1f23d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 20 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 34 3 (by decide))⟩,(bitC h 46 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 59 [51, 43, 123] (by decide))⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 26 7 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 23 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 9 3 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 38 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 0 2 (by decide))⟩,(up h 64 [60, 48, 128] (by decide))⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x12222408809)) (.fork (leaf 0xfe1bc3384f) (leaf 0x150870))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xfe5f525e)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x120810)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x13065927a)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1722dc5a8b3)) (leaf 0xfe1ec3985b)) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x113e2043e)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xe35bf37c)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x149e8c516)) (leaf 0x1de3ac7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x15787e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x109e0c264)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xd7da8248)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x13be70280)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xb8d6a236)) (leaf 0x1962ac45883)) (.fork (.fork (leaf 0xd613425843) (leaf 0x12163b272)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x12b8a6)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x15eeb6294)) (leaf 0x1ee39c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 61 [63, 57, 45] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 28 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 14 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 43 7 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 11 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 2 4 (by decide))⟩,(up h 69 [65, 85, 101] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 32 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 49 7 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2402803004003004)) (.fork (leaf 0x1da1b43584d) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xfb5ef3dc)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x11f80e)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12c651278)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3545a895)) (leaf 0x1021e42c839)) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11161b268)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xe0dba24c)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x144858)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x14227c1081f)) (.fork (leaf 0x1e61ec39853) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x106605262)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xd45a1246)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x140850)) (leaf 0x1ee3bc738c7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xb4d62234)) (leaf 0x15224444809)) (.fork (.fork (leaf 0xb214424809) (leaf 0x1388c0)) (leaf 0x1ba36c6589b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x12a8a4)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x1498e2)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 21 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 60 [64, 44, 28] (by decide))⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 13 7 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 1 3 (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x108a0f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x130830)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x121892)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x133e6027c)) (leaf 0x1d2394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba36c6a8d3)) (leaf 0x2f43e83f07c0f61a82d03a)) (.fork (.fork (leaf 0xce12423843) (leaf 0x1368bc)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xe65c5250)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x14685c)) (leaf 0x1ee3cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x20230440841)) (.fork (leaf 0xf21dc39857) (leaf 0x2b9))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x10c611266)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xdbdb035e)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x142854)) (leaf 0x3d03e0780e91cc32054068)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0xbdd742e6)) (leaf 0x3182b04e09011a2284200c)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x125643274)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xf3de0258)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x1626bd578)) (leaf 0x2023fc70881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 37 5 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 61 [62, 63, 53, 45, 29, 125] (by decide))⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 15 4 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 26 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 12 4 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(prev h 3 7 (by decide))⟩,(low h 70 [69, 72, 66, 78, 86, 6] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 19 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 50 7 (by decide))⟩,(up h 128 [127, 112, 64] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x73066)) (.fork (leaf 0xe21b43582d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x12e82c)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xc357f2fc)) (leaf 0x10f195)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12a64d276)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2023f44087d)) (leaf 0x1021e43a869)) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x110619268)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xdfdb824c)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x145e84286)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0xf61cc31853) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1318b2)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xd259d338)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x137e6827e)) (leaf 0x1ee3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xb2d5e2ba)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0xd212423809) (leaf 0x11b62f26e)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xea5cd252)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x156ea6290)) (leaf 0x1ea3cc72875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 5 4 (by decide))⟩,(bitC h 9 1 1 (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 34 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 60 [58, 64, 52] (by decide))⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 13 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 38 6 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 0 6 (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x7a0b40e80d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xff5f73ec)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xcad8e240)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x13e8cc)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba354668c5)) (leaf 0xf61cc3585b)) (.fork (.fork (leaf 0xc612c21803) (leaf 0x114e22442)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xe45c1380)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x14ce9228a)) (leaf 0x2023c4778d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xea1cc1a833)) (.fork (leaf 0xf21d439835) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x10ae0e264)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xd9dac248)) (leaf 0x16629451883)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x13de74282)) (leaf 0x1e23a4728a9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xbbd702de)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12363f272)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xf1ddc256)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1616bb296)) (leaf 0x2023f47a8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 7 5 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 61 [57, 53, 45] (by decide))⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 14 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 44 6 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 25 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 11 7 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 40 4 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 3 3 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 18 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 50 5 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x11620c05803)) (.fork (leaf 0xe21bc2782f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xfcdf225c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xc758723e)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xde14427847) (leaf 0x13d84a)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1da394568a5)) (leaf 0xfa1ec3983b)) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x13583a)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xe25bd24e)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x148e8a512)) (leaf 0x1da3946686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xde19c17827)) (.fork (leaf 0x1e61cc29833) (leaf 0x15687c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1328b4)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xd5da4346)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x13ae6e280)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xb6d66234)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11f637270)) (leaf 0x1be36c4d85b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xee5d5254)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x14a864)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 6 5 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 61 [62, 57, 29] (by decide))⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 14 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 43 5 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 10 6 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 39 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 1 7 (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x13a2540e815)) (.fork (leaf 0xf61d439863) (leaf 0x1528f4))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1025fd3f8)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xced96242)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xc214427849) (leaf 0x134e6227c)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3ac728e3)) (leaf 0x1021fc3d86f)) (.fork (.fork (leaf 0xae13c23843) (leaf 0x117e2826c)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xe75c7250)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x150e9a28c)) (leaf 0x3e87b0f41e634859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xbe16c2784b)) (.fork (leaf 0xee1cc33857) (leaf 0x63e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x10d613424)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xdcdb2362)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x14267d284)) (leaf 0x1de3ac6586b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xbfd782ee)) (leaf 0x16625449883)) (.fork (.fork (leaf 0xda1742684b) (leaf 0x126645274)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xf5de4258)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x1656c3298)) (leaf 0x87))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 8 6 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 37 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 63 [64, 61, 55] (by decide))⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 15 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 45 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(finish h)⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 12 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 41 6 (by decide))⟩,(up h 117 [119, 101, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 4 4 (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 51 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x5d03a)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xf8dea25a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xc2d7e23c)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0xba1442680d) (leaf 0x12964b276)) (leaf 0x2023846f8d9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x2023c440871)) (leaf 0x1ee1dc2b837)) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1348b8)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xdf5b724c)) (leaf 0x10f1a5)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x145683286)) (leaf 0x3e8770ec1d63886506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e61ec3b873) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x103e003fe)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xd1d9c244)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13766727e)) (leaf 0x1de3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xb1d5c2b6)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0xa212423809) (leaf 0x11a62d26e)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xe95cb252)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x148860)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(filled h 28 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 5 3 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 34 5 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 59 [43, 27, 123] (by decide))⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 17 1 1 (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 42 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 9 5 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 0 4 (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x15222414809)) (.fork (leaf 0x1de1bc3384f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xfedf63ea)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xc9d8c240)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x13165b27a)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x17e2ec5b8b3)) (leaf 0xfe1ec3583b)) (.fork (.fork (leaf 0x9611421803) (leaf 0x114621440)) (leaf 0x1b235462895))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xe3dc037e)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x14c69128a)) (leaf 0x1101ef))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x720dc1a833)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x10a60d264)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xd8daa248)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x141852)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xb9d6c236)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12263d272)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xf0dda256)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x14b866)) (leaf 0x2023e4748d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 7 3 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 36 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 61 [63, 53, 29] (by decide))⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(prev h 14 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 44 5 (by decide))⟩,(bitC h 54 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 11 5 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 2 6 (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 18 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xfa1b42682d) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xfbdf03de)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xc658523e)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xde1442784b) (leaf 0x12d653278)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba36c4e89b)) (leaf 0xfa1ec3986b)) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x111e1c268)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x12781e)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x148689288)) (leaf 0x1fa3b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x15a29416825)) (.fork (leaf 0x1e61cc31853) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x107607262)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xd55a3246)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13a66d280)) (leaf 0x1de39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xb5d64234)) (leaf 0x19226444809)) (.fork (.fork (leaf 0xd216424809) (leaf 0x11e635270)) (leaf 0x1ba36c4d85b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xed5d3254)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x15aeae292)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 6 3 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 61 [62, 57, 53] (by decide))⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 43 4 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 39 4 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 1 5 (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xde13c1780f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x101dfc260)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xcdd94242)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x13466127c)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3cc6b8d3)) (leaf 0x1021f43d86d)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11762726c)) (leaf 0x1be3646b8c7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xe6dc6250)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x14fe9828c)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xde19c27847)) (.fork (leaf 0xf21dc2b837) (leaf 0x2bd))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x10ce12422)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xdc5b1360)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x141e7c284)) (leaf 0x1da3ac658ab)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x11d88a)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x125e44274)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xf4de2258)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x14c8e8)) (leaf 0x85))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 8 4 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 62 [61, 64, 54] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 15 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 45 5 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 12 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 41 5 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 19 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 51 1 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2102202402803004)) (.fork (leaf 0xfa1b43582d) (leaf 0x14e86c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xfadee25c)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xc4581300)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13c8c8)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1da3345688d)) (leaf 0x1021e434859)) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x110e1a268)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xe05b924c)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x146685286)) (leaf 0x1da3ac728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xf616c1d81b)) (.fork (leaf 0x1e61ec39863) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x105e04262)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x123816)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x13866927e)) (leaf 0x1ee3a473867)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x11a804)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0xb212422809) (leaf 0x11c63126e)) (leaf 0x1101d9))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xeb5cf252)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x157ea8290)) (leaf 0x1fa3d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 21 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 5 6 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 60 [64, 52, 44] (by decide))⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 13 6 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 24 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 38 7 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 30 7 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x13a2340e80d)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x1518f2))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xffdf83ee)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0xcbd9031e)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13365f27c)) (leaf 0x1e63ac71863)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ea3946a8c5)) (leaf 0xf61cc2d83b)) (.fork (.fork (leaf 0x9a12422843) (leaf 0x115623444)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1288a0)) (leaf 0x17a2c4568ab)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x14d69328a)) (leaf 0x1ee3d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xf61cc1d833)) (.fork (leaf 0x1ea1d439835) (leaf 0x2b5))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x133836)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xdb5af24a)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13ee76282)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xbcd722e2)) (leaf 0x19a2b44680d)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x13a8c4)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x12c828)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x161ebc576)) (leaf 0x2023fc778bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(prev h 7 7 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 61 [57, 45, 29] (by decide))⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 44 7 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 12 3 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 40 6 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 3 5 (by decide))⟩,(up h 70 [86, 102, 6] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 50 6 (by decide))⟩,(up h 127 [128, 119, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14620c11803)) (.fork (leaf 0xde1ac3382f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x12f82e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xc7d8830e)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xde13c25847) (leaf 0x12f65727a)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee39c5b8a7)) (leaf 0xfa1ec2d83b)) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x11361f26a)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0xe2dbe37a)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x14968b514)) (leaf 0x1e23bc758e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x620bc1682b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10960b264)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x124818)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xee1642b847) (leaf 0x13b66f280)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0xb7d68236)) (leaf 0x15623445883)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x139842)) (leaf 0x1b634c6585b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xeedd63aa)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x15e6b5294)) (leaf 0x1fe3dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 6 6 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 61 [62, 45, 29] (by decide))⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(prev h 14 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 43 6 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 39 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 2 2 (by decide))⟩,(up h 69 [70, 65, 85] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 49 6 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1e61ec3a873) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x102dfe3fa)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x122814)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13f8ce)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1de3ac738e3)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11862926c)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xe7dc8250)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1478de)) (leaf 0x3e87b0f41e638869072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xee1cc2b853)) (leaf 0xee1cc2b837)) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x10de14426)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xdd5b3364)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x142e7e284)) (leaf 0x3e8770eb1c43285506a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xc0d7a2f2)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0xba14426845) (leaf 0x13b846)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x12d8aa)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x165ec4298)) (leaf 0x4f01e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 29 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,(up h 59 [57, 43, 27] (by decide))⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 12 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 41 7 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 4 6 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38c623f845c9c5f190c3b2873a9c5b1a243468d849c571174714c35306a2360a713c805045621741134e2586620cdc6c34e2398d631ea6eccdd915d538866ec8ae89c3f37645734e1d9bb22b9270dcdd915c536ae6d589fa9c3336ac4fc4e179b5627da70acdab13e9384e6d589f29b4f369c4f64e119b4e27aa707cda713d138366d389e69c17369c4f24dad9b5a273a704cdad1399381e6d689ca9c0b36b44e44e039b5a271a700cdcb137d37fe6da89689bfb36d44b34dfb9b6a25926fccdb512c537de6e089469b7736ec49b4df59b7624d26decdbd125136c66de89269b8b24646e28db1121537ce6e289069be31fdc2c24def8fee14226f6c7f709e537ae3fb84f09bd31ffc0478de7876e03da6f2c34f1b05378e20e8de185820c8a6efc5590ab62062664ccc91b05377607d87fe9bb72bfc1618b009bb32b7c6c88ae09baf17ec2fe85ff0c02362433d867f103137560d488029ba71ffc07b8c9b01f9374602a88029b9f24fc28389409b9b145c04988049b5b270c6c789c49b4f27844f18da9900605140a388050b1e202a6dbc9d110ae274a6d9c9fd13fe36be0bd88029b5727bc6cb89f09b7314cc06588069b9326bc4d6898110a2260a696c99701e226626e5cdcb1352265c4cc8dbf1b96370c6da89a91a5a25644b489791b9636d46e089a91a5a26ac4c789911302260c4ba89671b92255a6dfc84d12d934b64cc8997129e21044a84dcb9b9634b46da896b1b8625746df894d1b7624f46dc8dab1b5e36cc6db8da91b4e31e463b88cc9b4f369c46d4da99b5223a26dbcdb711e536ce6d989009b5f36bc4884dab9b5624826dccdb9125d34b66da8dc31b8236ec6de897d12fe25b44b4895912b6253c4a88949126e24a46968db11b5a2424485890511f234bc47b4d2d9232244c48a80f51a59372e6da8dc31b82264c4ca89811306371c4bc896912b637264a3893f107625026e3c983130221244b64dc59b8a23d46c588f69b8b36b447c4d2d8aa61ffa6dac95f1b2a25826e1cdc11b7e252a6e0cdc11b8636d46d88dad1236247448a89091216241447c8d2d11ed370e6de892a9b8336ec49c4dbf9b7e36f46dc892c9b7f36ec49d4dbd9246364c4924dbb926236344994db99b5636d448f4dab9b5e36ac4874daf9b6636bc47f4db39b6e36cc4784db79b6e36e463b8c75119536e66d388d89b6f36a44734db59b5636c44864dab9b5e36ac47e4daf9b6636bc4774db39b6636d463a8c73119136d66d388d69b6736a44724db19b5636b447d4dab9b5e36ac4764daf9b5e36c46398c71118d36c66d388d49b5f36a44714dad9b5623ac6d68daf18de31b44614daf9b4e23426d6cda911bd36ae6d58dad18e231bc4624dad9b4e234a6d5c8e11b531fe446e4da78fea233a6d2c009111a002a6d1c0091116002a6d0c0091112002a6cfc009110e002a6cec0091102002a6cdc00910e6002a6ccc0051052001a6cbc005104e001a6cac005104a001a6c9c0051046001a6c8c0011042000a6c7c001103e000a6c6c001103a000a6c5c0011036000a6c4c7fb0fee20526c3c7f90fea204a6c2c7f70ff620426c1c7f50ff2203a6c0c00b0fe600226bfc7ef001535f63f5800a9af71f9c0054d798fca002a6bbc7ad001535d63d5800a9ae71ea40054d718e12002a6b7c707001535b632b80069ad719540034d698ca6001a6b3c651000d359632780069ac718cc0014d618c62000a6afc597000d35762ca80069ab7164c0034d598b22001a6abc573000535562b880029aa715bc0014d518ada000a6a7c56b000535362b480029a97159c0014d498a42001a6a3c51f000d351628e80069a87146c0034d418a32001a69fc4ff000534f627e80029a7713ec0014d3989f2001a69bc4f7000d34d627180029a6713840014d3189be000a697c4dd000534b626d80029a57001c26c80049a53001c26b80049a4f001c26a80049a4b001c26980049a47001c26880049a43000c26780009a3f000c26680009a3b000c26580009a37000c26480009a33000c26380009a2f000c26280009a2b0024261800a9a270024260800a9a2312f40044d0f89760022686c4b70011342e24980089a1312440044d07891e0022682c48d0011340e24580089a0312240044cff886a002267ec3bd001133ee16b800499f30b540024cf785a6001267ac2d1000933ce167800499e30b340024cef85960012676c2c9000933ae163800499d30b140024ce785560002672c2a90001338e153800099c30a940004cdf8542002266ec15b0009336e0ac800499b3055c0024cd782aa001266ac1530009334e0a8800499a3053c0024ccf829a0012666c14b0009332e0a480049993049c0004cc7824a0002662c1230001330e0538004998302940024cbf8146001265ec0a1000932ee04f8004997302740024cb78136001265ac099000932ce04b8004996302540024caf80e20002656c06f000132ae0368000995301a40024ca780ce0012652c0650009328e0318004994301840024c9f80be001264ec05d0009326e02d8004993301640024c97804e000264ac0250001324e0028023000d32460028021000d323e002801f000d3236002801d000d322e002801b000d32260028019000d321e00080170005321600080150005320e0008013000532060008011000531fe000800f000531f6000800d0005) (q (ReplayFast.packedGroup 6 0x15543ff8999133a261c7988db912d936fe3fe810d0ffe265c4ce89871e6236ee2a1896c9ed73dac6dd8999132e36fc6dd89971f023dac7bf8f31131225bc6fc8f131b9e37d46d88f2d1be6240c41789049f0336ec4cb8f6b0ffa260c4c38f7f1e6136fe4c089871b7e3cc27bfc0b312d93df60c488009ef70bb41798d829ef320343ec85db1e013dde40584811016050c6fe4f75818e030c6c14f7381fa1ffa7b8c323064e0ad46538d869edf1e14458877e9e5b3cb448b4dbb9b762682790cf21187d3db67908c3c9ed736ec4d14dcf9b9e250a789cf1312a53da63cf87849ecf201404782991e353d9632286f70d593d8e1cf83a31012191435a4f6198321e8c60d4f5f96a60ce45aa4f5d950a180c5434f5b97261b1c5ca4f5990120c34678830e9eaf2b147998ac29eab2a4c54a8a85150e29e44388a709ea737340468f518bde20127a7c31110113d363fe80e3108a03827a5c2c107bd3d260a183dc9e8f20247a2c315105a0c427a1c1b110053d063fe80eb105a039a79fc4811e353cf6402822f04513cee2108165080d3ce63318f3789ce19b279ac59d0b4a3612799cf331e6a0a7c4014f358c561ffa799c80705220a5c402862f0ffd371640382731d613806403827304b634b60fc81f71b0535466a8880c9b8f05bc7584db59bfe3b326e1c8011bfe09e40c44dc18b4e16a46c24dcb87b2202a6fec4251ded37fe0998583100136b634a86911b09369e3ff8ddd107e04026d5cb5306922d526dbc6e90dde202472c8ed89e5f3cbc6db8dab1b4e38244ef8dad1bfe37f46e58dc11b8636d44df89ad138225b46e38d2d12da26bc4d6893f128203442a587fc9a5b251c4ad8d2d12da26bc4d6894f12a203bc2a887fe9a5b25a44ab896712f6263c69689a49bfb37f44ba8e011b92262a6ffce011b9237fc4c789a71b9627026dbcdb314113cbe50e8a1b1e5e282c6db8a0c9e5f38244ed8e111c3236f66d98a069c1338246de8dbb134e3cbc6ff89909b7b26f46dd89a1132e26644dd89af10a626b26ddcf2f131a262c6e38f319bf625c2797cdfb1bfa25da6fdcdfb1e5e3cc46dd8dbd1e5a3712798cdcf12893cbe78989549e5b200c48a805712253cae5688d9b15a53ca65868d99161d3c9e58d866916393c965de83b9177d3c8e7918c110f36303a791c8091e46303c3ce8c109e472004607841918213c8661d8ef1187137de62d8da318b93c7e6318da518c937fe6fe897b1bfe3c4c6e189589bfb37f478f8dcf1bed3c7e78989569b9f24fc6e787fd00fa25026d9c9fd1b66201c2d589fe9e3b01ec37687fc9e3708844024f19827206dc0d84f17900606ec0248e469e2b2a141258a869e27253c6e689509e2326b44d785650ac63622666c803035233340d64f0f85760bb41564f0d901a1a4c7774f0b97ea0f945fb4f098e7a22bc39f4f07900a3b54782c0871b0d3c0e402813b1dad3c0640687b5116a1ef26f2c34b1bc93bfe11588049dfb32c465a820c9df7118c4064ced86ce33b41b64ef98ffe37446f34ef785820f5277ac7170e323612779c051064536be6d785a3100d3bc63e5846f10193bbe3e3870f0f7d3bb6204840d102d3bae40081651dd3200409881b7031d3b9e118813104253b960ec80729dc702d405c8d829dc30f3c1e68d829dbf102c20788169dbb19e43408d889a13191437486930f8e1ab2685cd991a16342416c4edb8d6222bc3594ccf9016333c66e83da9db338941874ed7846208a276ac221044e333c769c2331b0d3b465fa876917ed3b3e36486cb1b113b36106883904213b2e40382931d9305847244ec787be216c1ec4ec58b82171440c4ec390063a642108e85064606a46758ccd1b0d39a63528e689d83196c6c24ebf9882121c6214ebd90b206ba75dc7230e42361275cca39149d3ade5428237150d3ad631c86b29d6703fc3ff4eb184b6201a6a5c8031cee216c7234d539aa6352a757c5790ae93ab66118d9f18493aae436825a9d53201c1458e789d4f04043ff4ea58ffe20f407d4dcd812237343ff4ea396e22dfa750cbc71b3a2f2274bcc451d2d3a7e3ff829301f53a761e0845c9d3717e44024e9988420c9a741ce83189d3a5e7418c4c9d2b1d8c3b088189d27197c3364d5188ce21ac22e4d639ac63542748c80704ba21a47354e8f80561ff401788090de600b440080310f263a3c017864510113a3e32f866c9d1b16843c24e8b8afa3622744c42106513a1e0ed84629d0b200c2108e469d0731246d08c4a9d0317942f18d849cff16344054e7d8bc2177c6c24e579b52087472b4e7b8b421e1273cc80703de39aa6a5cd4b0b7539de0d988029ceb20142fc88a90be139ce0f1825a9caf395c4024d519aa23612738c6450f8e1ce2737c8070b42184a736c25d100d39ae12c88069cd31a8c6c24e678cbe1e0a732c4af101a1c7c3c24e639b421252730c8070526098a72bc5db1cad397e13188069cbb11844064e5b8a621ff272cc2e105b6360a71dc2e91c75395e40287db0bdd39560a183d49ca720342ea8e518f9a1eda727c80704de078c12f4e4d9b1e15dc2ce85749c9707541314e4984c621bc12e4e47835a200a722c7bd1019390e39387291b0939061e0847d08b938f63618e3c9c7f0d541ab8d829c7b1b146c44e3b85c6360a71cc80508fa38de04482209c6b04140838d869c67201423f808d0441) (ReplayFast.packedGroup 6 0x1ba43564f2b901612040a090009c3f38748278a9120fa37645528e1f1e52415453e8f2b166a41fc82d8a931c1e2d748408ea315522db45bc8e211c1a2cdc5a58b5f16de2dec8308b8d20ce2e748348bab20da373c8398bd71d062f7c7088bed1c462fec74b8f25207d42165ba8b88a1072dd45c2508196ae2daa793cf27168541fe5978b429c1f2cbc5a44f2b9e56383a794cf2b1e5141f65458aa0a05f2a2c55350379e5a29d270eca5f14e9386e52f8a7a9c07380c5274db39b6628aa70bca11145540d66d98a24a07728445125039a07240ec5ac50399e4e40e45a24f279e4e40d470b8e1b15e93c9e7938b30a06b40d470e9037157140d68199035154540ce8189033151940c6796903114ed3cb6796902f14c13cb67018f2d14a1380e7058e031475382e6d98e0b144d36ce7098db3142541ee63f8c7d1b16014472c8028a0f30ee43804e579b9a3ccc72b50778e0a143283ac7e90f4d41063f487749e431fa43814df78fd21b3a791c7e90d0937ee21984309c1338246fd4f139c1226747898f231369384e7048e131bee267a81ed03d1e413ab67569040a0e740f4820507197e23002837cbf317fd41b65f88bfea0d72f645f2506997b22f8a833cbaf1be941965c88ba2a0c72e3c5d1506197222e8282fcb8f174141765b88b80a0b72d3c5b1505996a22d8a82bcb5116c941567028b3a9bb32ab46ec5053955e3762828ca83152d413e5408a96a09b2a0c54c504b94ae29aa824ca5914d93cbe7978a46a08f3cbc5224dfb933a384a704ce091bf625ca704c96f1311388e6298e229c0f31447114e1198a6315a70ccc5118ad41168228a2e9b7b41145164f2fa08a3cbc5184e159c2a2852822d0451b7a38647088e071c122772822ce151431410e70a8a169c4731547114e83988e3a0a790cc371e41410661a8f209edb30cc7b6503f98623db2756cc0d1d5940f66058eac9be730246f94f25980e37ca6d8cc051b6137d65dd8df49b9f2ee46e74ea1976e3a847928bc09d433a845e5503b968240e67938b2c9c0b2bf47024e0d95f63832707caf91c1d376e57b8e0e9e532bcc70b4f279c363c9c7948af11bb62c0a794cf2916213c9e7938b1e9bb32b046ec4e21957e388270fcabd1c3d3d5e55d8e1e9e572adc70e4e1ba06e386c7958ab51eae2b1a795cf2b15a940de54f9035951240ce539903194ba40be5268f2d946e380e5118e0b9b66283a709c9b31e2536ce7918db31c26382c4ea89b11c0536ce6d98a009e47266c6fbc96f130937e64828df89e3f240c6fc4e239c463c7c6fb8c609e3f3c7c6344e239c463c8c6fb8c5e9e473c7c6334ead9d5a30847918c169d5b3ab46154df39be6307c7918c149be73ab46144db19b6230747918c129b633ab46134df59bea3c945e24df59d422f3a6e7cdcf1e4a2f0a6e7cea1179938167028dcf1bb62c2a6e7cf29163138167938b269c1b38347028ddb161138167948b169c1b3c9c5924e0f9c1e38346ed8b069c1b3ca458a4e0f9e4e2c8a70bce171c1e376c5824e0f9e522c4a70bcf27164137666ec8e171eae2b3a70bcf2b15b938867108e171eae2b3270bcf2b15b5387e70f8e171eae2b2a70bcf2b15b1387670e8e171eae2b2270bcf2b15ad385670a8e171c0e27647074e159b662812789cf131c2a383470289d69e2736cc5014df99bf23c4c6e78df51b6237cc796502d89d63dac3fe502b976a1bbc5d94ed59daa2012715c80d08f638aa814cd8f02ea04f40945027900e05bc6e24f638f8e3d8a812cd8d00f201ca811c80b08f63d2a810c4270f093c3e6c88f0ea03f3634055808900e5407629f88069d5f363c757501b9b1a02340394ee59b1a3b92777ceef10193b5e40281371dad40666c78173027e04a280bc7d710161f6c3ee8e55100939962588e64a02b201c1378e4a9c8339044065013997a32c41b54cc1996633041b5501186e220fc1b5500f91321b8a806c8071d62218412f500b9002062c42a818ca0132034233886f08c1354e6a988009d4b3a9475950079b2a02a2802c4651019400e22e880ca0030f544054fff8bee20127fec5f310093fee2fa88049ff317c44024ff79b2218d27fac75b10153fce3af880a9fe31d744054fef9b3219626d1cda309713fb607387fc9fd736441564d9d9b3a1c2a7f4c67110113f9e33788089fcb363c0944fe39b3a0efa7f0cd970b313f7e6c680729fbb03843fe4fdb81d61ff27ecc0e30ff93f5e07287fc9fab03a43fe4fd3861a20227e8cd8b00513f3e0d788029f9b0c2c4044fcb9b320b627e4c3d710153f1e1ef880a9f8b0f744054fc387b6202a7e0cd9702b9367e6cf84369f7f06ac4014fbd832220027ddc18b10013ee66c9806a9f6f061c4004fb5831a20027d9c18f10013ec66c785749f5f08944024fad844e20127d5c2231009366e6cd82a29f5308a44024fa7862a20227d2c31310113e8e18788089f4316f44004f9f8cd620227cec5bb10013e6e33688089f33368c3f64f978f7220327cac7bd101936966d287f09f271ed44064f918c26201a7c7c7bf10193e363dd880c9f171edc4064f8981f21ffa7c3c0f70ffd3e1622f880c9f07097c4034f7f84c2201a724ce49100d3e066d284be9e630f8c1f388169b7f1e6477887389ed7010c020880909de2002703ce071ed626dc4dc89af135a37246df8f6b136e37244d689af1372))) (q (q (ReplayFast.packedGroup 6 0x383688b8e0ca0ab445c82a4dbda21636f28fcd10b1c2936ce8cb910b1b65411688590449e4f465c88591171e4d40de8859197206d40c68859197206140e68cb910b222e40e45b55035a32e442c81a51f7a32e442c8198aa09c07442c8cb8e029c17442c8cb8e0a9c27442c8cb8e129c13442c8cb8e089c3f37e488b8f612056387a796d10b232e3cb453d504ba08e412a824d047209141ce7b090729d5b3d847564df39ec237ca792cf611e4941ae6fc906aa0d337e48344dcfa056373a6fad02b176237d28facdf917a947ce6fc8bd6a3e314a42968d84a3df1ff408380391fb547b60a08fe4a3d7201c1469014a3d305cc0bb8d82a3cf202c8f2c1431f51478e4038f7f109e397a8f0ceb71525477e3ff83b71ee6377404580511b053f567ea882b1fd9477635788ab0d61476e34c869b1b093e5e3ec87c71f2d45ae376916aa3b32a141248a86a3af176c73751d586ee0dfc40b51d390120cdc01d8fa4a3a3201c137900c9d0f203423f8e86a39f0d641ad8f1aa39b26bc2aa89ac9f57201424081431f55472e6ff85810425472638790af0e7d471e84691931b094716403817923870a2c7bf51c18c8636228dfc807051a02bc7c151bda32e442c5108e02a3771c547c751b984f23f628dbc333066a205a8dace25056e0cb28d9c07d0d5946c63fe8fd710723f528d7c07b0466084a8d6c8030516050c7a151ab8516397a8d4cb3f16be2d848d3cf5f168e2ca459951a5946645342e08800a3472d6c5ae8f5f165241fa8d0ce83207e3a5c8ca519f9ff2228c7a8519d895e3c028cdc0bd04de12bc80651998ed20fbc4055157884210b432f8f2f8f1e1e1a8c9c7c71e3f18f439c5047a216411c78f8a1f205a464c7974f1f9b7a3cba816d14d141537e65e890cf17a5442e4e88dff13a53d867b0880b2216200a8cbd1971bf240b478f51979002465c6fc91570ffa13b478f519790123c7c0228df8a32b316471151939c2a41128c8c41d080d463e40582c1231b10748004e8f808e3a3c7e84dfd9bfa202a8c5cb3f168d46263b8876f1b11461e214841f0f0546160bc817b0f01460e1d48398a20f201c0579106a027404c6608fdaa3031f6438f87c0a2ff10a420f8786a2fb26bc08689aca2f71ffc8bcc5390a7a36128bbcd851d761634726513790121ba489b517580a245c28b9c7150f8145c60198fd0a2df20246c490bb0c8235ac7f4516d8fb6120c1b8516b8a0a1ab28b4c8910d69459e20f8406a2cb201c0bc8e9185263a428b1c80300a6200c212814302ee37528b0c2bd1fd544660409118a2bf0a4c3ff511196da2df45c591109f2f1c3c7cb4fe79fce3fa28aec33f1b0d4456403828b2229456e51981c9146945661b08b829e272a143028a869b93288481d4e099c12372478951579e3e3dac6fc515596b6454e5998b46a2a328cc2df8a34a29f2fd43b88bf699433fb46508fd8a29b28cc0df8a34a2972e4c1c18b949b97202c6e588771f8945265ee8beaa28f296c5315145820e1ffa89cc72b2271450e5428607150d3b3e5c98ecf172945066a48d450d6144fe08c8d86a27b1e4c3c04d478d6a351c356513b8e2a19143c790fea27318e47fb51378c8e34e289ac1131b3544ce17882eb1b0544c60f581ed1b0544be0ef81e11b0544b6403827302c239b2895c7d7090a202a888d0652112419c5d590691b9e444288ec5fb22393f9e4478fe6a25315fc3b38736a24f14046c251258072361a891c9af135a448608b811d1b0d447e3ff82931f0d44763008818a2372e2c5ce511980ea3f7a88bcaed0c8e2bba88ac1791cd5428e02990a29cf30a3473c4d379f3a34dc7d051139e6a1e02888d06d17ae4424887cbdf221b2fb45fd510b983210a460d5109a0e63c94741903f1c323a5c7035107900e09cc76551058bfe3622881c295102d44065318a78a1ff1ce46ad8740a1fb357c6ac8ffea1f720243c790f98c8a34e67cd8d391fd143b63c7870d21d943de32287d50d5943d640484e90f323e6a879c80704d60a1472450f18a2a1f847a850ef900a12040a18f66a1db42bc85d50b3a1662012875c47f100943a605b80bb1b05439e4048411007e3f4a872cfaf10b23eb2871c57f0ee21cda870c58b1ffd42c60f790b0a1bf203423f8d50a1bb048408f8816a1b707a40f3908ea1b3201411881371dfd435e0b58d82a1ab0ec40588398a1a70a2c13250d18b3e166c6c250cf8e5e2034866c3cb0e4a202a865c7150e1a354423d880aa19304b409f8fe4a18f0d3c05b8ee4a18b04b40af8fe4a187201411980871f5d430628087d5217942fe2cd8eaea17b191484350bb8e821cfc32090b98afe36226b3c73f1ace1ce285bc7110e26361285ac63b1fed42ce28885ff1d36227c7fd50b1817a425a857c7650ece3622856c7c91f1542ae28387fca15320040dd8e47807a402a77fc8051f52210c77f4ebd90063af472350a78b421e443c450a585ca02ec84850a3806602ec0b18fd0998b0afc7f54cc7998e331480150a183ea07cc6c1509f8ffa09e403c8fd8a13b0f241e38d82a1373edc42f8f7ca13306dc0dd8d86a12f0a2c139816104c93b1e763880a9dcb023403c8ee4a12b200413c812d1ef9424e40687c70e2a3e2a848c03502fa3f42847c2f505ee360a846c71b0e3a3612845c6ef0dd21bb440487fd082200fc7d15089973e2e1c5b98b76a10f) (ReplayFast.packedGroup 6 0x4a8e32492a2a543347c950502b9a3e40aa905c80d03ca482a975c4b104de02f40bc90d2a197433c86551e7876e14943ff52378d2648da960cd1f25814ace34592b2a2571f6c40287d72256479a8ebd1d7100d46ee8dd880ca2eb02b48ba4f979f2e203289cc65d227142c625790b0a193057c864526b901a1f1c38787b6a1230ba48484f399e7220227a4c80b08fa3d228b0c2ed22c134666908d18a54b013c9524f459e8a2022911c6a324453c2e5fa8bf71e1649aa93ad275100d4ba64058ceb19f20f5a6f7d0ab1bdd46968d28a349c2f410c70b52e79e66189c724519fa33e2012972c6670cca3612971c7d71f1d4b86322878f1f354b7e3e38d66a5bb1f347c652db87864b661e28d82a5af20347708f84a5ab1f1c40652d38c8a20228b0c3c322c14b465d58dce9ca720343968e52a59f014c7e852cd882e368a965d09d22c14b2638a87c71f1d4b1e0678d82a58b15ec7d852c38e3e2032960cd1b0d1219349504f998fa63e6295fc1e325794ace3e692b2a57b09bc10752b38b9a491a8bbc3b30731346668e8d190b9245da6dcc0c1018a360a77ecefd087a11441dc88990ffe200c6dc8531100e4acc0278e29025a4af44004db991321ffc90888030772324464787fd1c6a02147b95211a42236e43fe52bd900622643ff86d10db20ee440492bd11321ffc40183b91922323c29885490ffa38d40428f72a57b201c065829324121ff495dc64521e93dce3ff8f7310663aca833d06720d14ae6160880aa56f197c40452a5815a058c8b8529fa53e4a9440b52b59c16380c75c914d143d4ace9598251049a33b2959ccb919623e2412a8eb29d4f1ffc7b988351d4d32c66588cb5041d4ac63fe807b1e814abe5cc92ada3ea2e9c7504ec594663b1451a52a79466072c51a52ab8ffe015474f50e5a1ca201265eccbd1986083a65cccb9197e083a6aecd5d1b1132ee6488c8f135e26b4891810f0ffa47343ff52a98f9e3e6277ec43d08a23bf4954843d08a23bf465f8cbb04164aac1378251049a1ff429292a70ffd4aae21e84511dfa32fc403853f0a921ffc95588070a7e0edc3ff52ab9ee63acc4198802a5530844766820d0ffa32e429885350a4a201c3ff824d254f3a9c41a8f72a54b2d4c1a38b54a54742dc31b8ff6a5433bd431e8ff6a53f2d541a18b52a53b0d0c1a38816a53719946e04ec18cc23b0294cc055100540164068f8510fe401292bc80302f2495a94bc5470a8a3aea94ac5a70e461dfa949c8011f7a20c47d950eb8a2243aa948c53524221ff2947c16902da360a7eacfd50ff94a362c087910e714a2e5c9914b19ef33dc6c35289841632ec1085287900a29bc7ae928594f22a3a819c7fd130640ca8cad0551552416c7108ea31c1a417c59b9067169641a45af906d16de41cc5bd8e83171646545ce8e97175640fc6e7910f9e4a47cc8874f199e32200a941c6e910114a0644b86e2a4ff1f348b54ed384623b4a776d1b71dd93f163fe803f04f23f72677d00119de3f1293ec57d0e7149ee40380bd23a149e634e86a11b0949de084810b1e6238d27aaca951eaa29bc53c52759efe211c735527383de07c47c95271865221d4193526f8fae3bba936cf1322863622935c3eb102d49a640082731f7532966528ca71fb9499e0e881d3102d49960458fdea4c702ac0568d82a4c30e9440b525f97562fb46e7925da3e62f7a92dc2c120214966400816b2475495e2108dd49fc7186c3ca8f989ddb102477691ff074a0eb47f152559016107c800525387da1da440552518a8e15146c25087a156421a927cf87108a3e22926c547100d492e6ff8736a493176c923c7db0f8149161b6887506d5490e097873aa483015474c4e8590060134210832719523a1291fc04b1d4948f63e3870f246942ae03e90aaa4772004208922ea47346246c98d86a46f174c3e687c0a46b1cec44d8740a467176c3ec87c0a4631b2c857922d9b260df46c3522f807e3df276cc80905be3b62915c693095a201c2a385452456390c917922d100a176c3ec87c70f8148be34984ad100e151c2a2922b1c861154223853f0ffe1f1c91785db100a023c78d8299100548be3ff87c10fb23d9c401522d827a200a915c44f088e202c8c7813f100548a609f90009d6b1ba475a4f4599e633dc7a252278c9a3fda912c7c90f81488e38d90b49f5f20147d4883d1f5d48864018fcf10663d0a90fc12d04f2082a85ac65b216932661a288169947328c64c8fcea43b00ec6c351458a6215248a28fdaa4370a646ea521986520cb441a92178a7e1ffa90ac70f0fae1f028a2c5310a7e45143fe5213825604d47f24ced9bba32cc7c34dd3a412374c6768d86a42302cc2a187fea41f202401f84151fa535a67f48d391ad1483640486450f1e3fa487d8d699ad23622905c7d91f2548263ff8105010a3dca903cfd919723f5a902c3b7011e0d9a901cf7d19a63eea900c20b19aa083a8ffc1090216205a8feccfb1b0d47ee40085810f223e72819ce091c2645f44cb4e158dde0ee41c286e2a223200c09c81b71f9d37e66cb8d88a057423485a5169a2d21aba7b0cf61205637e45b08b6f16b64442885d10b1442200c4008a0d229a38545148a3ca2133d84884503d9ec240f2833d02b20cd36c67b08db09d4340ac7505043a216410a794d1171e51376e88b8ddaa32f442c8cb9033154d)) (q (ReplayFast.packedGroup 6 0x40c66dd93d9206140d66dd9034a3ef36ec9ec91f69c0736ec9ec8e029c1736ec7054e099b76382270fcebf2662387a75cd3d91d713cb69ec8dbb1e59412e9ec904aa08f4f648238a5714d93a0e75f8e829d2f3afc74b541fa6622db2a0ed3d914a9506e9ec8a52a8334cc45b751058bfa4412a0bc03720f5505601b8fd0a1cf20241cf90e6a0734f649988dbb167e40e28d0cebf1d5a4682a09ceb714dd504640081312526503e66c8210a81b4dfc6ca9188a81720346a881e71c51492e6ff924aa813191c7a3524b8e7622ec92554079522296c70e54058f2216843c05403a6723eea917c78f10124ce43c8922f100150069bf8fc8a7ff20343499092a6b712049ad53fd8482205a817d02f26654fee38f8f78a7f34ce43c053f79012361c71282af1f494fd63c88784a7e71e3c38a8780a7e33bc4322874099ab335477f53ef881620029f6ccdd1b0d4fae1da8f80a7d31c5479753e799b6335c7de53e58c8a4e9a9f1c80d0d264b7275fcebf27c6202c62087e318853afe75f8804a7c731042418c42a0934f6452a9048a7c329fc7aa53df84924f761228d86a7b7059c40153d994924f5c52551e1900a29c453e91e0a7af079440385dd03ba20129eac6f710114f4e01e8ed8a7a349745f653cf8bce4f0a9e6c7650e81435e0b890d6a79741f479453c98eca48d29e3c3af278b0dbc4218370a787296c75b8a6325094f060988192a77f0a2c40353bd935e26b42b0855f10314eee6dd87ff133245f47055033876e015421082df0645384e6dd8e13206536ee4b68dbb24221ffa9bcca6514f24de29dcc6e9276f36b480753b5a3ea2d2a9d9c65d0cc636129d8c78f0e814ebe2e785d11b094eb67719026a757389411f91b6a7531aac45986ae9c27384c70491cd13314e9e37486b4a74b0ad41da832ca74705e48695229901642741609228a033427480c53a18b4e3ec29cfcdff0e71371e403826d100e078c6e34df986fa1b246fc539d85821204902539ba6662a3c552539999b2361a725c80704da392a9cbccbf1b0d4e569ca8f929eaf07548f15333a6663d5a794d3331e5138869998e20a0a74ccc8294dd9a6663762793d3331e4d40e699990389c3f4ccc70f5395914a3e3a6fccdf91b0d4ce63cd933910114e4e1588fea9fa3031c0278fd0a723202c160902319a240029c7c80703c609bc97e538d900e12b49be5195a66629a48288a7d1bb2451c8ca52478d3e491a657c14307c132b66568caf06cd4e2e2c68da924aa200a65bc371196e0d9a8d4cb4d2351394640686931ca14e2638c92c4a70f07a41a9808b20494e165ce908927073d6c5c1514795263d547ae91469cff11fc23d8e7f10094e063ff80551b4d4dfe92991991b0d4df640391c5108e44529bbd37711724dd29bdca330b8628d29bcceb7151d48e68cc92389abb34dc6ae8fa09b4711b46d153778d521a9c39b53758d521a9c39c537388261e6c4044dab96a62d546d5915ca6e31f1c90a536f8bc649429b6c6170c3a20629b5d3591b694da637786e921cd4d9e3778fd2a6cb36646c45239a4a648e29b1ccb925614d8603d80eca31b202c8c6841d26bf33447e34d9d8d8236728c6d18d10154d7638e8eae9d133894744535b9016050c92a5359846a08bc40b4ea781063a9a9abc65f0dd2403a9aacda91c993ebe402823102763eba9a9c32d106a0ca29a8c5d50bae36129a7cb531dba2d529a6c42500aa0c8a9a5c7fd04de4d263fe810525614d1e1d39260a6774cec7d853458b1a3ec29a1cf351b822004403880304da40329a0c5451b8146062e691809cab3954405533f81b2035c7d2533da5e60fc43c2533b9b521634401880b084a400272ac4251ca94ce620c879110014cde77f82311e0d4cd6406871526054cce55992ed156141168228a2114514cc65b4869716cd4cbe2c08645265b1cdc45c87389aaf155c2ae8d889a7b34f46ab8d84a3db075c1e291eca65720243748fe8a6531c7c905532787320e841cd8816a64b0acc7f54e55901611f472a532382e245d2990c73b115a1cfa98fc5370a76361298ec05507660c8a98dc1bd0372205a98cc7151d021f0298bccb9197a32c480353158f0e22843bf5313896205e4132531197162fb45ce92d124b939b65068e17100228f451f914d143e40ea755c807017a09cc4038eab1cd936963ef8da49cf339e4403530f8c7236b47fb50d383aa434a986d2ad26172e645cd8f5b1706420a984c80704de3b8c75853079ba23752982c80704de02f475851c1a3b64a828e4c7c7215e472491e857d23814c0e349904ca6032a141228a86a5ff19943338e7ca5fb201c758884b1efd41363e38ddaa19b202c23d90cd1bf9444e3c89112a0a341448268a85150e29f4538887114dd4bee2568ee120054be63338780a5ef09bc702c1e304c941ae1dc82bb06cd376e4068f8b11523e3a8d5c80702f246aa8f9c7ff132e36ec7044df59bea47ca834cdf520d13d5e7ab8dda9b7b36f45205045a08a290a8f9d1f320d5445e8f98be09d433a845cb8ba89c1b383488b8e0516794bd67068b38a3eb383459b4ea19d4247d26e7cbad1b9d4b1e06692c6a5e710b440152f1a422149c3ff52efa422150c3ff52ed84fa200414086230ff93b0e90885410ffd3ad640486e90c72196c6b48eb4a2f7494440380bf1cda0a4c8bd4e859d0a3b0a965cc852595) (ReplayFast.packedGroup 6 0x4ce4a5e92f310161c343c285a70f0e1994928533194de4cc2a61c801101200fc84a900b1fa63d3c71483a7074a0c6c198831d28df4264a37931aa6cf20241709483297a200c41b88011d8645c2a5ed4bd2906201c400936702c2200a9b3c80703c6200405f8dc4a9833dac01f8f9aa6eb191437490f70faa17ac9ba93a6a4c320248db9260a97b201c400948304f212bca5e865f0dd2403c05f87ff1d96200aa5ec8012906200c88387ff10162024386803f100e12bc97994bd100620044038161290609e4a60828b25de3922a60c8012906200c88387ff100e202c404870d007e12bc9798805298230bca488787201e4ce49b354c196562a7450691f9208a4124a0e8801220e47cc736941b14d241446ec9055167e20247af905b100a29bc53e9147155238848fa8b4b16be506482e8807229a12bc5d28c03292a507c8aa9333154a526475c8a21207552fe0d08fbaa97b19a418b8787201e4ce43778fcca4c349847d351eb900e02bc8f5526797262e54a17838106f2499aa5dc3311f9552e60458366a96f20140eb813d1ecd3f862c587670afe17f47f052659eea4992a5ac20d10aa083aa59d3391e1152c6096949ea95f3ae45324e979d7238727b6cb93172a452c6fc549597ce202c5ed8ed129294fee9fd880c9b6336c47b68e96a95b201c257880d0fb23bbaa55cb35168d37e63658df8a9532d1ca53cb87294b2d6ca51d41f16ed528610b821906cd468e8d1941ea76319149d854838ffa14c4a41549f900209b40b09292a80f105c40b546d856a0cc4195548390021ff4a418803100e09b4a36816105164bc4724546d8ffa14c4a36549ba7be3664936546d9002200ca41946d0ffa1bb4403826d2936197ca4e549b9002200c403826d290651b43fe86ed293a51b4401880b0e1a20145f38c031da2524461789811c2639b4a0d8805141a47e4822941d14d229bc53e9147153a2aa47108b2b23ea2024824905120a63834400914d174a2cfc7af905b16962d7ca0c905d29363ae45329407154a4ccc8aa941f17b65252a4ed00f0ffe4bc4765549b9302384c5068a21207552665329406a8ff4974617947ea92f4ccc5328aa5280f29bc9438a79280d52565c18b7d2901524e5c392ae9e0b0dc41b682b51e0952463ec92ff291f1f1c3e0548d954a4ccaa45cd871c4a3f2aa44c0771fbd47f61b88cb723f94ad6404818102624ad47a75487901200f419b8f4ea90b26043fe87ff132e473481b5483a8da1ff4376880b10024bcc406871f1006520c32f85310efe201c9ed826d241651f2a41c80328da1ff42988b2b1012202c406871f185a2e943fe86ed141a47e48229049283a26047098e6d283629a48288be7170620046018807153a09b490581611bb24154a3e86670cca51ec59f8e51100a29c48f08f5f27862aa45ed905b154a3884768933323ea2ccc8aa91a9283e50645be905d29032e2c832908920ce4b44836925d28ff2fb45fd8f25234151f680792f11cc21ffaa3dc80d0e3e1f6497f8f009ca320349a88e50a8db51b429887fc9f4f3e9c404546d901651b440384af101a1c7c905880104da0e5c401816128f6397aa36d46d0a621ff2a36c80b28da203438f880724162004136880302c2478ca3dc28b266a20127f5c2bb1fd551e68ea808106dd341e2398d0706e151de3868f2ea8db51b429887fca8eb11cc2358efaa8e732dc71252cd84f6368a963d155283d51b6a36880b1002201c13681e30e1a478c7588d11072a0e2c40191950342455c400826d069a0ebc4049293026204b496382bb1fd63e9c7128cb7087211cc96691b69f4f3e9c4188fa4a8e350446c3546f88e632daa36d46d0a621ff2884c0c301163e1a886d06d24ba4434884546d9002201c0b088029d23201c0648e90a8d719143e38d46a8d32fd4a068bf6a8cf2de45c38b7326154b162c692c4a8cb02147b95091809e02b484854618e1a518289fc113227d518e1448ddca1db1f548764ebf9d7e360a8c0c7cd230141ee01a907aa8c31f1c919545f869a0e7c05e8398a49f023c927545d84fe0e9c6d1545b88d6083a840c5371b0940e6322878f0faa1ce2793cf2720724204a2ccf5f1651515e83f9080a8ab18e49135453900e078c98254518b92172c6c2544f8d8a4772a26c809073e3f4aa25c279101a48bc3e391bb254218f43a5924aa893493c3ff54478cbe1e22a22d0d91e0d510e0f1920b83aa482c4025441869a0e7c86a4e31869a38c2a1fc28504ce3dfaa1ec6450d5550ee2108802a14f1c348534e798a62149473c87fea87337fc7845437a7ae176c758826d100d455659f880916563d7c8aa5435a1f643b2a19c307201550c66f991a0a38b201c0ea91c4a85f452ca168d86a3931e448e4542d97260df45ca542b83ce50929b8c68b26e1468e59f8b35168e468a916cb93172a452c9168ecea79b190c9e65429890e11fc7775427a6b23bfa8f6c12d23d94f7e54293df150d50960968fe4a8470d346a854219b2a362295ace25063632da8cad195100d44e6345864d227136ee5c983791729465613482851efd45ae31e916a9d7f38a4787503fa07e3a5a998d3311d7e46529ecd3d91b764ad27b0d3311d7e3d828ded3d91b7646f2884cebf221142069989080a32f36ec9ec9196a0bb4cc482e4ea3a6623a8a6d9cdbb1b653c9e6dd93d91e4d40de6dd93d9206d)))) (q (q (ReplayFast.packedGroup 6 0x527440587fd100a203489c880d0e3e14bc732549d900e527425787fd1002200c0b0826d03c64bc4758549d90061ff472588010cbe1bd4403826d2939392e40088071006058440594bd1c96514c40687d70e3e3a441398f97100a0a2c8ce4e919c962004403880302c23a441458f56a33b3aac8f193d723393e5e40380bd101a20040b094ad286e3e5a7abc80704da3d5a748c80b0ffa20144018801100e058472594ad1d2214943ff54539c962004403880302c212bca2987fd1c96201c25788011006058413681e325e23ac2725c80b297a392c4009211100e09cc401910b051605849778e489c9720343eb8f0ca423201c3fe880110060584885828b0a4a1ffc9088e4aa8f714ac2978d84a217200c40594bd10022014885871f28f61ff499a937129224b048838e7d0a7a1ffaa3dc80704da0584376947b0dda201c136871f29225272a3dd47b265251f2885d10b1002203440194ff100e09cc0b081e325de3ac2885c80b0e1a2024405880129fe00fc40688071006441c3ff8f5f0836126c6878a6f2216506c8f9913514ca29e4a5e8273141a47e4822941d14d230bc5d28b2b02c22a745f38f5b20924bcc601950114b62f6c76892ef21e639240d08b731f764ce43c3866924c22cfc78a8e1eaa03201428a880b0fc2200440381610a724bbc973919f0b1a45e497292c0a9ff200c40387fd0a4a1ffc406880104da4bbc76554fd900e09b40f18f7ea9f74ecca2a8d84a9f33ae470d54f78dd2197c371533da6721c3499e54f58cca4b027f5c2db1fd53fbe32586431fdd51e6a3c94609f6b3ecc4158fb4a9e7442ca0d4e6d9cda506aa0fcb5d283d51e63c785a70b524ecca3c54f19e663e42a2fc4af28bd53be2a292e4a9472ccca6654e1a9c22a3a654cca906e145568aa94a2a8e70b04a3954ed9c4a3e9aa75c3c707924a3ca6854e9935e04444d64d35935e26b469a9122a9cf0edca5c54e58c7e1b249d35417818a505aa71c29304c950d63ea94349bd337a43ff54e19eba29c2a6fc78f0e1a1e1283ed07d1e5141e66cc8d569e433c8483c54dd9f7a37fc39c524fa49e1ffa9ecc9810ffa283440087ff132e47349ec50b9a1723c22a6dc2991f0d536688b8beca8bf0ebc16e945ea0fb3a5c83e54bf82c200fc13994bf24e94b162e492c4a9af2cac4048b3f1ebe515aa6ac4731cb9534e8f98e13220e260289aca0d1002200c510914d226953464038ee31b89533e40380bd1b8953365a3944aa99726bc09089aca993201c9ab92ef0ffe0a3472554c7a9323adc5474d0788aa10fc10554799dea1e1aa62cb93172a0de41c08816a847203423d9422a66347cc709917513014a2e1458e4a9bf72aa47104e479002499c723942e99ef2fd49bf8bf69bf30e0c6fc52cd89320e749664ca9996e32a467b54c3947a506aa30c78311761dfaa5ed4bd084a200a67fd0c326fd4f3e8979424a09b203438a904ca7873964a4a547188d611a2682d22d255d52e61a994b8a78b021c1165439a15e50e2a4ace292596360aa25cb5b283d520e40687cd0bae3e2a905c03f24d137a614c8de8a97b52f4905880b29064bcc400880d0e3e512c9ed877f0cca199c74093fea897203438f880124d617942f192e50f0e1dfc2d4944b1b81482e40594bd100e203438f920b292a520c400880302c249d4145933510093bbe403880d0e3e3dbc90593db25de371269acd971aad399640687d91cfa3c02a4ad49510164bcc32f9476a89b201c405880d0e3e200413c92f326ae197c3ff92ef0efe482c9ed8e61100552566878807101652f4406871f1002520c13c92f3101200fca4a83af05ba02f424f839f241651349078fa723a64ce418d833306621e1c73293db1a6a3bbc72f87d9100a50a41418817071e19949e28cb71ca23414a385495a9062004403880b297a203438f92f310060584a4a86671a661dfaa4ac80d174a20247af8b2b153a2cfc405871f185a28348fc9045283a41244008c03266a49ac4028a711d6e47ac82791f31bb239b482a941b20b629a48f08aa91c4247d45a58b5f28324174a4a941f22aa4ccc55293c3279e3944332944b2325377e6ef90aea26b40ec75c52b583ce07a46c154bda97a202c979865f28ed517665a8cc324894d9e1dc838d0dc5521e374900ea97b202c40092f30e1a52f49ed9487100252f49ed9367101620243869483007e09e49798785267251747a7831d100610ac0d2885f02be058c7db8e2902624ad47128473275644d48db54bda6ce200440588090e1a520c01f94bd25e6200c215841b19fe19a418b82e10f0e4ce484a900b28ba3f347148e59034206740dc83a503d238cc40b946128e933fea41880b297a4d9c401842b10021c3413c92f319fe530c99c87870f0a19942d3917a99ff52f4a418803106e20047619170a90f19a43bf536790123d7c400880b0e1a520c01f8b2b167e52f413c8be7170628348fc9045283a41249798c031a1e4d9c9ed82570efe1e1454d86692672521ca268fd31e9e2e941d38cff063a12cc5b984b51bf610bc42f815f02c62f6c7db8e2922163b4409892b528364a2c223847f185e4cc440253679a1e200440588090e1a520c01f827925e6200c20d9367298a19a418f831706421e1c99c8ee9212a402c8548fcd1c5239640dc83a7074a205ca3c946f1a0e0deca4554c5a906343c40193672986) (q (ReplayFast.packedGroup 6 0x12bca56849b18062e9434b86930d0e1a5499e870d185e2e0c854877f1ede3b449a186691656296c59f91f514c620dc7af8b4b14f241645af9419290220040b0920b1e8e0c74199831b066251baa40cbdb29025334599948d26f22a3c9ec93df076e51b28cac8072a3a078c400826d1006453450694d31c2e530c4028a6f23f241145348a7d228e411c8288a9d1bf6414c5f3880b1eaa058451094fd25fa465481d8d1103422f6c75c936f1da24de434b86930d0e52346178b8325ea51d4386943b1806537c3c28b2b26722ccca5f900b23522d34a4290571c1e506494f8f61174a1b7ca30529f96a64a7c1838da2a6874b149729460aa3f2d7ca0c551d901a1a4c8ce548593021ff43ff8997290a4734a8ad3cb1eba45eaa90d3390e714676a1d919c9eab3d5440486e90cbe54841ff88032a2a1a54a8e5037a2f640dca8f551587fe10948ce4f55aa420ffc6018a9d100e2004401914d14de28348fc9045208e4dbc3438693170620346178a21095e534c5148ba5226a530c532937914d229fc7aa948d1c42414497a905317b62cfc2128f5f1696202c5f3905916be1c34768941922ae52045959514aa4350ec9b786970d262034a90936f0d2a1a444038693101a078c9a1869728ea200c400816129fa0a14688943b21964a4436f92cd072a0e2c79791b71f4d4a464018425174a4dbc3498687100620045ed8a9d229a28349488e172986201453791f9208a29a453e91471bf644d49bc948d25ea30bc5c1943b1806411c828905310162f9c7688f5f20b2462c5998b2b0cbe51da8c5d1a9169a50648c58f60aa43202432f90cb1e5d547e7ae93caaa3b1e3c3228f2f1f36546e6988ef4aa3306dc949512d900e02f489654bf900252fc4035291900e38249488293132d482e9058800a5a74b4c7cd523b900209e491d551785ca5102655ccab1fb1545659994ccaa2700fc0b49094a99b2cfc7af94ccaa2344bc98454a9966652a2711d08d1bb549b69368d9327bd3a6e2888e9a9d073a0c7114eb3810a3acaa71cd2d29c5543e7219232a3070e6c8c1544f8faa140ca27550d9a8e35a435a4f119732373aa71c0af29c53c4e7898f10a2ef02c48bb4eab900e05bc755550ba5ea2d2aa84c039201545d68ba93871b05541e44a8e9aaa0b42dc85a8d849ab74dcc20887410e72356c6b454538f8e514a8f6c16b23d9540e2bd87389b8f201c0b78dc7109653f270fcef10f8e40129b7d43b26dd49862a3854524a242dca80c63d244d439e40482e521cd4126977853f26921ffa790cf2109e9381e3e392329c33386470352919c264a448968980a3e74e1c8488ee0a48f1f1c923540b88f6502c7155287a50e52326abc9af1aae26b2a7fc8831f0951f616e91769e9b09e40fe8f4ca9c709cc0b094e2a653382481d54919696442e5af941ca947528c5bb51c3900e05848e152119c12384c7cbc9990a4a260a86ec9af21ba26b279ec2831e794dbe8ce842510054dc69b8936f0cb619348154e91a70e3afa986d0852619514e3879232a95b0ffca564e6580963ee2a40d44d2901531e52d8a631c36531a89ccb8d173945ee52d90312796504c8fb4e3983ea38e2777c6e9274e224c35953aba75608f48db4e39900a0a6471c53fd950a2a1c78a93fca95b46742128802a0bb2fd491c8bf69c1b1f6c8b95229990631fc914501983ee320c80c51c19a3634848e0530f8cb6348498752a39a36347c9515053a0a638326eccdd91c19415682990549c23376482a4e839d06384270cce831c315066a0c905ca89b50645be541da8322dea6decdbd28394116822941c9c432aac710541b947e506a939c48310161f8c24388049b6f36546db8d469ddb10347765337a66e201297dd2fb1019442688487fe9a7b14fc4035475a8ea203273cd2ef1cf14d6e9ad880aa7e31e6c9f852a19a364a82965cc8125954c0e981880ca0d71bf4835502b9a3640aa975c1d525d54b1638992c4a59b105c966507b815a41ea9c3c0ab270d52662ec87130b1a42fa6f8cdff1be15386a709498a6f34de4a4c4d339a6634f2a0bc16d282d3ede01c8107037601247dc5463a55a42145cc54fb9d7653ea8ffc7ff23fe518c40b523f8ffe041c91f529b83d201e4105501f80f2407a83cc9af135a41e4891545b83b626bc4d694cb21ba4d64a2d52c19bfe53228ced19d10164bcc32f9476a97b38d46ee519da33a1c34405541585ce5052725c80102be4252a44c0c300fe5222794c16302be360a8fbd1f71e5146768ce88031c96202ca5e853f0ffe15142988ec31012200401f92f3258219a494d933d1e8e0cc413c93491c4a42640988fb6a5831dfc9608dc0a33b1ff42988e4aa82b058ca0a4f579e3632d47d45433860a50caa4ecdff252552c6a588800a9c353849bc4fef9c7a42bc7f78d88a66737fc1055197a32e4cca725c80b297a2004403880302c2392ca4e82731eae0a2c8ce8807051609cc0b092ef1c91467640687d70e3e4674403935725de1ffc9398e609eaf2004a4e8e4b10164bcc4028f57289a52b4777544d9eae5274a268e4a9eaf202ca5e88050fc22004403949d04e6392c4018161220e1ffc28a8f57095e02f4a6792e727ae3d442c6917b0ffe202c3909178a9931e3c3228738a2f7197ca2a917a9eaf1ba432f900ea93b392c400880710060584a4e828b1eae5322a4ece4b297a) (ReplayFast.packedGroup 6 0x4f7482652cda7ba1a4c40652918f3215e438e8e709b470a644024f6182f212c4203529f838a361a77eccf51df938de14c8e36a353013419454bf809a0c9a96ccce525b13bb63c887150e71396e08a811b1b0d3dbe1f583e5102d3bf66748fc8a5bb20342e992dc9d0b070c0e08816a94f4ab4a538b98a4df2034345926ea26f1e8440c52c9a59220327c3d4f11f0d48a61618ff6a6ef361c712804d065d336e874839f07314e7e0be939e99a3334466d92209fcf3f9c40454499b523752a37c2470486361a9eec53f0ffe01549ee8647084251bc34b834d06a621fc1db94490cd20b7c17993771ef620247708d8f02ea48a43cc86e9226e1b8c7f48f9b09ce3a142a2938b216e0b0c9ba83251dfa0d247b754498a62512472d50f59dc2101a688c137045943260f390c8a8df14fc3ff805527ba191c210946f0942221424b8d110cd20b7c9bb88090f321ba47f490f50ffa0edc9c38f7b1b1e3cdc97794d51dda0c9416182c12716202a688c5312892396a9eccdc926f340b4a614eed8ffe01541a3834323fd4e46405847b2721512629f87fd249e20143ff83b700aa191c6f1903310160b0ca4c870d216b151c2a292511b5a4b947fb4e5b9cb6108429f87ff00aa0edc19182c110164d14927880510121e6432394991e6e4e2a927c7ff00aa0a649274dbf88e204e41f483e0a1bf18947c8546f8a7e1ffc323946f079e437c16f8f7b10121ba487a93870ff9437e29890df0a7e1ffca3787fd21224e1c77050dfa1be191ca3790cf0782202c40483cf19ca14fc3ff805527ba10849318dbf076e37a49a28805216a526492850df8a621ff2a37c53127ba3544323842128de19a416f937710121e6423d90df226e202c40294991e6d51be3fe853f0ffe4f746a88055084211ec2398479076e437c9c3880b100a5264a379091206633841b2835f1b0651240ba82891dda101a7fecff91ffa229c402546f88421e4432388091e6e4d149c5548183d240929aec07b1fb54e2e2a385452a09328e2be87670e7943d633482df21e9395e28a8e3d0c961f8435f4f399e723bd2678cce919e20ca298bc07b262d4d161618322a6db1bb47ec4e4388f2205aa2dc0d128b536fe40487991e6e15e4a4c8dbf1d0e201279bc80911661a546d68ec11e6d377e3b087631bbd4fae23c93eaa48b0234922537783ce07a47bd5137a26e20243748647200a3bc49d390bd1a8e54342be873726ee46248115343900a11f40a18f1aa3cb201423e91e4a50b298c942948c9edf484c6c3505988223cea6e4ce171b92506a9eed3dd0a7e416434983c11016514c40287ff0532015492750598a621ff29eec53f0ffe4f742d09058a97b1ffc66694bca7bb4bdc29887fca5ef12b405792f6a0b314c42a3854520b220249ee85db0ffa14fc3ff805505be1a4c3238421076e3dbc7998f910f8e514c84692ed1016408c91a904905824dfc19b832ea7bb1ff429f87ff00aa201414c924ea0b314fc82c93dd0a621ff43ff8421270e3dec6da869328a536d6405847b24514f7629f87ff00aa0edc9ee85310ffa14fc3ff83b720b2176c6da8f331f221ba42a2854725de4d0c02a86930c8e1084721832305864c3c928865f0f264db49a285b90ce54f766f1880a9b6b416429887fd0a8a151c97785db0a7e1ffc02a869308420edc9c092091c6a1f1ca29908d0f8249cc9c8520999d233c419750598a621ff429f87ff00aa201414c924e9d4f1ffc0828ea69edf1ffc02a86930842514c405847b1edd4d0e29f87ff088e14c43fe934320b24d0c2ed85310ffa4bbc22a843f08a614fc3ff80550d26108437492091e663e4497686191b6a4f743ff810519623dcc32f9366a7bb48ac9ee866908063dec9b38079204a3a149008e5701e6361c6518fdaa0b3202484890590bb63644670925127164d7282cc7ff270e48ac6c14db58a621ff422a843f088e114c29f87ff270e36d49158f7b27b936d6a2e807b020a021465e9006a7bb14c43fe853f0ffe4e1c1db920905323ccc9a18455087e015491593dd1bc6202a9eec5db0a8a151c2108e430fb20c8c67485310ffa151c97782c319c24c3c6c1925102fa16349a28e8f1ffe4f746da52098a621ff4977853f24113a166748cf10649491e2ed908d248d48263ff83b7270e48249158f7b076e01542108e84a68714c43fe853f0ffe01544028299249d3dbe40587ff27220edc1609449065e02147124e859d0a0c8a854d0911b05493e3ff83b7249d4cf678394ad809a343e19b9270a32b14c43fe539f82ea360a852c0532149475e1d78398a6db197c29f87ff25ee1e4c2d0871f24661e243e287c3248235d43d0867d10324db431291d6a5ef05e414992f69d0b33846c1817d1d093ece7c688c11f15537e6a691daa33b20343878f78a9a72a3c7104f559c3a384c89a4d2fa6721c343c3551d840e07ec72e54d588d65352a48d1f5292150eea1d936f25e6547434886951b821b74a304d3f9a7e34bc77a551d90061094a8e53bb8ffa260c9dd551daa3a202c7aa880729a620248ce84ad29bd4676a698809100e54740f1880104da202c7aa880302c253f40d0919d0d2e1a4c38694df07f60fc47c28fb31de21e3c322939ea9a72004401914d141a5474a698e172986201453791f9208a29a453e9147208e414454e8dfb20a62f9c4058f55100e05848ca8d0f095a))) (q (q (ReplayFast.packedGroup 6 0x22143498f0f0c8e33846718dd3055e1f1c808908b0d5a42ac403940f007e14c43fe540f8822201c29887fd04f2503c8248fc4a37314c497791b90ff93f168a28d86a117104440386ed0dde1ba484587fd060209e47e2807b1db2503ea07813107fa08441188ccf28a620127e2c7fd04f24804a5a8fc5194a4e5a808cf0f0c8e1a4c25688070f8e33846c88447110a404440185d30a8e49442a2908d0af61f0490c93a0a0231f1c6c89010a43336a43a69254a023201c38a873b0af649426e9cf0f19c6338432386931b22114c22384ad100e22144048dd30a7e49443ff901119e648643e68eef070648141db8805231a1ca491952199e1e114c6708dd3088e12b4403888508aa10fc671853f0a621ff43ff901104f232f46799205076e2014a29918c9bc709d4108518d9016463420e8de31b0e327c90c4dd3895a201c4048f0f19c6338429f87ff1ba61a4c2569371100d374e40583b7269a200a7b3c7ff100a023c14c8f671ba53c3e2298f0e9d2b3a543cb92a8aaaf550440150a9a70e42a2902c47f240955569798dd10646554e43c8324aaa320243228e9390121e3c7494e679cce375e45f87809d1f3a3c33a8dd69e1f0f34787554f82c2200a9dbd2e5276d3b2640382731d9155366c18e59259f47a496753d9a086200c5108a2927b1552e53191e114fe451a9facdaf27e953861d782c1196d3cb670990431452530c5328f2d29c23ae29adc80b057e0f0c9ad554988224dcc7388808aa8f2fec8d0cf252341551640686931f15484e3c88780a71707d480f4e9197ce1d3c5f44ca3900206ec01c94dca24f15ec89354658ffe0414a3251f794e247daa6dc7ff0112536a7dacfb510013f466c1908f1fa154fe192887d06554a7e86794c8a1831a54860515b946628d4401915b253d3d9e40281371ecd40be2ed8f92a8274f5c8e851978376013475e54c7893e12a440b51bf900e09bc0ea91bea81f04c4a078192a5531bac9544eb99c26410c51494c320763ae4a638a5b2062465ca09902e9ad74ecc9508d84a4474c0483c5291876e1ffa9eec47b0582539c7bd4e8fa23a19dc6eb527d90121e649695541aa460b7c40485472a8249f44058e8f2a4614c43fe853f0ffe0bcc9c38ee09d1f20343498e8eaa83550434993dd252149f6867952305be202437486690782203434987c70c8a1e6493e950ca7bb548c2a382df10124f747475291aa460bbcaa0869325060b7c334842110160ee429f87ff00aa151c2a288090dd24a443e386450f32423487c9251246a49f47f392231ad636241618d95064a457409c91991f855506406954127bb548c17793dd05e6151c29f87ff0a621ff4a9f928307720bb495a80550a8a0b7c40486e90cd2108485b86450f3243e46518fe71d22363c0ba925127164a8c1618d89064a3654909915caa83548c9ee82f30a7e1ffc29887fd2a822032aa1c1051c6a457415b8324aa8310846da8e90aa7f36b46c78e90aa7320343e39538aa7b265c81a533da1b233fc99e4f3f900a050c79f553ba7fa0cec64c5539a11a3e2a8aec34922b954de3748ec1201d53ee71694faaa6b535c8414f87a23e3e1aa78c7ff00aa4aaca788ddcaa670c9c6758322aa630adc1f054499e665122a97ccb52315548e2989522aa5b1c3c40553c98c864f22a95c0531b05548ea91853f0ffa493c402880d0d264132a94ce811f153afe046934299ff0cc467f52d98f221c3496c5523aa4614c43fe54538d26514a8f9cea320bd548e29f842127ba548c3ff91f3270e424475f8db51b1e151c2a29251216e18f481982c3216934467698d1099b70ebc1a68cdaaa4f15e43898738aa4b0e7c71f9176a8df0cc419b946e9e6f38bc6c452bb856e0cc419755239012548c3fe865f25754d1609b8d86aa47548c402853f249d548e40487990c8a108429f87ff00aa0edca9193450582202ca4c8f372715548e02a83b70645462e0b290fda13206d2a83d3231b0532665428a871e2a4f7c12083411931357e6af950721f9467602a83229d1f20343228f0d24d648f4387874b261e3a026c5c6190b023e8296cc57d0ece3c22853c29b27d54eae28185eca2070a14881546fa8de4eaa67fc2b506593e2679b950caa031c44a8052838cd20b7c94186e2a14b202432287c725a635a4273908d24f943e687c8808a577202437a92bb1011388e161931ca65f1f5499752cd856e361a745d0af0e7e4f347454d5d9aba1cfa9eed3dd101a4b3433482ef05be202434986e90a62403c3fe85470a8a493c7118804a59b4f7421092cd219e42943ff83b700aa0c8c160880b1ef220147618de8a65f1e6499750a5a14a10849ee92cd219e3e2440686930c8e1f1c91a8f8b1f1e4f5c2f185e524e652b467f8745214d33fe402880b0582050c67f8fc8a14b4f7440690a50d264d5c40450a5a14a4b34867864727ba20343e392351f124b643498f0d1f661d142f185e5214d429629187fca14f4b9485352d999ca2014863939f219e191c40687c7246a1084405848105820f140a192d9214a43a47e48efd1b163a3c40491991b0e4a4486191db27ae3e2a7c4d2cd219e4f7498152cda7ba203421092cd1eee1a4c29f87ff00aa0edc047829924123e249208ca71da64674935942927ae439298bced3262e361a657c481058232ba852d0c7214a360a711c80d0f8e388a966c805259a) (ReplayFast.packedGroup 6 0x466e0f1919a9fbf1a8c3528e691e6a4be2728c6650cce39429dfcdaf0b42200c9df8e5e9f2b1c547ca4d5f900205849054fd1a73204e46c34e798d0e53da8c8c411232149e693c9226a3230b7c8c84f958f923e526d3c0491b4d409e8138e79100a3f448264f2d85ee4a927e8c53f0a621ffc97b87fca04f409c29f87fea04f14c43fe92f70d26203273cc1d50a8e151473c860f2a7139e6761816f095a425c73c87fcaa7320343499538a1d32024208803f1eb13d9e1db82c12699555e5f3874917d14b4e40486e925a5359e2c087911acd45a6357916921563f628dad1b51b0d3aa640391e91d5145c6aa090591001435e65990e4a5c71f5c97188a51f254df66d49256a263201c898937ca6e34bbc3078e5eaa47201c8df886323d5523e3ed948ea9ff2034a7f8efaa91f1a2c38a948ea467260c06f8980a1a320048688f9c9c0b09b47025423901a0f042559422a75b0ebc7824e4388e6390a7fcc47f1e093cae40582c11e55350e6a48d431ff1450e75b91431009421e86783c108b2110440587c70c8a1a4c84383cf08b20f3491593ad25de433c3e383c110161a4c919880508b2115ca9193712035548ea9183cf079a360c86b917100a6200a9d6d3ad100d421e400932f0f321ce48438dff041609bcaab8806a6e342ac85e5523aa461ba486787c70782202c349923326e2116422484570cd2403c37192ef07723d9c401552385de1a4c32287c70782202c2208459219e548c34983cf079a43a43e383c11016116422b90cf2456409c919880523ae3d94855901b1b06428c401552390024cbc3cc8739210e37fc105826f100e548c4014dbd9b7a28cc82291f9141a282c4328a349bd71ff47b58dea9bdb1ff47b58decaa4b0b74a924cdb85ba336a9b8c69326e149863439260a59f3204967539fa73e3f42701ce031e5947c68f888069e7322ec79c4f4d9e9a1ff2703c6931c0d502ea05880c9c1b1a7c7065197a32e200a753cea70ffd489e38892269ab335646af4caf884a32ba941c2ef25055356a6a880ca04b14c4403505985be4162697c4111a5d41262989048a8ab1a24a2a4e75a5e61e927cac80d1f2a22dc7c551058f7e20326e6c35303f202d488c50a385e2428a80fc1d9203d4c8e1799322a03331fc80c530f9a364c3a971d2e31019477e6468c8922b553966498c8f22b544ae94f8f48999300fc84a4c97900605848d64cfb90160ae47e48cfb06e5339e6738c97199154be1968c9f0645426e84d8800aa5b49cc23e952d0f8140be817880ca6174c2c6e75277a8e60b0419652b9a5e61e12a94d52910194e667a18c9d2731374e19588370659338e3c88e8a9f673ecc406525b8cd2416495b5393855e4e4aa18cbf9185a50c2948c80b1f8e21747e14eab900e12c47554fc1846206dc7e0527f82ca20029c5c2ef27153c5e40182931e2d48de3239234a717108498e53458ffe0ecc02a8cec9d7b0a2c75e4d7b9af6202a75ecebd1e8601349a24c9d9e8632746ea4dd79bae1e0a8f7c85f1f7d330e3c8878f1002491e01f8808aaa7109402a9553269937de38a9404aa8b1f1caa25367901642746bdc2b71ca944f62d0913c9df31ffc0478ef8a6bf4d7c80052278c76489a789d0371e264f2a915d22b100212b4403954110053c3e3778d6ea64b0abc9924d6f8ffa00ec0838fd69e5b3cb4a4650a590121ba43e3879927ca51ac85252ad97364ab2912c5d324493a9e14c8ea6a45712b4403853124561ff46b78f0f1af64d9c40487fd1ade42444014d7ba70e360a6b7c7ff095a14fc40353d3901210446448c8b27a54d9e32f93671e1e114c21f8455095a201c25586930a621ff413c8d090f8e1ba432290ab274e403c3718d470a8e1514a5a921f1a0e35bc3ff908d1bde37fc39d850b1ada35ec6fb92470d9a330c1be91eea48f491c402938b2a0d5426a848d86a443200c84c8d87027248829b3c8030d264d9c25688070ba61f3491b5367a6ce12b440387b124fe0b7c404853f2522496a93fc7af0f621ecc9b3927f1e1e114c22384ad100e338c3ff924f26460edc4028dd324664ae2671c53f100d4d9e2109367095a201c2e9844708aa221434f8ce310161f3491b87db202e2014674814324ee1f6c402842100aa0a6478d952f225549de29f87fea46f1f04395872d24a1338e40385d319c5541e7bd9506a31704dc8c552b9a5720d9a92dc42124fe3c3c2298447095a201c24b84a1110a1ffc927880524b649fc9278805084212b4403888527221f6491b525b8d261f34919880b1bfa36d481182c124b636a4931927706ce47f4a7291df1b9a364c8828f331ce94da69b98ca2a4ff4d9c3fe86470d2649fa9b3c4ab26ce1bb43fe869326d21b4494153678d2612b440385310ffa14fc3ff936726463c3c812922b1b05409625688070a7e1ffc29887fd25de114c22a808b20494d9e256880709564bbc22984550cd20b7c371880926ce3f7c256880705e614fc3ff8f0f1ba53f7e7ef85450a8e174c6c7925120561af4a874fdf9ef63f7c85587cd2179543e3e4908d0f814d9e17984ad100e14fc3ff8f0f1ba612b4403866926ce14fc3ff85310ffa15142a38453088e0d9c160880b0f9a543c915880527163dea6e9c08b1ba53ace3ff81051d65374e9158d8299c71f2490ac69f242947be29892ef0ffa09e490091ef1b0d3c3e21f8455095a)) (q (ReplayFast.packedGroup 6 0x3f9277bcef71015563e3499180a60b4c14403517785ba45daad8c16b2b615686ad08806a387470c40350a78856429aaa2d54510193a3638a8e8c9fc71f447f15371a7ae4dc2967c2e1259d49ae935880ca72b4e5440650c583ae4312a2ac65d28a935666ac8804aa031a24a8053d98b0240e2913c65b0d3a489aa8bc4ab2a2d566682895989bb337ec6ec5599ab323762983c7930cbe1e02a8ace0920853efe7df8a9b1c2254549838d3d133238249ec5515944236f2abfc80514e23adcabf4fbf9f7e47e482295152b1e14fcac78ec31f7e47e482289991c1237249839055228e29bc6f48802aa2b201453895151d6e41545498a7d14d248446e455bd900a29bc7ae957eab1f3efc8fc9045153a3844983958f1b913efe7df8802aa2b29c440290471d6e413a983d04714d241427dfcfbf20864114983880514de545482a93d9228f29a453e9146a60f4c1c29f924ea60f3efc8219045208e2a74708905127b229a27dfcfbf1c12265c7098983133228846de8523153a38440579515051a40527dfca0b02c2200a7f6cdbd14b6411c5339050aa2b29bc4029047209e41447ae8a5b14cd3f369728788a4ff550493f5267a4ce07340e794c4993f327c6c352e9a5d23bf47e64cc5a13a3312739c80704da39caa38c47328e140c68189514a7ab3d049ea8feca9b71ffc1d994da9ba3374497988031f7e217c983516186a24582addc1e7243d4ece9d9913cab7319a472c91f7a27a2022a8ad51523ed536e3ff805529b53a3e3d08e8e9ed31e2c7b44e078e3e381cadc4cdd99ba3b32adcc53f1d8620144018de98ffe01546f451ef900610940a1921b053201548f7543d8faa50f2873c6470c8a439a7f2c12b026a0f3c7f24ef788f63bdaadbc8050b8e189c85955b5a29a200aac1d0ff2a194d6e405935b2b053a9619e832c993f327c6538ea4a0ff4bbc2988e6a9c63321c63f8c83101a3b847184e5d9cba48ac1e08468a83f507c59f907ea2ef0e7c8bb4e6d9cda076c4024f818776108c7c04e6d9006078c4038d3d0ffe39b43348f669cdb514c405521b90060154212921a9cab202c15e8e54aa9b360c01b954ca66320049988e6cab670b942558406a4cb32146419264ab630f3ca1250d18a62201a773c2791dcd4c1625893049a2f200468d8d170f32139c86855af8e5a1cac92855ad811a07fc11655ab8c0a08dc40252579006015492b55a9a5e6107ca3052dd901a1a2c96e4dd5a3de3752ad3cb3f20ae416ca2c91f4aa8f4974aa355a58262422aad1c1070096040a6f0c3af1bc14b869708808a337466c40355a182c239829a6c3b32699567e38f94429d3316dc2d7878099d74e2c17783b300aa33ac74c559d901200fc208839f05ca3d62acdc2bb05da0c8aaccd54b1bf552ce1d7933c9cbb3bec4428e5c99a720046699518a4632e4c5ca914b285e48c46c994b299ab3354402549788564faa65accb5100544d66438c81101a0f1c71551fda3fa3f1a7eac3b91c2a4a047ea50c98792432282bd057167e2d2a679ccf3133238247369135292d565e02a8421064533ce67989831c2639b489a949699e7148c679503b9c2640eaacaccf92131564e08280850205486e4018143243533ce0f1880699d333a46798370ab2328a4a61531fa63e1ffaa4bc1e303b62a6ca4b558f9c12384c4cc8525130545a635a86ef22d156363c08dd72199562e34b834d201d470e0f791c2ab13439440150a78946429a731c8171cc61da47b7880aab0f42ac684558585060a3c40b5583a3da360a718c80d0956428471855818d0e1ad27fac80b1fe222fc7fa4db5901610946da557f94fa2a4aabed52f23f955ee3b5876d1031526ea74949aaaf33bd49095221828629ba89dc7c722753c5e78b9220a8434deca1054b39002452ca168f6d213200f49498fbb1bfe52caabbc6691ecd55d61db9554aae75014a4c92e4aae3197ca3b4e7b8f2239ea746c7911d1955be3e393b09fa30ed440b54478f1e511a74ece9d101932d609b81b71ced4d0e4028143193a47949a18cb51fa14b8e971880caadb492c91a87412672426a9bed33908221e129a6c2bd269955a6ab48802a5334a649be556b90060154401813f2ad310946ea50c5827a4312ab3c1bf0b7e200293ccd851d8249e2ab2ca0b030a28329fcd0cf07e64fe2a5fce25084a52fc8da55639c4a0adc194549f9926323c40081312132527a960c20f04263bc49605561a5e63272a76c809026253b2aafc741113a1cf2aaec65f0f1e375a665c5a725893e567ca880ca60f4bcc9834ed98f263b6266ac13719a9334e6698ccb1ced4386402860521c1556e979933caab3479c99e518d85160a6480e87fea3230f048c85125a5e649c2934cd87213200e49344ee9900209e4774912524d13afe75f8804a40b197c9f94eef8cd23d9a9d0c3890dde403a90cc801082206dc805554797da41bcaa353978e2a076c9eb86930f8e3e2a935c69324d53d464058d8705723f1c3e3871526fe4ec26a0c80b083a0f048114cc9999220026e3c807095a371a74ec47b1d393ffe7ff8d411ea149f6273927c999f1c3494654558e42515276cc65f20213f1628986c50d7d4b3e05c8035259d39de4018f43106e39daa07c53f100d422e0ed8ecca02316846eb550fa0563cd475d86671bad40ae39086650f0d3aee79a8ebb0f0950868a8942122b5) (ReplayFast.packedGroup 6 0x2e0c81b8b3523462d1ca268b8b20c64224834906d23422fec5f6925d1b9e519ca6b878f2aba16a46d69374a5531c343ea8809276219143c788051996171c954865f0dd25574ab891571d1e43ec2d481670e8e1d148768dad2a0a143c7fd4fb7866e3eda899cb3f141a47e44cc8e091c3656f454d8dfb100245349dd94af250e542c3ff87fd22fa260c82895a7076e01544028a6f2c4230bc4068c031706202c5f491332c2a10941608f67174a202419286690dd22f6c3c790fb2b820d24a349065144240da734c78f2b8151ce9c89376ac2b202ca73847b058210946da83b700aa3964b0a832f213a38a49c89472a44b09cc91754e9935e26b4a7485651ed937e65c98b952c3a348c6fc4eef8092352a7dcce251f72361ab10d6210a7e493c29887fcac332004b0c900aa93b200491c9099293a1cfab10c8052c423bbc38f87d91a321e447ef92249ddf5884405853f0ffe3bbc6fb56218a6258848c08804ac435884734853f101620043ff805505264422734cd3d2c4220143ff913326695886b10853f0ffd5886b10880b275655dc404861127e55886b10880b058210943fe880100aa3d9c9d583b72aee202419293f30b4e16a40b38e69222220243c792ef26ae3accae056219a7a1ffaa01d40329b9533659a94cca1bf185486f4ff99ff24754ae2561fac3a51a2ad5ca872b562a129a7cc93192236aa691cd231a4a4d3a694cd291a564d3ab0ecc89191636aa8eec7991ce138f671e91dc9f2b20342e98f94a6f34de470955c1ab8220229b2d36522b5586e3788fe2ac333d6484c51339016539c8994e9b8bfe3a6a886d2d1185e4432ae3c80b29ce36d4ae35617a64a361ab0ac16320f54aa630d878d255153feaeb8e3f29fd584ea729078a12f3b0c84b55b3883e0f04ad956118dd25602b07d541100245c492d878f25a55666acc8e96ac1b20142e385130bfe3fea6aec3b7242d42ee8c490baa5671c5495951dd8a021a348ee55b382ca56ca87ecf5721f9359e40085a10f2216046b38d5cabd3200450591512bd1331e66390189d1f1e1c7478fe89a8b3514857560b8472366aa0fd41f16ed572e51495caabfb29c4afe8804ac13385c81694ae99c71c346715147a28e3d74a695607a316361a8a3d4af228d581653c95faa9b71ffc7ba94db1b053cee1778f3aac07512ca2655698f1e3bd43c04fab8ffe4bcc6e89533064e04dc64f4e0d8f9238326bbcd771ce9551ea8591a6abcb2cccaf255fda95e57f29c2d4af29f153ee29b94faa0cb2cfc59a91a32bda2d1ca268b8b20ca4e14aa34dd5828610946ea4de185de47da884c7ff076244246f08fab1e5144ce899880aa3031a4c8c051339ece36d489955e5a0aa5792a48cf5f292137866f09568aa071f5434a8dad1dea540ab00c2c320654eae16083b72aa545068a093aa9e0f202c23d909d1f8d3b5e9398ed71e0d57fe34987c0993f33b464f541d900a29c475b907ca34f442c8d3941cabfb29e4afdceb72735551e83392d12a8d57e652d95d2a6bb1ff4082935ca1af3d6c5c18b869c6f38dc4024cbf997e435a779c41d1de557de2d387809f7306ec0268fb8abeb3ca440155f3ab7a296caa54dc996663722af8c36910fe0dba9c0c7ff05264e027d6c8051c4a3eb48db4e6b900e12bc73550a198fe42848144e0f966a383a7e1c80b1f92220c7e14e5d88e211ac72e55efaa82428c4004da58f423692856d0ad10193e0e4038e5f10c63e0a95dc42500aa0ecc95d55b3882256ca759c3191d6645729a7d34f1ebe2022af6d5e3283157ae4018ec30bb6201429f8de8abd34ca474b55e7a8423a5aaf2d41d2bc72cfc5a355e18ffe0ecc91f55df84f209bc400913d100d57769678d82abb720248db8f4e9f5b021c23b823b1f5954fe15a953e9ec30bbc2108f60abb30ee41d786e2a8370ccc1d5832ca3e318f48bc54498dde0e7c8074ffb9ff651247fe4d1d9a3a347c8f84fab990e3214899934c9b4f1ffc0838da6a8031d3ca004edb9b5a3b6a877c805011e43bc4338faa999b4bcc6668f70a3ef19a416e91f69c27384ca0d8a21207539ae40380c9052639aaaebc20304123f626eacdd5100557569e5915b1d2d574ea7c939b291a574675b95beab9f200c02a8293199957368fc95152086282c4cb898104f256828e6c7ff132e473481a55cba98640b47044e1d9d2e40b470e4ea5856a3a92ae4d2f308421e12948c80b083a4a42ae3cf7b1ecd571684c837506f64c6a93ed27d1011495e401829324ad539e23d82c129cd3bce16083b71de5362e6c58800ab8737ecad351e19c364782779cf7b1de6360a9d4c2870472020c7d64d49a0763a5aa5cc13f07a652e46c14d459a8a35249d44de780aa379aae0c6450dd23fa2adfca6f1d2d484629f8806a28f20145388eb714f2534a6ecc69329ed3826704941b14424ca2accca0d265156d670b94af2b6a282a825d04b2b3141468238e1b20a256f46ec4db3aa2a36caa0ecb61283951365b0944ca8332d84a0c505796be513297ad2f520ad415697a8b4ca3eb47d482b4dc9a3ea2d32710ca911c415236548948c9b7b36f45335045a08a299a70dd04514d1411e8229046a37b46f470d4e1da37a387270bd1bd14c9384e7098e16a087384c8214e099c12385a9a1d343100549a60b092689bc3216c6f0813f226533166428cc499a7334c4014fe582ea))))) (q (q (q (ReplayFast.packedGroup 6 0x407434387d5100216843c886190b024d0497c92130daa19949d791411acd47de40584252a2e20042d085810c3240747ca9341100a171c761853f0a8a1ffc8fb83b300aa53c47c380f31a2e20248bb92bb06ae0d54a5e91e921a2362a68bc8010b42345cab4c65f2ad14936257924d0dc2151477a9404a3ef200416e91f71012345c77a5517a682545c80e84ab1f29545ea8b853f0ffd545e9a0951725ba0a64058912b19d60ecc02a92410a7e108464f9345231544ae1779340aa2f545c7ca901caa2f2004a8b87990c8a16043ea912b219e1ce2895d51722564cbc400512b9002160430c95170f3219143ea92dd26824074405841f2256168469b8f9d1ed63904347835706aa513c9cf918924964282720c8010f3218642c08d371a2e40740ed85810faa202c20f912b0f32191472091dd211a438c71e5517aa2e4074406868b0ba6424aa8bc8092a2e4d0296ed341203a4b742558f94a5bb4b7429f87fea5bb4d04aa0880121ce49fc21082ef203a201496e87d507660154b06901d268220141d995411002439caf7927f05de4b743ea83c122ce46449b988090dd23f8c9a6924129c6197c7f48edd0d8a584276ec8050b8e3b7433e857f21fe1cdc3be90df1ab1583640587e11c465834abd88090dd249043c7932d225215ec76e8fef1f3e139471690f70a0235aaabdd5ef22e20f3ca9252dd901a1f6c96e4d59900a3564314957aa6834d0429f924ea6834d0471c9297203a015485e865f244e202c21290c12c364f6c2a39568a68314fc3ff5227aaba489c9a050bd9c7210840b28055252e586e32f878f100a171cb0d901d21821f5432286871cf242f49d386f90df61adc35c86bb0a8e4a847fd8ef51b82449c88e87891ae61d0a71cc8010c32160494b8d171c7255044004e398b42197c8609568a6cf0154402829910164d9c40281431c714d9e9b38805101655cc0a1847d084a057c0f990fcaae7202c84e8e551b054a5e94b853f249e201294bd2972ae64eac40455738a7e1ffa94bc80b203a332c9304d8b9002362c2a292972ae5362e40086190f2216042d08d371b1647ec2e3924d1f2237ac2a2862909ea3bd483a8d770f094986a779260a23f3634aee54db85d60bc4a6d4dd580a637528f7c80b23de1ffa80ed01d2a82447a80ed11f203a409c4005593876e0154ac951819e16044c82e5025900206e413b94dca03b14fc80e924f20494f8e939847b27c5407680e87ff2302447c85a85d30a8a151cae39538a3fb361c15c91fca30342d48c08804a16b42d4aa0911eabcf579c9e550b58a7e203488f880102ca42d4aca9025078211ec3ff909110021044406923b199238a4a8e55958a7e40949278805223e42d4aca93dd0ffe189c406880910021e3c1e0925b0b8e11ec374960f0faa191487c85392b6e463c6a08da921c63a6ca8691891ad242ec39b943d1ac617a46988f90ab6f56dc38693cca7bb2034404878f076e01541608809078211ec20f864506464f7409f8db507c21c343b4955eab2b203485a8d3d0582202488f83c108f6107c40090250ffe015499183b729ce1f543228ec328ca0c8c9ee813f07c20c94aca83c108f6107c40081651ece571cacd8ef307ea1c34a5c8fb507c21da492150b58a7e42d2a1ad435101142d681290b5249e201285ac7ff101642d42a28547216e447c665925125ca36b431e96011fed42d640486450a8a202c2a390b70faa1ba481285c7249e197c66590fb276242d487687470ea21d2c7ff9446a0fb29bc83e4fff8c123ffa6d1cda321dd4de68218a2926f240d4b049604a79b1f549e690af2171379e6f387fea04b40943fe511fa23e588440695e3232a202c16084251d8644cc2d0853f0ffe4e0402a83b70526564cabb81070f22484cac690cf0272408c6c38cf90649447e29887fc999b36d440588051eee0a2c0f783c722c63afc6c15195a32a578c8998ccd100a14fc9274ccd8f224044334870d1cf63b644048ec30a7e55cc3ff93811b1a01541db82932b263334aba53559b1a38cc9aa92e4999b333415d91e8abc7578c899880b0b4234f492687ff0a8a55dcabc55e3abc6447ca07924ea2a345449bd9364a23f40943fe55e3a266201494b85452ae542265c190889e0b06ec78251338a7e44ca782d5c51e0944ce8998ec31bd144ce29f9132a7cf202c09c93e71f8532ae72c82fb1955422684495e3171551365c1906317162dccaf255e3abc65132899c8010ffe01541db91331d860a4c88f8ced01163814b10880d101611ec16084251b6a05841db8f07101655dcb10880d058210946da8161076e015478b82c1076e505c9e18e5906060cba78bc6e90c8a1e3c4058fe9064a0cfc78b4f079012505c9e18e591e0e38a46748cd126ed38163ff91331d860a4c40081612c4220347028a0d23f226647048e1b2b7a411c4028f5d14de413c400914d0e1a1ffc02a913314424ca4a578a79228e414c9548f5f1da22f6c14981612c4230bc4068c03170612bc1298ba519a62cfcad393ab24622f9c9dd8b2b276a547c82f906720da46845fd8bed24ba4b445ce8b8b16e6442a9ddc6112ab944ce81287ff00aa200489992a922662a6c3ff8801229a2834b108c2f1ebe4eac5f38a21167e47e44cc8e091c3656f46fd93bb295e4a1ca8590512b4e547c4028ccb1da21c345ed87ff0ffa45f44c18a6f1806) (q (ReplayFast.packedGroup 6 0x333c323870d2682201c7fb928d259e199c332901b03de0a2c7148e33089e4d447f593551b0538ce9a08807251a07bc80d847f051638cc6448c91288938ce9a0880723e24a340f7847f271a406c7fb86691b4e129424d94730e1a1e442c08f090ed21f5466786471c663c6c09b870d0516093c9fa81a3032a44947128fad197e582a78dc14317ce04dc78d8ff726824a3471291f125b21f5466786470f221c342c08f090ed251cc9e48d57100e07bc9c68a211da22f6ca2f8ba51ebe2cfc32f8b2b1f7e416c334901b14e2300c7ca8a9d25e64494a5680551b0e265c15a8cff1f96572c5b9835d23c23a8c5c18dfb1a5e56b49bc8983246603747d24f1b8a72543a77fc65f101138ce40381ef271a11fc1458e331eae3bfc78d95dd0576337c403828b02f65724a5690d91c4a3beca454cdf9cee337c66c8fad1ba6473ca4595610a72543a77dc35b1ba5369e8f887910e1a16047849341100e4a340f7938d0faa3fdc96786670cca406c23f828b24ea369c9fa8e290e8a3bec8f89341251a201c0f7938d0e1a0a2c93a93f50f423fdc9678da71c5205840bd87910b023c243b18f990faa19a480d847f28e604dc0d19125067238946ca8dcd010e338c6ef95dd21ca3da48358d9d28b93bee77d8693226d3bee77d82011dfd44de9a891729fef4d04403928d03de4e348f894730a723fda754cea90b3a44da80dd1f11a324d04403928d03de4e34a39853925ca3fda946d1f1100a3464a3985810faa1e4478f91789d5344dc2d293b89fef1c342c087d50f22444c31e8743262a1a443a38ff69caf1bf43438e56ab5b201c1459014a5670a4cac9502186c62e0aad1c3b7011e568a6d2c62d0dfe36928f8d1f11b6a4084959880b2682201c1458f771caa113c77195ad1d5147c66da90212566202c9a0880723e20f1c2278ee323a147c68108715100a202c23d8dfd1b5251cc81085cd0f9a39348f8928cab5b050c23d83532b5a406a8d8d1b125624872810d2b310164d0440390210516050c7bb8db51caa43349ec8809259e577471491351d7d4086a399341100e40841a983511b6a5774404865f0dd2562a810d47320421c6438b9178a043201489ad4730a724acc405847b2682201c2c087d50f2244d425682c120723c7c784928d10123cd488996190c8e40843348d8f0b9252b47d892cb1b524aecaee5135a682201c89a8cc71dc6474295dcfc31b9a4dfa7a6c0af1cc14ace9a081e3100d48a634892289f2b47e4a8a8a0b263b441c4cb5081a102384a8f7cc031e494f6686793d89b3b1b946ce4df397f637ca8cfc80525de45e4973858d233d533e40384af299d34be59595e51a5d49860bc817b1bad379e29c8de6a9b750347e14dd1a03255ca78fc7171e3d443e67b811b1e15379e79a9578a8e74d0440387ff015e0a4c883880128e6379c40487930cbe443c2568dd71b5e09bc724510fa6821ffc40380af0526393a94fd42f2925379e3ff9341100e02bc1498de7011651cc8838801253e12b4887826f1c91443e8f482bb2aea1c349fa529fa682201c3ff80af0526393a6d3c80702e607dc93a4f998dd618847cc51378f26197c7334f69900216043868d370f0a3da430f8621226d51cea398809101610949a087ff220e20044038293015e1e4c6d395930b021f54322929f0e6e4dfc8115473a682201c967880b084a1ffc14980af076e564c6f382c11b6a022c71495dd213a39649c99472a7db202c0a1847d1e9233bc9f6544baa162ccca268b4720ce512c8369089221d586697291129a5f4b1c69755e18ffe02c4af05081a05a564294ad4c31d0534be5bb947fa0c62e1c833924d28fd348e5c38d23294936ce704902d1b6551fe83692d128fd443682f911b20ce4432887cfb725a2443c70c4fab97f63a0c79294c2a21f443ca61506f97ba53ea750cb991d41445e88b8beea4bb497483754fba4ba2fba926cb8d173d418e5c5906299972e2c5cf5073985a41ca81fcc2d207d3ede61790729d5b30bc75654c3985e40fa8fed1fd101550069399400a79f31fc9e74cc7998e2032adccf7b2b7149a69348800999b33344014e0d8b9a383274dce9b100933161a88cc4a7534ea44024fe583ce3f928dece17237956c60f395b0a59f31f49674e179c26385aa8bd1191b054d069a086e12a2d36ce6d994c2aa2f3b0ca8b8fb70e1a501480e9501199649349a094fb10120e7c01f82dd1f5634bc94a946102ce16a48408ea72c313eae9a09517249a3edca7d880905ba14fc3ff8299076601547d554fb8e1a40743c794772bee1e042d494fb0ffe0a641d980551ba23eac09e94da99973edc4028ccb24c240727dbc531249a3edc29f91eea2df43fc8b74fb78a7e4d043ff8fb710161094160931c9f6f14fc9a083931f6e49349a0866910121e3c7ca88090c8a1ba4a604f95870e4074402924d0ffe4d048518f9501624acc7a6880a9f6f49347db853f23dd3ede29f901d100a171c9a082dd101649347ca87ff01620ecc7db92bb2a4a126425187ff00aa202c21282c127c651941978d8706660cd409c91ff07d23f22a92d01d1f2a1514343934105ba202c212924d214654946c792e5263a0b0c95092509e9b43247a694fea3ef3a8c8304e5590160f1c72a524daa2e4d044008791249a1b84808524daa2e200480e8f9526824934405901d1f2a47dc0a190cd2a2e) (ReplayFast.packedGroup 6 0x6840cc93d72166202c15c8fc2a0a34d044038ff7100209cc0b0905105164bbc7245051a6822a747ca8ff7141a200488389971c12414470d95bd1bf6201ca39914d02c240244028a6f2b1639cc256844f2bda09cca8090cf094a126c5c18fbb037e499c0db8fe120f2569c59f8ed118063d7c5d28bdb14424ca4a5792872a16547c82f9067113214f42928e7f13062cac963903716664224a6b91169f7720146d28ba50faa2f6c400803f141a3eec7de9403083237fc32287870e7e569c3a48e0d0dda1bac4c190dcabdb4024739844b088a4d04403849b094a4b3c3ea8ff71002058401f90cf04e651cc4058db5078e1094160909d1dc637348798ec92bda06f40dd90992b8a066477e94bb26fe0f9c79893b12bb64d1c1d5852525d232ac67d55ed9fee200401f880b2682201c1398161259e402484e94731b6a0f1c77190f317d239cc2568c03089e126c2528f5f2b161f545ed8a9d1f2a283488389971c12386cade8dfb20a2433c8a694030c8a2cac51091f5265252bc9438b3320aa57b496390571e16149484f4e73a5de4d047fb8801100e05847394eff879a0f3c6d34dc59da22f6c4028807100209cc6e28cf31dfe512aa3fc80702c2202c6da83c71b4d3c2e5d286ef074a403c5b98f0b0d0e2ddc5c1947eab174d048cd5009a682201c7fb880102c209cc804828b25de39227fcc1bb036e06f40dc8ff8a0134d044038ff7201219a4ac5865f20461c343ea8809259e126c252886f10020584a3988050a72563c9728d8f0af64b1471487770e72191c7f58ee321e65354aedc809007e46dcaed8fa7082a4d1a811d341100e4024334865f0faa202496786670cca51cc4058f771b6a11ec21288051bfa52b4811853928a236a49728ef50af64e243bb87390e7e191c9bf8dcd278540269a088072b1612bc2569473201251349a088071fee2004139816127420a2c9778e48a89b2024374878f0c8a557480792e12a0734c4a8153a1ab1640249d08b2b1f7e3fdc4008ed117b64d0440384af174a12b4601849b094a3e545069107132e382470d827302c24534a398a9d100a56f4ac78da51bf647d4a2686ed0dd6260ca808b83167e3d7c9da951f21ba06dc0df92671fc2417c83c90671c2e4a1c59992c721124b4492e8fb71d06530c7928bfb29f62f749578b8716e62ddaa26d3a116563efc9a08a9d1f2a3fdc5068801220e265c7048e1b2b7a37ec8fa88072b1612bc2569009100a563ca39803f1da21c345ed8ba51806126c252827302c2453480786871706288499494af250e2ccc82a95ed289a419c963908925a249747db8e8329863c945fd93d129f62f748cf9267255e2e1c5b98b76a1bb3d7c5958fbf23ea2cfc9da951f100200fc768870d17b6300c5068fbb1f7a467c20c8dff21ba3c245b98da10ec2288469793bd1c05540640287e12a01467e4008fbb1f7a10646ff8f092aae1e1a88bcb7925a22e1c88b50dd9ebe2cac7df91f5167e4ed4a8f8801007e300c5068fbb082a43745b98a211c0634baa80c8050a2a54048cf4e0d97ce2cac7688ba518063824807868714424ca4a57928716664154af6944d20ce41b47db8e8329863c945fd93d125a24b1c84453a1a0124d04403958b0e1a1f5425794730dd25324807857b0d2245e2804d2ef20124d044038ff72b1612bc349947327424d5c404900f0dda3ddc4028e0d0b9a202c2128ef71b520b048118715100200fc3e6845308f609cc0b08ec9240e4b9c7eb920b1d360f9c20c949ca013202c23d9341100e562c7fb94731b6a109477b902320124d04403958b095e51cc37486450f1e403c29e9502a01320249678e292012340c67e86ef0dda4bbc7fb8801007e575a67ec807259e38a4160847b095e403c34392ef1faf200401f880709361294139816121e63b240cc8fbb082a440c9a3852507563f5c67e8370a417200401f827302c2482c9019269034206646774e7fa9ee19143c795029c5736d4715558ba6823fdc400880704e6470c402816128e6562c32f88090a72199433392e528a2363c9678e291b4e0aec7f586470faa3bd42bd87390eee4e2473f933aab174d047fb8801100e09cc8e1880528e6562c404803f286a1a4cac79449101611eca2f92cf1b6a0b04212900f26be1bb48018425101207e46968e59295a3b1c9fb5003a5de40326d3cda7100d3b1e9779206a86b4d047fb8801100e562c0b08809259e50d4763927520064f3c7145003a6823fdc400880702c220241398ec724ea3d7c54e8f95141a441c4cb8e092386414470d95bd1bf62cac8fa8b3f276a547c3ea93cf200611ec5f38807100209cc80680b502c249d43868ed128be2e9482c8c031ebe2f6c01f94d11cb20aec7f58b730c8e442ca0181b7033e0684918832322b244329e7cc87100205849e7819929613b1e9a081e3100d50d69a088072b162024967880b1b6a502aac5d58b25de1e3c32287d526823fdc400880704e6470c402816128e63b246e292e727ae1ba487d94c1286a202c23d82c11bfa3b1c6d481991d363ef48c4924aa86b42cca1a558b8dd251ccac592ef2682201c9678ff7100200fc13981611d9238047f5864706121f543c7920b213606840cc8dff265a3bda88bd2af24ba2f747db91171f55369e7718e009dff14543f0919e9fef3fdc77f8ff728e619946d38d8f22f1369e6d391f10faa))) (q (q (ReplayFast.packedGroup 6 0x200c5108d489bab200c4058dd52ae5382e9c891fc9d974bc42988eca9e3f1ff478f93d727fe078c2988806abf357e48a68e0a9a9345346a44f8d901a3e347c94e45901a1c547c94f1f9e3e14c43fe4fc1826e3f02882c80d0fae1c3c3e3868b22093c7e3fe8f1f1002202437984e92aa13e3645e8f8c9e3f200c78f92ef2b413c7e3fe85250ffd57f6afe9152a2bf14948af907e9f93202c16084251f914fae14a93eaabef1c64afb4eef82c23bba6f4d2f10a4a37a29b8c5a90cc61e027e0c1311f813f3e40181bb009a3f3a861cc89100a32448618859288945961aa8357100e47a473551cd9302265c8e68e1ca87f50fc40350d9900a0a2c0ea90d89b73201c6dc91649ca74c946c14e518582479c1964f57900a050c145847d1ead575613395d4a2a30af416d8328aba709b40b08fbcab4356844035563aac6361a9e2c48103aa0a2c0a182332789554e3ff80552aa633b49664e0b94b6282c7098a63100246f470595d2a28711fca5955d3a736476452d95d32736450c8a84de3845e378a9a0cb872c3a5292ad0c26d2b414a260f19288a9370aecaaa54e9a2f6535aaeac271236d469e88591a7269e58749ef939aa39b26048e687fcaba3296c8a5942d2ba25752789ca5b130240ec74b8f130ff95746ad593012459534ea6995d11c413cf640281d51e7953364cc87ff13021ff488d8ccb170e2ddca6694e920613c4e7898d2714b64f2ca4d90309fef3fdc9a088071ca20a2c729827302c24dc49ff543197f62f745f5925d286139467fb933510093bbe0dd82931ddd394e72990cf1fee39449a088071fee20344008693209a201414587c91ca6433c7c587910b023c7c8c290cf27ae175c93a84012225394e4008ff7101a394c3498ff7101a1f2438a87910b021cfc7768e450bae17549ca87451f9a16948e34e45901a3ecc7228d610d4a1d143a68f351c9a3f32729cff7101a1a4c4058ff7101a1f2440087150f22394c9a08807272a42b46ed927327ae175c2ea88050516050c7d48f5725ca45fc6779398a9071c5490954658ffe0ec4a325119817a44bc6c18de5223155ae149956a9ca720047fb880d2682201c0bc87cd0b021e443498f1f101a1c5472994832c314b8e406869f0e3e4b8a70dd03f1d053fde7fb8a0d2682200488389971c12453454e8e1b20a257f45109328a0a341449a08ff71002201c0b0865f10123d7c59f8b2b1f7e416c54e8a0d220e265c7048f951c3647846fd93b52a3e402496782732b7a0a2c72480b5213a202c7688be728fe12b4601844f09361294437945f17b6433c9499267258d4a4e768880917b64a4c66a9231258d386e9a08ff720124144403880102c2197c40492cf04e656f41458e49016a42744058ed117ce51fc2568c03089e10ec24d84a510de2cfc5958fbf1ebe416ca2f803f0faa2f6c33490cf1f2a283488389971c12386c8a69473153a14e49728d8f0af64b145108cb51dc638bc3bb93292462339439f94af0ece4f846ab8dfb276a547c6af81b9037a576c68a92c71c06260c919935901b63f4c0c182149abf41449a08ff71002201c0b0865f10123d7c59f8b2b1f7e416c54e8f95141a441c4cb8e091c36453480494730a72288499494af27c237ec9da951f0faa433c96782732b7a0a2c72480b5213a202c972857b1c5e4b143bb873f0ece355c6c78ee319ca32d49188ed117ce51fc2568c03089e126c252945f17b619a46af92931cee105410f821b258e380c4c19233040a0354a7690071b364752963cba510123d7c963905720c2419c8368fb71d06530c7928bfb27a24b4489c8b7316ed56f69a0880728fe12b46019009089e126c25290511fee20040b08b3f0cbe20245958fbf1ebe416ca2f8ba5259e1f545ed86691f2a283488389971c12386c139914d28e62a7440295bd0a7237ec97293b51b1e15ec510951f265252bc94392c720ae4f9c76892c50eee4cb4323943b295a514405a8255213a334c5f3942f20c2419c8368fb71d06530c7928bfb27a24b4489c8b7316ed51469a08ff7201241443ea8801100e0584a3988050a724b942bd86690cbe2024a3f84a50936363c9f392c50eee4cb432390cf0e7e16347688b3f16562a747ca8a0d220e265c7048e1b2b7a37ec9da8f5f229a288499494af250e4b1c82b8b331f7e416ca8f86670cca51442568c030896113ca2f8ba5259e2f6c13990f325ce576c68994c520c2419c878874f213a3d4ca4050f197ce41b47db8e8329863c945fd93d125a243c484453e7900e4b3c400803f04e6058440583c7084a42741608ee3295a37349f3941b21e63b247128d8706523cc40d38fc2a8ff41449a08ff71002201c0b08b3f0cbe20245958fbf1ebe416ca2f8ba5259e19948048f95141a441c4cb8e091c3609cca398a9d238651fc77f88052b7a563c60185391bf64b949da8d8f2a3e369c1e38be725de3712828d0092682201c7fb880104e60584a399051101240e414581ef271a42c472480b9016a1ba4807909d10161e3c32292e12a06557281cd051101240248679341100e3fdc400827302c251cc37490390faa1e3c32290f925c237fc2bd93b1194645bca60909b281a36547de83f3213244b4a678e671a624ee2a67c80710160f241e382b91dc63b240d081991f8544b67fb88011b2a42644029341100e09cc0b09473095e02f489694cf25ce) (ReplayFast.packedGroup 6 0x568a772c3531dc9386e5d2905b2a8e3a8c88d8e1a9c3b2e948fb91391c3539960838e649edb2e0c5b98ba52a8e454c75193411c37419c70d534197062dcc88d8ccb26823db2732c03b066e3992a73d4e729294a565b995e51a463a8c94a4d2396e657948a98b732236332c6918eceac274ca49554f4b901610747a5524daa461ffa7cbd3291f2e40ea9c0c7ff015e4e0286bd13921ae493274bd0351d2d57a64cb8a0b265257a474b54878d26521a74bc9970ffe3a5cb098e1c9a530af4a835535aa6a458c69493fb10065564a9a880505324ffc9eb94a69a5334a44019559100e0a4c40281d5294d4ea69d491b69a53458ca9a880d0fb23c3276ac805011e0edc76a54a7a452108478f82df295a54d48b187fd1e1a479c67f8ed6aab354d499a88032ab2201c3ff85230ff95566402922908423c7c16f9535101a458c3fe828b03aa1a4ca149558aba35744a53934fa69e34a4b0e95e6a84f20140ea9426a9b353645ed8ed1286154d69149535095a201c29887fc9dab343c67f8ed4aa6b2604821953503c6201c401901d14b641140ed8a6f100a2a6c9148f1f03ce07a471d91631da22f6c5c19453167e3d7c2108e3722e249fcaa094ad17ce3b844008a0d19e64cc40298d49006e57cc825910124e22884710921925ea0cc4712950b285e4f7c65d905f279652acb01911b20d241b45b9914d1e3e2604a528b871e224f447568e19298637cc5fc91491d424abc8418ba51e4e50544cb5535aa6a37a491491631e3e0b7c1db8dc710064eac81984212482550416182bb056a52b41998335100e36e40bc829327d63f941e7943f25fa4a646c382712baa4754a378e4308d6398c80287d91fe9371e91495351002371c29887fc9a1f012c68755358ffa14943ff4de9a45237a44018f1f05be1084a9a4de98ffa14943ff5229a4524cd46f455f982c257e2914c7fd2452507c765958f100148a62988806ab1f3c7cac7866922c61c343fe852b262a444caba863d24513b2ea0f88030ffa09b4765541f8ffa14943ff558fab1e4cd46f4558fab1e14c43fe558fab1e201c78f941f1006527cadf94cd167e2dcc54e89812086296c822916314424204aa58dfb2602344453791012736551c7af904b2b4e3d6ca8590610ffa37a43c895cf1cd614944cc8ba527562f9ca72916514163c4ca5594a522724b446fa916aa99b56fc401958f100e3c7ca0f949f22c637a43c895cf1cd62e945c18a9d1302410c52d904514424204aa58dfb2096569c5b98b3f2602344453791012736551c75193ab17ce5394a6685250ff953368b28a0b299a4b446fa916aa2cb56fc40188070ffa09b47654e6b80aa201c78f941f293e0a4c0f191630e1a12bc73580c922ca525c9fa900d28ea575489255cf8e1a1f6434987c722e64bfc3c3926125e6573aadfc7fd0a4a1ffa688cc931916076c14c847f011e3442a0fd41f2b7e0edc8b1880300aa1ff486882930f224bc42928ceca5574e14afd4ced8a5633b4955950f25e63dc2adfc7fd0a62507c40087fd1bd24cd4403826d1d96200aafdd5fb2b7e5232b0ed34f2c3a4f7a956cb83255e4ab48a5942d2106456ca74541f8ffa14943ff5535900a076c14c83b708fe4cf26f4c803100a37a43fe514385ba20140ed9142a9532cfc5c18b2b100a3adc538939b29522e0c95792ad2ba254d2ac7d58f0a621ff2a7ed11b29f9497692e906f283d4a16a52928522a5386e83692d11c3553f683392d128f545ae5ed8ed124ba386e9e8941f9f6e418ca618e82a0e32f6c7689070a0e72f6c768925d20de41ca707ce0f283d563eac78803100e386c14987fd22d653f49788d191df22012a7ec5250ff9386e3fe85250ffd57f6afe94a4ab1f201cac7880d1c3621bc40088030ffa53f497895a0a9fb1ffc29287fc9a9711ec6a54e1bab1e20344008803100e058470d87ff052653f26a5c2c1100610941498055076e352a70dc5250ff95066a4293832831563e40187fd22c6563c6f48804a8f74f4492e90729a33458c68c947b0ff941ce83990631c3541c68a48bf920e247bc6d84e55900a200c14581ef1016109472a8d7b23d24d0a6d8cdb1207a3a0aafcc17b2426200272bd38529a534ae864954ca52b419c9689294a2f7200c510917aa2c7458c3ff85250ff945ee8a6917a9a0b1a54abc514f970e453c9268c8b191e4b4467b9295a7a2497475690632529453e5c3924d25a24f448388fb71d06530c83191ef229e34148a44ea98cbe3aa2693cd271a56395aab5c80302e655aa840d0432102200aae5c8032a2a572a8f7cbfd23dd3ab65fd8eaca0c72fec8f75055966a41526d8cc031b613ede6018fb6a0e7300c839503d980640f2a8fd51f20c55066a0c90629d473a8c831505faa3e417a830d51f20c15216a0c9060a99b533478f4f05836e3c12789cf13290936ce6d995f8a39b473440155d3aba62002662c53f100d387670e8802990332046624db39b6656d2723c8011c8e1054a6254f99b66288481a95b5100653e481691bc9ddf3bbc4014f4fa6723d3a6a5d5cf1a9632a41974e37878245c28b1c80b1e3e4eac401505d97ee41743998d46a91f39f4a47515190164d7c93b516b8faa1a448b552498d261c543e39248993b200c2128337009a32748a891e8a437201414688032436458c2128055028605cc8a88e371b0536ce6d988029a93)) (q (ReplayFast.packedGroup 6 0x43d2a9bcd091a7654da87ac1df02fe0b7c34987c70e2a43d47c78d5d100a548c3ff9281264e5764939840126ae200c86190d920523894a049516a50305fc99382df190e1a4c3e3871521ea3e3c6ae880518fe385489888029c2b550440155d9a5d6200a87ac17f18fe320c25690f4aa2f37fc3c88738a64f20042088cc899333fdc9a04e6f84de39ba82dc80916563d7c7df905aaa7754ec19e8c989caf36f4ae5954b1bf62a746fb8801141a453472b54c7817a0a1414a94c7264d39be97682791cde2002a6fd10b29f94efe0ea93bea08337c43b990410b0d39c601c81bb2ba54b8640487150f1e4fcc970904d1ce234c4a6f4d5d9aba4cd2897d12f2a2d560e3749582a303365408a9180a35707548d55223932e1ffc52d92ab273640d4ad59222ab07202432295829caf4ca472b4cc3900209e499c8cc321354806400881726361054805531f9b224c7a952d3db27e535763ec880b1aba10944014d5d8fb235743d992a50cd248041dc83b710f6576470a92810ffe4bbc29f8cb7100e20048b1880b007e0b6c84f8d2b100532de3748808a40349cc3ec880b0fb60b048b18ff71aba4a94900880104f21ecc65b803923fa19a403c9387195a1ffc65386ef070e403a8fed1fd22c6200401c82791016561c8a2916d0a6a3f746528c9b064945b68b1803904f2202c8a28ca6a3fb202472c8db5100532de95286690fb2458c6ae880104f232dc40587db05821ebc3d887b324e647f422783c9078e115c1b3916d1012336c72c803f00f2022c65687ff201e51249b651fd9b0e458c7fb827910160b047e391fd07da116c1a984432642202472c8db51005451633486ef070e403c8a287ff1dde201a653c0ed194e326c1925201a2c6200413c880b26be04c4900844108b23b3484e8ce719b232547de5321a642561c99952a59aba32dc3ec880b05821ec493992a51bb248e494794110fb2202c6ae880124e64a946ec923922c63fdc16094eb1c16200aa08cd8722da3f1c1f6956ea2db32dc6c387d910160b043d787b308ae45b41be93e4a51f458c7fb81e3100209e440582c1101246d49af9201078e11049479410a473202c160952e9bb30ee41d78dd924722024a568802a4730ebc91c8cb724e61f6440582c122c63fdc6ae8801254a3314a7581e31012558c97788031d9247440d3844f1ded48e61dc8dd8a9d7078c8b1827910164d7c900844f29d533161db853f0ffd4a9640392a5076e14fc3ff52a58fb2202c160952f10061f646ae8801196e1f6c93992a51a7a1ffa900c1e922c601e49af84412401382e6ae880124e61f643ed8cb7254a14fc3ff52a59b6a458c4059387254a42747148e0a9abb1f648b1880b05821ec46ae8807198a1ffc9c383b72472200c6da80552b720c8a91cc7d9101610944014d5d8fb2202c6ae8425100535766ae84570fb2202c3c8835306a232dc16087af0f621ecc8b192731f8e48e440488031b6a577291cc6e92471335e66b8cdc9abb35747ba52398c8a51ac91c4d5d8fb248ac8b181e31aba09bc977900d10053dd67ba8d5d0fb2458c13781e3196e202c16087b124e64c1c40492130f224ae48008e2526be113c1e483c71dc6403440150018fb2202c8b18f751aba09bc0f19001089e0f241e38ee3201a200a800c7d910160b0433493530ffe19943d888a924e640046d48eaf22f13dd63ec87b31aba36bc4018db51eea458c13781e31a964bbc758843f100622846d791631fee09bc0f18e610ffe4d5c4048e591b1a4a6c79a8dff2325352e3ec880b100610943ed8db522c609bc65b82c10f6649cc6a587ff26ae2024992844f1bfa4e4471290a51dc652b4b0b50a59c92069c1945325901610946da916303c64c241e39325295a4e446c34d5d8b421ec43d98d5d0cd2501433482df0a8a42926aec7d922c63fdc13781e310161f6c16087b124e635744048d411d1a4bcc93b83b70a7e1ffa93bd27722a20f241e38441240201e4aee88029a8355044014d5d90160b046ae9307083a35041e093912af93dd63ec9163196e1ebc3d887b3075e02f4a2f84af10121e647ba8de1073216843778f651ec64c1ca3586a7247235027bac7d922c6466c4015239a4721d0265bc7d910161f6c16087b322c649cc7fb807b196e3dd43ec916311524bb41379211100e39bc76187ff10063cccac94cb7900209e465b835108b60d4c22192b5243e32e46c1803325de3f6a65bc27900f60b0465b94e119820edc3ff852525de4ac495b8fd49eeb1f648b18ff700f6202c3ed82c10f6649cc9778f7508b6110c95a8cb9197a32c4a0a93d52be2202432f95d89eeb32dc66083b70ffe33140f18f75282a404c9ea8f6b2aa13dd695a91e7196d4ad62218cbd1962479caf85415a5624d8c2218cc0a5c7200c40392e324523c7c1728ceb076655048b8927f248220041e683cf282a4ad47ba8d831c7e51f4a44909928654b8e3ff853f100d4d069149341100e200c0bc92e303c612b48af87fca68314c43fe4d258a4a1ff2971d53525c6458aa2ccb3f2a8d3e0614e8f80a9fb47cca7e5139a3ee44e483392d120da4f447db906329863a0a691d1531706348a7fbcff7100552aea558e0f28b252928c9c71b2325348e6918d252681332e5c1911b1996452ca168b8722b657f2948d37f1016372c94892cd82764b32787ccf71e1e4172ad1c0af051a) (ReplayFast.packedGroup 6 0x36549e491c91e123bc44068dff25114136642914d1002477c405870d0f224134914826f14664694a728c91056a3a6433486650cbe20247128dd3076e1ffc9538801076e1ffc2ce9178a54f4ae43c29271032e067c9538745230a3c3274cc70d0f2228d49098e99262a16942ce85b10b5a4b4c3d082b50e1a1e44aba87ff1e1236b480786e51d29567eacf880ca54f1ffc332870d0f223c242bc9178a3bf3214914914d100228d451981c729ca477c953915b05723414ad492e10d26461c3c8871526064b243e3920529063c0497c92b90f0a201493987550cd2199414581431dfa52fca0d95632a5238947e483b5032e49d47a38d0d1e61461ead48d05254e456c15c914d100228d48ef85b30b5a1a4c38a9303259220140a1842528023c22970cc851012197cad48d05209a4d5c37487ff25c2368aad4cd05254e41346429229229a2004a7291df03c611ecad4918703c634146429229229a20049c094831bce536a8c3c8090f26197c9ab87ff21a6461c6eb8f50a9b7434c3ff5381aaee379c3ff55a983c634146429229229a200422783c707923b8c8e885a11bee4814abb88091bce1ffa682c80d03c641346429229229a2004a728a350f2234144068de727561ffa682c8091a0a197c3ff95c121a656a49c083b700aa550a6f3d2a7190a48a41378a3329ca477c2128de70cd2558c0cb819f2309379e953915b057214f46f35185a5de14fc7244de7946a45344008a33190a10943c8922904de4dec8ef8de725de14fc29c87170d2218f49509579230a4c542d68e490eb21cf40cc94daa54f4134642914d10024dec51a8a33038e4a9c8dd914d1002321464887150f224f144028d5d287228d48a688011922508438a87910b5a4b7aa1cd48325fe50e42bc8fdf0f8e45caa1cc7150f224b7ca1051bba45220346e68d95237634141608425101a078c967909d0f2250e4a058e591c52129424d941b29aa205a682c8090cbe1e4c96986e90b62139c682900ea87336d480c870d287146ee3ff8105270141366428f89101a1c548a688010f2248a405e826f23be28cc98187c71e024134349880523761e0495c92f9051619a433295291dae49ec74e838d2a65413640685a50b3a4efc8ed904d10093c0640693d703aa3c046ae88049d3b065c0cf91e2a1a716846d78f4d84de3d32642c179229a200451a8a33038e4a9c64290d30d2e1a4c343880d2a6a078c74e880b2196550493a91d1033e02e405a92d725f63bc423693c91c8650841d5833b2a7d3f461d58fd0a1a7434c8b1870d28861ff4642817922bd434e642817904de434c642914d10024bbcacb87151f15565e40681e32b2d434e40291c51d86434aacbd54123a13e2e9778c85229a20047c581e32a8247427c5c80d1aba3e4c81794129f1f20347c78f8b27ae421a642cc8510ea565c256880d07fe10047da8c8528de1014ab384ad101a565c1ff8401202e4b22ab3d5672bd2265aab3cb3f096212b4406935720b64534400937b146a28ccab38ecf1932296c5108dbd2b96552caa08a9d1bf62cac5b994e520f2282c9949597190a14944c18db32bca37248a9948510123d7ca5290d7174a4b446fa826f080a1004253849d038e4a9c5c183ab170e205c95693591a064f5c9ff4d03901245344008c9929ca28cc681807b1d12067c7c14d03841e084c6818d011bfe3d2c3c892c91d225362a37c3b70ffd3ed6a9a901725914d669ac93351009565e256869310193216256880d0d26101464295970ffe28cc1ff83230336067c1968401094e127425884ad146a071c95394e51f6a2024a0d946f236e3894a138da124aa20346ae914d1002326438f94431b4a376c7c98ef125fe403c6be8f1d1d8a4af437387fca4ab202c23a9254990b12b4406914d10020b0c642871505820ad4405915b2842510c3b290871c8a3fc47f98da91aaa1dec92b92a322f21ffa843d2731aba430a642c4ad0d2620327dac4b10cbe12b4a43880cabd30edcacb548d9932296c4cb95cb2202488ca46914d2bd14d3e52d934e9dbf3b7c7da4c7d98fa3214a884e2b9c56202aa2fd2ef0a7e4742a38cf6b007e4b4a664c5db22e53a5e4cb8e96a80b1c34a028dd7267233227c4cf8928e2517c4045471895e51c432f834d2196466c3c786110f01466e7c4919b10053a465f48e910e1a3c229a7d4a5269e52aa745c7990dd2191474595270dbe351aa38d471079a0f3c84388029a8b19147788d4527e1421e2578f8903c60d34a2f8809210e0bbc05e91d70742460c1d7826f233605e498984212a82440c4008ea5081606f485191191dd151c61778f8903c609bc05e84af069a51c41d79183249a200c98995411ec24fbca63524da336200a843d475210e51c27c4c803245205e43fe84af03c6457aa93c8090f324cb4a93857d1f11560e404865f2b053ebe402847d1f5d4c167b5854f26b940be4068d5d205d3e0e977853f1f0548f6323923c9c2b05fc6c7880d03be385498286930f8e1c547c59335100a49344048c8718fe43d48988802a1eb0fdc1ff90f49c2b38546418c7f10164b6c20e880d0d2641347958804a6af1a4c9ab4f79901a176c6ae86931f193856406870f1c2a1ffc7bc88050d2650a4a5b88029c2b3854406870f1b1e1a4ca2995452a6e201497588029c2b20240bf8e15264d4936a9b860f249943d60bf93271c2a)))) (q (q (ReplayFast.packedGroup 6 0x5324595880916e62f6c52d80b5015e2cfc4cb8f5f20b65454822957f1bf64ed488591eb1afe4b2c38a87c7299220249859229141628348e18eed087e113c323922b218a39ba8f5ce0922024e6c8a99419294a419c86b92d127a241c4a548a212651368e80a95f90cd228847274d7fa5961c543e394c9101248a41cf8d7f1b4647ac33492ff100628847a48d7f25961c543e391eb25fe2014401828b0cca199c3348da303c653244049229074e20b41d2847d084a3d5c0a18f031c4a3cf490d8f4f0ffe4bbc29c945f1d923dbc40087490f223aea7a4c80b17ce4bbc727c8091ebe2dcc59f8b2b153a4c2c52d8dbd2afe37ec9da910b100a0a2c75b8a71259648a482d81e323be2e9438a8bdb1d92405472795cd1002282c0bd84472b221e4488092b92736454ca0c94a520ce435c96893d120e252a49948ed5132d3dbe40584a5089e3dbc7a44ec985163b22a54c8091ebe2cfc59588051d6e4e6c8a994a514b65074a5494d71eb6518a97fcd5d25fe57fa8f5c6ef0d264b2c38a87c729922024914839f201e1ffc6bf8da323d63574aff8d330f22200488388029a671c548c98d330f0147ae3ff92cb0e2a48a440291eb2bf2200a92fd2292bf23d327a7d4c90e763c243238f4e99972f6c4048f5f1536296c8fc90452afe37ec5958b3f276a442c9148fbf23ea2e0c751906714e2265c7048a2122024ca4a548ccb24be41c26bfc8071b47381c405853f0ffe1a4c6648da3100539be72c8fa6a5db4b2c4008df70cce1994740865f1d1a16843c8871524524bb47378e0724a235fc85f85791aa634dc7d08deb1aee41d427a52cba5963494402869319914b2e96588069a4b349440393d31c0e202a915c1db066e0cc4ad24d259a4a1ff40f1922b25de14c488a88029a4b34943ff92f710053496692922b271a09bc9d18802a71b3b0c0f1938d10053b9605a8ee4a7a74b2c9e98801100e550440153d3a596201c9e982792596201c349847d078247b416f928310120ee436892ef0a7e381c322923f2b5e1ffc749956f1a124c1494851eda3da41fc3ff93231c5241fc3ff9323245611f47c091ed2596201c34981db083a0f04234901f0f8e39749ce846d1b0634a466491611f5e191c87486ef2b02351c9a982ff241943a666490e90dd2561c32f878f298246e29e9c5310ff943a640490e927a6104401f8d8727523e8a83fd07f2596201c1e0922b26ae20248b88802a6173fdc9a0507f9f12201c74588012a82200a965c80325961ffc0f1922b02f24bdc149907f0ff94b2e0f1922b2596517c40152cb8a4a1ff291ec351247a4b2a842d08526154d3e8a9934e9d173a2c4038f89101a1a4c7458807220a05bc7c4880d1d5620146ae84b1017a50dc38a8f92ab4b3b4c13c95a5262d3a2e7458802a41b202432f913b24193a2e17791051d16551440693870a7e1ffa745d545101a12ac74583cf20b25514406902f09563a2c1e78d5108f249cc0f38f8508da0594a158da924b6387ca3a8e31220a439ca11880b10121ba43c7952721f651c47258f3b26360e6c38693b121aa351485787ff21d63ff2745ce8b29ba360c1c28de508420aec8ce4f3baa8a2034255925b101244148739423101609e40b2878f1e7651c43869372a9bb428c8824e8baa8a20342559105205e435429f87fea6e74dcc2088e8b29b9379629f87feaa8b3264aa288051bca4414863935b0d2649ac7788fb326d204c47739587272d4da6aa288051bca4414863935b0d2649ac7788fb32852430c873870f26d255144029349220a40bc3498de5218e4d6ca14926b1de23234ace93e506fa4eb29b4cd872a82426413c816526d149ae34993492a8a20146f29105218e4d6c81790e70f8e49ac6ff8131025a360c7d995492b3a0ac49f2837d278d55263e3870f0e761d9caa48693100a326413c93171b2600e46db526ba20a326413c926b10ce33ac105526b9d9a422c9eb926a9f674f5c0ed8fb2a6d34da4775c27902ca3baca8455458d2633226f2d0a3220940be88290a30d2e0d344068715205e20141c8910504f205946f28d8f025a1f1c8739545248e17949cb86e91d8251ac6ad95410f1e51c47be53498d0e4414977853f0a621ffc9a49249101a578440295b32b814d269a485450a8e202c85b95e1100a1f84882853f0ffe3cb4924880d24f2363c2c68e3f21b6388c7f8878f0fc21b8436b86db220a439c7e290af1a7212ac7c492e3100e14fc3ff82e528814d2613c816510125674208839f007e4d246b790992782361a711c4211c45436e86d908f00f24992924d5e124922012923d3e5248e45a2af0d1050a7e5782675d587272d578621087ff2bc202c4675805505323a9cb035105a2c654d48828f8909564b8a9cbc809007e56747fb8279082205940c99099235e076c9cb880cab831b8499a8f89100e14fc78f88090f1e570497787ff07660bbc40195412716490493f946510020aec8ae8fe522e9574652d95d099931f1c6ae8cc8ab0b05e40bd81612906200276fc80107560ed498d8ede99871e4466154a3a91a528a942cb8714de4a128efd1df10053cde236846b1fa136de6db8f369967458c405811519665614713559fa45209bc3c9865f1db2375c93085a50b3a36b49dc80bf0ffe0a4c8698e492b3d477e8ef880b229a200482694210eca456c642870d0f223264914826f26f6) (q (ReplayFast.packedGroup 6 0x1f1cac18d4f1bee201c3c8880324524b3c3c394c91bfe364431e91c11b0648d43a39019101557fe29c91129b5f4b2c91487150d261f1cac18d4f1bee201c0f187910f02200c6d785a50f0e40347bf80b9051620146ae95ff1cfa364431e91c12a2248d43a38db4ab0f4b2c38a86930f8e560c6a794c91bfe4c2c914865f2b0e4fccaef913d1a0e36bc403919b271e521c3ff558390121e3cac14d4f8d264b2c3e387151a9e1f04914930b1aba4dac9b7864725e6200413c94c91bfe20140ed91af24e600fc6cc880b242a200c661909b0856106c3c395c9082e46cc9ed820b1f7a40942218f371e0936669b5842510054dae9b5880b1b32191c91786691002353c6408f7d259648a49858279299237fc34987c70e2a1f046ae880503b646bcafa80792536200c1098441295a4fb27bed22f0cd24b2c34987c70e2a353c3e092292616200413c94c91bfe3574402803f1efa3ef420b8415274a200a9b5d2cb245248bc34987c70e2a353c3e08669261635744028801007e09e4a648dff26d61f1c6a792cb242a53246cc8735245e19a434987150f824fa49858d5d100a076c9398a0d10022dcc9ed954f0f0a200c3aa918d17ce450c76a8ba519954dae7be8fbd082e105440193a584f237fc0ed91af213206e419882b519fe4e94a0d8f3726d53666965922f0cd21a4c3e387151a9e1f049f492292616200413c94c91bfe357440281db24e6366490a90ff0d264b2c3e391b3245d43fe105821308861104236846b045e43fc9148801007e4e4c67f8fd1082a370c7a292452be943fe76994ad100546ce91486d323653666965922f0cd21a4c3e387151a9e1f049f492292616200413c94c91bfe357440281db235e00fc4058d9921fe1d046a386ef24561a4c3e387151a9e1f046ae880508823ddc401522ba456378c8458fa3046208d420b84152a5e3f448da552f85823f44a974d47a59648a498594c91bfe357440281db235e49cc3e386931a8e46cc35a820b1ada11046c48d931b9536669659229299237fc6618802a45f4b2c38a9229100253246ff922f27b61e046618802a45f4b2c91486930f8e1c546a787c12616200413c94c91bfe357440281db235e00fc9178fbd0f021e1c4018d4d037642646cc956d0c7a45e4927556daada43fc6b98d7926fe1d1482053e9a59648a4985880104f253246ff8d5d100a076c8d787c70e2a197cac393e90f1e1914952956f2582082c40192f30e8a328c22093ec9a9f4b2c914930b29921f1c3498d4f19921ba489d86451a1251ac6f88d3b0b1241dc7768dee99933324af5880699934bbc66494c91a9e4b2c91488011bfe1c5430685e525ca1e049eb922499934b2c6648801100a48a47648802a7af1c54afc88029993200c96586931992201c8ef919b153a1c543e392ff24522cac7df94c91a9e4f5c400803f141a37fc5b9930b14b6497c738949f0ffe265ca2485251c1228847ec8e57265247d49558f5f1b92579494f90192bba36448bc529f974a2f6c4058be7167e454ca0c94a520ce435c96893d120e24a7c29e94f5291d4a7e5c1929ea9931f1c9658715245253244048da31aba57fc2f085df2326200401f92ef25961a4c6d18cc9100e48a46bf87150f8e3574aff85df25fe4f5c401925f0ffe14947ec94c9101217848c9949f2bf209bca0992071c92113ca90880129620664a1255219c4a3964a908fa4a3271c543c891932c313f661378079016a3f62776c6ed0a9a1ab26d1cd7f25961c543e394c90d2648a440281db1b46201c77688031fa6368c40387150f8e532440482e126ce368c7038806a6cf4d9c29f87fe9ddb20043c88eed1bee168474691931e12191c334866725724c648e987451016200c402918d1dae050c64882b728013f4e4028fd326721c547848fa723323f044014fa79afe1c543e394c91fa64ce439c86471f4e20246d18807259648a413c90491c493f4e97787c725961c5491494c9101200fc6bf8fd30c8e1cec7d18da3100e201419b9229007e09e429892071c4a4dfc7e088029b4735fc96587150f8e532440492291b463334400803f259a4ce42988ec3213e544c72c8f591f460cdc9658ccd1002368c985880503b648a4ad2843f212e200aa89d51310014b3666688011b4620140ed8d7f25961c543e394c910121a4c8c987390c8e4b3438a8f09232633344008da3100a1f1c34992f90b52370440193191b1a0a2c3a28e551baa0f2440552f9999a1a4c3e392cb0e2a1ce4323936f1e12464c91494c91012200401f8da3261609bc40281db1afe4be43c08e81263219a4761952d0e8a3e9c8e98fd3241e0cc491584171da611042358dcb19664d82966c7870cd2199c7d3931910060cc419b828b1dad33366d192cb0e2a1f1c34987911bee3a348c98f090cce4c643a28ccc9b97202c9bf8dcb259a3f1a6d1d2cb245209bc40281db1afe1c543e394c91b46200c1458f5723ca4efc4018805259648a49778ec8a77f20043c88eed1e12191c9df880503b611f41458f0323ca050c7ab8809245202e405a909d084a3894a8a803b1da64dfca9855159f4a19a498a87491ca94efe8e89015277e113cafc93f5257219a43a491d327d954867d186472a41368e4018be710163e2440292cb0e2a1f1ca6492290516368c5f3880b153a3e245d292cb24524c2c13791df100a3adc53887150f8e) (ReplayFast.packedGroup 6 0x296ca79954b141a2cfca6f905b165628848a68ba51ebe40ec9c294d3276a442c8fb906722d64b4486b94a522a614fc8be5011a5e6200c212880b0e1a39ec40082dd1ee64044af58f891a7940469fd87fea5cb57ac914853f270e1ffaa4cc79129324b948084d219a42346a729d09d1ca55466a8c8802a70714fc3ff5519900a48a429f924e98fb48a42d08c7d10024f6ca8c51f7a3ee4e0ca8f53d1a0ce435c96893d120da343c67b4f739ee657aeaf593fe9ee73dcc40087912af2202c401901121865264a7751f9941647e470995911306477c86855799ee620042d0853f0a8e151440187ff2aee55e27b9d2291ee609e482488089a37346c9db52b3815e4aca7b9c78f0cbe57dc7b9871724a13dce9148f730cbe476c13c878f2bee51c4374854529be202c298937110064edc6c290c90ffe3644931935ca3b71e3c822937125aa57dc40191db1f1d3dce29f92290ffe021408283b101623dcc40153fb900648a4a6f88090e1a00fc13c93fb00aa4e1c1db946d213239946c395190262059c794909b057655549be53fb900648a49fd88050a7e493aa6fc8032452537c6e08ed91001537e9fd88050a7e493a6d5d42f1b56537a6e0cdc10cba51dc979907b193248a409681e704f251543908d1b1a3e348485193b11de256ec10890ab2aa6370432e94770f1e1c8468d8d210dd236b4987955d1db614fc16187530eae18243058d430ffe4384aba8eb4aaa748a44018c9904f204b40f3821102be493c09e95531006465c76982b5069a0ebc8538e87294212647fc8f42a147370432e94770e421d1c987507b900637046c8922920f6428c6c193870a7e1ffa83dcdc11a3634846d68ed90dd248a440194550cba18e46c88d1f2aa614c4a7b87ff270e3ca46c1907b0f1e40ac69c932b1f361e846b88f211bd9566664c8a5b144256ac9e592d92b3137062a28dc0a2732e0ca17911aabcb57948fb5419ac0650626e0cdc10cbe1e3c6eb5547a2a65294aa39138a6234b4492e505f9b0e36aca16905f2c064c42743c34d1d0d430e40281db08fe430a939d2731e19554e97293b8aa873a8c9c191f69cd3202432f8e68aa3320040989518a8e3197ca38507da21647cc98851e9a3d23d32a93c6452a4d4c468339310a7bf296c9ef8ed320f938d69ed85a11f79485e1db9216a6234c44836528ba516201a72dce5b227e4802a03c415280d3f06098870d19863c243b48fc09bbb01542128ddd020e38d4aa195532a6619a47f3517d8ffe26648be8eb8a4b3200413c812d24b131f62d082791001320e6418c7d100d5016a029228a6bf458c9af8fc30876335a92fd25f100d46c68d887fca10342049114e979d2e4732775ceeb10013b8e771912ea21f443c9654ec99d92201a8d5d1ab100d57e60bc95f89e9b3d3440352bd9fee4af295fcff7257d570eaa5904b2b8541b68368fb720c640fc7414fed944232647f64dbd9442326452d8dbc9fef3fdc9a052cb9da2458a81fd03f2596530a843d08710195616ac2880c9c574b2c7154d5d9aba203289cd2cb227138769658e1ca52b4b2c94a4e1ba596386a7b6d2cb1ed9520ea41880c9f6f4b2c7db514fa596453a92ed2cb24b945ae965916aabd757ac40654d5a5965352802d2cb2009476e8ed880c9d0f4b2c7434e7d9cfa2032a64c6931019411638a880ca087410cabf90451932296a965d2cb24521c5434987c72992560c6a7857925fe09e413788071bee4bb468e92e4a5ff1c5434987c72b06353c97f94c90af2434c9728545100d4bfe9659229299237fc86987150f8e4bfc40286932b06353c2bc92e51b1a561c401880b259e3742ac3cf89174a477c965922921a6561c59f905b0e2a1a4c3e395831ebe39b4a648d4f0af24b946c692ff14e220143348b2b16e62f6c9858a5b100628841458dbd2afe46bc38a87c70d26560c6a794c90af2151497251af953a46bc6fd843f276a470c7bf91bf2216282c9fa91e9132e3824994910125565074a5491531c1e535ca0c90d7210a419c837907117ce555c91e51afa5961c5434987c72b06434c914930b299237fc73692ff100a46bc76682311c4a082c6a78803051628847c4857925ca363433495870f224cfc223921b29924b2c38a86930f8e560c6a7857d2792355c8698f5f16e62cfcac38b2b26164bfc52d8a211b7a55fc54e8dfb276a442c4028dff245239b476682310416200c1458f89174a46bc82d857925ca36343348bdb08a6113c9fb8f5b0a4a47dc4c190671d6e2f9c80c81432bba3274b0b4eb79f122e9496587150d261f1cac18f5f16e62cfcac38b2b26164bfc52d8a211b7a55fc54e8dfb276a442c4028eb714e24204880939b22a6529486b92d11006477c3348bdb24524f447279071015e54f4a5453f7889e111c96587150d261f1cac18f5f16e62cfcac38b2b26164bfc52d8d4f144236f4abf8a9d1bf64ed4885922910064b3c7c48ba523be416c73694c90af24b946c686690afa37fc5ed8b83245a3a8c88d906725a24fdc402828b084a32bc80c8143292a52b467a9336a7ef2f9c9e88e4f20e202bc06d8997130653e481a94a8a4371ffc057921b17ce393a99fd229201a3dfc99f80d901ae05ec8f493f7257233848d450d3a59648a438a86930f8e560ca648d4f0f2237fc9858df70f02201c40181e321a61ffc6d7843f253657fc96587150d26))) (q (q (ReplayFast.packedGroup 6 0x48a459f905b16e62e0c96c922d23e6419c5958ed11ebe477c54e8dbd14424c2c52d87ff132e41e4ae5954b1bf646c488d92d124ba4abc5c394a522a64aac81a852513053d9e934880722be12b49148803259e3d9c8fc8f41170651748af8f892616200c9c88a9d14b636f451089972b96552c6fd904b101610945f49269100e12b491492cf1ebe2dcc5ed8b3f295a4b9467b942f1dca29bc70d948d0a4a260a83ecbdb1f122e948fa93b520f951764018db51c52202c23d879104de078ca2e807b1b9a3b8c95e91cb292a364477886470e721c648bc4f41953a3e249858a5b1b7a28848fc89972b96552c6fd904b1ece2fa44058f5f100e457c256922904de126c2528b7317b62e947ad86fd0a4a39e44c18b2b23ea3d0465d91d929f24e6c8c08b3f2a8d3d067c4930b14b636f454e8a2123f2265cae5904b2a9637ec403915f095a3d9c37e8e79165647d429289831eb62fa440592691ebe2dcc5ed8ba51e8228844cb95cb1006202c212880722be12b491491df153a4c2c52d92ab291a3e5c81a8a6f141626bc4d6828b028611f464b8161007e3c64945912101a655949744f41967e551c4018425295a33da8c0c07b0a4a46049778f40a3f33d9c5f4880722be12b49348f5f245209bc5b991df153a2f6c6de8a2110063e249858a5b174a441c0578a0b23f2552c8258dfb2ad63d6c3438f970dfa14949558e7926964bd459595771e1e4d7aab5c80b2ad6200c02a8425095a48a4967930b29ce0edc9599391058248249bb4f67a4d2200c3ff8f67101555de403915f095a48a40f188031e9a202cabb95f8a4d32a747c4930b14b636f4510880723be078c40192ef2b9a5644aa58dfb20960b6c334915f095a48a49678f5f04de126c2528b7317b62e948f487ff132e49a416d880722be12b4914880323d21ffc54e8f892616296c6de8a2123be078c97795cd2b22552c6fd86691ebe09bc5b98bdb174a1c34afc90f31cbe0a2c537931517ce5534754921316562cfcae191b10b4a16749da91f71b5a419c807916b0dda4b444c194a321ad5536403915f25de0b6c2569229100647a43ff86690e1a57e487981e304de397c98a8be7132e2a749858a5b1b7a28848ef95cd2b22552c6fd904b259e3d7c2528b731002527c8a69231007e4bd4aa69513201657740de93631c5253549a38525213d49a64058be91b6a4e44aee8e291dc63634772807914de49a4afc93cf0ffe3e249858a5b1b7a552c6fd8f5f24522f6c5108803174a484c88985a50b3a34849dc86ef0dda2cac4c1919919422cfcae1948d1d154f3e8798e5f100245349e78e47007e4bd49b182fd05f62cac076910f26bd49a638c871722f14d8e25692290936129421d852505b6200ca8995dd293e21e413781e326164d8c93482b5100200fc4018079213e342c95f554d9da22f6c7c48ba505fa2cac9af5315900619a4256870d2bf20b6c43c9229259e126c25281e32616109416093151002527c01f93cf2192553421d83d108963b8c03c94b51f9e361c292909f1a170e9417c8d0b24014f3e400803f10064b3c0f193cf1cb238a4a6a9201074a149484f53158e1a0b6c334922910061e4498a92130eb21d242d2859d1e1236b46ff92a12032447c889515fa2be201c0f1880325de47428afc80703c6200c3fe922902f2457a89fc997229946c659f9490a3332fd45fb919924a646c48c0913f221d3c3e5fb87311e1d4c26403816f261152464048b2b2921469e8d38ea2aa4f2024403826f03c605e48068c8301723b84802865f1de21ba4a93505f99ee4ed45c18f89174a454c82f8d9725293bae40090991dd557469da8a5b270a4aac8d38d22ac271084a9a938700aa0edc7bd950705760c8a8f4c80703c64e1c8f4514d9442572c4008a0d2299448601f91211f714d7e59f9546a723202c212847b05824e4409c844d26bd3a2ea1795469f133e244038e8b2a3145364018a21229a584a745c8031f12201c745954110014d3e5c1934f22a62e1c98695d1255e37e4a2b534f94b64aac9a75519aa32202432f878f2bee19143748d3925a6537c4058e691ee614c429f85470a8a49443ff8ef52ad251e498793b325e635d44018d65100237b49ed84f500aa4444791907522ba39d46c08682aa33546440152e5901642746da94ad1c524e447298d86aa33546497293ab10161514a4c53ab8a7e4eac3ff52e59b7a2884972930b14b653ccaa590110b4e31f498f880127b657ac985922917b6453401f8279141a3d7c59f8a5b1ee64324096880b17ce2dcc71a94df1da24264595905b285a33c416e8ba50a62260c81d938529a6551c29f917c99e331f4af58cf100aa067c8c287fea63f396498f8cf0a0232004af590111b1e43240af880b29de5012808cf7320224b9472c95eb2452200401f82791cf604c4661909b1a7a199c6eb93f9272134f640092292bd64c2c6de94f314b6527c54d95c32a9637ec0988cc31ee62f6c8a68a0d144239ec7af8b3f1a7a1ffc4cc9329270a57eca8585451dea55a43c08b2b22a65064b0186e1174a2dcca5293d127f62fa2808ce2525ca39ec72c853f0ffe01549384cf19ee6389473d9270a63f014c02a931f1b0554ae157952b19e139ee9798e7b2022200a73dc8011cf61c3440584251005404680892f32bd610944058be70e1a39ec5b9853113064c2c9148bdb1b7a) (ReplayFast.packedGroup 6 0x3baa8b8d15f2a32200c93f880102ca45c4a9a88090f1e0fdca3890952c2614fc3ff527fa2be5464aa08802a2e345c440486450dd254d48af88032a325504400827924fe3a4c3c7865f242e3dac7f4917526464e1cb098ee103ce04b4a159095200a387c8678fbd0332103c1fc846b204a4904a4b929ca2eb457c29f87fea2e3457c40195192a8254d4400927f22e2496416f83cd22ea1ffc29f915f9006201c0f1915f10123c7c7c484ad02f210848e8943f190649d405c8ee10f1e197c32292d31ed642748028e1f2a4e11ac236932d100237fcae98edf0332067cad88f7b26120aec191509d9006202c84e8e2aa19f200c867870d1c553e268af88090c8a3e24374865f0f1e39a44038f1f04de078c401910722be20247c486e90cbe3c7c401900f0d221a5498e88090c8a3ce4889531d90024c748af88091f12197c3c792d30dd2403c34a8f2f153a28849858a5b141a45349948f8922be202432f86e9201e1e3c9698d3f22be3c7cac8880723be3e249858a5b270a2ca459f91531012197c374900f0d0e2e0c54e8dbd2a9637ec9da90fb0f1e4b4c7f68e1123ea2f6c5d287791a624ee45b98d4d28b257448d38f0925a237d4aab914f1eda587ca524d3f9a7e1e02797cf2f2a365182883c7ff220e3d34057829324be0154400817b02e605dc930900d219e1c6493e8f3928c2202c252849b1b5a363497986e31b060ee415e8e9f1bba0c940848dbf2539457e403915f095a48a47b388031002441c3ff949f0a4a260aa4fc803100e457c25692291ece200488389970ffe527c506849b094a2a749858a5b2462202c212904b22f626bc4d694cb20f2448c08f95ab056e3cc49e58fc324423d52825d23117d2202c54e8f892616296c6de880722be12b491495912a9637ec8258f67100620048838997229a4bd43ff803f02c2527c7af826f093612945b98bdb20aa442c8fb8f5b0dfa39e45958e0f1c3a2fd45fb83eb24a6396c8c08fb8a3ef2f6c7c48ba5153a4c2c52d8dbd100e457c25692292b22552c6fd904b1ece200c4009107132e453497a8f5f20aa2dcc88591f720ce48c45f48b83229e2cfca555231953a3e249858a5b1b7a201c8af84ad24525644aa58dfb20963d9c4018801220e265c8a692f502c2527c7af826f16e62f6c5d28ed10e1a48c47688a9d1f124c2c52d8dbd100e457c25692292b22552c6fd904b1ece200c4009107132e453497a87ff293e283493492cf1ebe2dcc8ef8bdb174a3d6c34386fd29ee2cac59f954722a62f9ca5290c92bca4c34714945722f640c489195991ca63b945375231970648c48f990672236200c403915f095a48a44009107132e1ffc01f8161293e2834137849b094a477c54e930b22f626bc4d694cb20f2047cacc920114de344ca2d8ec8a2374154885911b25a249749578b87167e52aa7b3c80722be12b4914959123be2a7451088032616296c7b392d91f7e567c9558f971416441c3ff89970a4a260c840930b14b64404a7c95cb14e1567e7df8f5b100e457c25688031f123d9cacf9229167e416c59592d91da249a47af8a9d2616296c6de95912a9637ec24d84a516e62f6c5108ba52a8e454c5f394a5084a579498691e90582515c3ff8997283614944c192ef2062282c0b0928b21e620145378d271aae3a5c9e58f152a7649b49fe931b280e3cc46cf5031900e477c54e8a212616296c9949031283a572e6938d56ab23201c0f191df1442200cac895cb2b9a02bc4cb55e596562f6c7c48ba52362579486b906726213efe403915f095a48a44018f891ece567c5958fbf167e416c7688f5f16e62a745ed8dbd14424c2c52d8ba5170647a44cb95cb2a9637ec8d893b523ee419c81a8c89191e452c8ec913920fa4b445f3925d278a4a149575035953a3e249858a5b1b7a28848f489972b96552c6fd880722be12b44018f672b3e48a43868b3f20b62cac3c88bdb206a322c82f8f89261640d49808c93153a296c6de8a2123d2265cae5954b1bf62e0c403915f095a48a44018f672b3e2cac7df8b3f20b64b647688f5f093612945b98bdb174a4bcc9a79295269e4bcc98590352602324c51091e9132e572c40391df153a200c52d8be71a464aac9cd93292202282c5379099192d4a5683e929517262e546dd939b070244047428ebd14dd417e9fa878520be4c2c9808a212b96201c8af84ad2452477c54e880314b64aac9cd93292202282c53785b51f81417e82f8be7084a348e934880722be12b47b38f890582506c401813926164c046498bdb174a567c9148b3f20b63d7c5958a9d14b636f451091e9132e572caa58dfb276a2dcc8d891f720ce1ffc5c192d91da2126c2528d2322a64b44a52925d170e4c34957945717262e549e586c9070234d474291ad1e8629bc1428e97236e39444c1534fa06a324c6458bdb1f122e94403915f095a200c7b3959f24521c3459f905b1ebe2cac54e930b14b636f451091e9132e572caa58dfb276a2dcc8d891f720ce3b443c89269259e09bc0f191df02c205cc50593292556574482f915325a22f9caab94a524ba3c24986934f1bfe515c53793df1dca0844a4a8ef1246d47a6403915f095a3d9c386922903c6200c7a691e9076e526c9fa5035900e457c2568f670e1a49a491481e31006389481a8f4d00aa44949fa503597b63e245d2880722be12b44018f672b3e)) (q (ReplayFast.packedGroup 4 0x197c4048f79100e4b2419b8331288a200a964d4191ef2201c33492c903aa49c499e908710054cf6a0c95351ef2201c334865f17b64cd4538942916e62cfc82d8b2b1012075454e8803051652b499e8055296633dca1791e7174a260c8218dfb276a5244aa1906722aa2884a4650d7900e43644015155aa6a20247af8b3f20b62cac8a991552c06435c5f38be925a23cfc8af90212925457e8af9072a88b50640ea828b288935766ae8e7ca8334cd44025603ac065064a52906721ae4b44a3d4e7d9cfa3e327bccf79100550a6240942910153de6a9a8f79100a14fc9275519aa32201c0b0880102f60754961948324e64c0c9fa86692ab554d6a9a926f22c536ae8af8daaa4e7457c93952c3a2be4b0a843d15f210d56168af95849f1f457c7c74f79a2be3de270ad15f1c2935768af8d5ca9fb457ca7e5483a2be520aa3dd15f28f53e368af8f8ca593457c964526fa2be49ba99ad15f26694c0e8af93029cfb457c73e54c9a2be5322822d15f20894b5696a915fa2be200ca8c95411002108493f959b22be0edc29f87feab3714fc3ff80552b363c7c8af95190a7e1ffc40195410a621ff492c90a89e3f202478f93872a0e151c2a28d8f24f236d293fd15f24fe0edc9c1527fa2be546493f917110062004a9a827908220b7c2108cff2092) (ReplayFast.packedGroup 3 0x80329923de497795352832201c145958520295326a6493350cbe19943338b7328523574822842510054116a9a9419208a4b545ed88091ebe2cfc82d8b2b1ef2201c7fb8a5b153a202c5f38ed124de200c6de8b8321b23e3cabf8dfb23624ed4a7e953528323de440388030516075413791e3075e5462a7ecba529fa36acb01922d2b46454c96c913ea66b50a42108802a853506432f88090cd23de440381d528524cd496490d71c2a0cdc1988e251da6021cac44e15a83254d47bc88071c2a4cd4a14880904de200ca5691ab238a511405a83f72a563d1a964d3351ef2201c96490d910054b26a0c93352852))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082008204000000040000800000000000010009080000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082008204000000040000800000000000010009080000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082008204000000040000800000000000010009080000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 79, 84, 87, 100, 155, 174, 206, 213, 219, 229, 235, 250] 0x400082008204000000040000800000000000010009080000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j7.mp hpred)
