import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1fe3846f85f)) (leaf 0xd219431825)) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1fa3b46e8cd)) (leaf 0x14227c4d88f))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3f43f87d8f21d43685d07a)) (leaf 0x3e0400790ec1d02c038)) (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe3045f8af)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1fa3b4728cd)) (leaf 0xfe1c437867)) (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x790da1ac35061092)) (leaf 0x19a2b446885)) (.fork (leaf 0xf617c2d853) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1ee39c718c7)) (leaf 0xde1b435863)) (.fork (leaf 0xee0fc1b833) (leaf 0x1ca2d452825))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x4007f8fa1ec3b86f0be)) (leaf 0xfe1ec2f83f)) (.fork (leaf 0xb215429815) (leaf 0x1aa32462885)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0x1f23dc738b7)) (leaf 0xf21d432835)) (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1f23045c8b5))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xa213424845)) (leaf 0x1ae2dc4b817)) (.fork (leaf 0x1be1fc2f857) (leaf 0x1f23846c899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,(up h 50 [49, 52, 18] (by decide))⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,(low h 60 [59, 58, 64, 44, 28, 124] (by decide))⟩,⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,(up h 55 [56, 51, 63] (by decide))⟩,⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,(up h 70 [66, 86, 102] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,(up h 53 [54, 55, 49] (by decide))⟩,⟨(up h 27 [25, 31, 59] (by decide)),(up h 82 [90, 114, 18] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,(up h 63 [61, 47, 31] (by decide))⟩,⟨(up h 42 [41, 44, 10] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,(up h 58 [60, 50, 26] (by decide))⟩,⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 92 [90, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1c234450861)) (leaf 0xf21a433829)) (.fork (leaf 0xea0d419825) (leaf 0x1c62ac538a3))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x4007e8fa1e83705e07c)) (leaf 0x104a07)) (.fork (leaf 0xc214426811) (leaf 0x1822f450841)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23a4688b1)) (leaf 0x1e21c437851)) (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x6a0cc0a813)) (leaf 0x16a2744a893)) (.fork (leaf 0x1ba1842e81d) (leaf 0x1be35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1f63bc758e3)) (leaf 0xe21b43282d)) (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1622b45282d))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x42004)) (leaf 0x14624c42883)) (.fork (leaf 0xf21642b819) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x4007c8f61d03605c078)) (leaf 0x1ee1e43b837)) (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1fa3045e8bb))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1722d44c895)) (leaf 0x17626c4981b)) (.fork (leaf 0x1c218428821) (leaf 0x1fa3846e8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,(up h 52 [51, 60, 20] (by decide))⟩,⟨(up h 26 [25, 18, 58] (by decide)),(up h 81 [83, 85, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,(conC h 1 (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(up h 96 [94, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,(up h 56 [55, 40, 120] (by decide))⟩,⟨(up h 31 [29, 27, 15] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [9, 10, 25, 26] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨(up h 46 [48, 14, 110] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,(up h 54 [56, 50, 22] (by decide))⟩,⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 86 [88, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(filled h 1 (by decide))⟩,(up h 65 [66, 73, 81] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,(up h 59 [60, 27, 123] (by decide))⟩,⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 94 [93, 96, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨(up h 48 [40, 16, 112] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x1c23746c8a1)) (leaf 0xd219c31827)) (.fork (leaf 0x6e0d419823) (leaf 0x3403805089e13826048020))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023f46e87d)) (leaf 0xfa1ec3585b)) (.fork (leaf 0xc21442784d) (leaf 0x1822fc5c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1fe3c4778e7)) (leaf 0x2dc3b83f06f0d41982702e)) (.fork (leaf 0x820fc1b82f) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x9a11406805)) (leaf 0x1a626c4b893)) (.fork (leaf 0xba16c2681d) (leaf 0x1ba35469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f23a472869)) (leaf 0x3a83d06e0d81ac2502a)) (.fork (leaf 0xee0fc1b817) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023f47c8f1)) (leaf 0x3f84007f0f41b82f03e)) (.fork (leaf 0xbe15c29847) (leaf 0x1ae32463887)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1f23dc748b9)) (leaf 0x108175)) (.fork (leaf 0x18a19424845) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1f23643c859)) (leaf 0x1422644a819)) (.fork (leaf 0xc217c28821) (leaf 0x1f63746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,(up h 51 [52, 49, 19] (by decide))⟩,⟨(up h 25 [26, 27, 17] (by decide)),(low h 80 [79, 78, 76, 72, 112, 16] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,(up h 61 [62, 53, 45] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(up h 96 [95, 92, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,(low h 55 [53, 51, 63, 39, 23, 119] (by decide))⟩,⟨(up h 31 [32, 27, 23] (by decide)),(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,(low h 53 [54, 55, 61, 37, 21, 117] (by decide))⟩,⟨(up h 27 [31, 11, 59] (by decide)),(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,(low h 63 [64, 61, 55, 47, 31, 127] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,(bitC h 57 0 3 (by decide))⟩,⟨(up h 34 [36, 50, 98] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [44, 60, 108, 124] (by decide))⟩,(up h 76 [74, 80, 12] (by decide))⟩,⟨(up h 48 [47, 40, 16] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1ea3b4728e3)) (leaf 0xf21c434829)) (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x15a29451825))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1fe3ec778bf)) (leaf 0x1fa1f43685d)) (.fork (leaf 0x1a615c2a853) (leaf 0x400608be1782e050040)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23d46a8b5)) (leaf 0x3c0400710dc1b028030)) (.fork (leaf 0x10113f) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xe21a418829)) (leaf 0x1aa2744a885)) (.fork (leaf 0xc217c2b81f) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1da3ac668ad)) (leaf 0xfa1b43282d)) (.fork (leaf 0x760cc1581b) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x6604c)) (leaf 0x19226444887)) (.fork (leaf 0xc216424819) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fe3f47d8bb)) (leaf 0x1f21e43b875)) (.fork (leaf 0x320340580a012423008) (leaf 0x1fa3045e89d))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1822fc5c8b7)) (leaf 0x1422744a81d)) (.fork (leaf 0x1c61ac32863) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,(up h 52 [56, 60, 20] (by decide))⟩,⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 82 [81, 86, 18] (by decide))⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,(up h 62 [54, 46, 126] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,(low h 56 [55, 54, 64, 40, 24, 120] (by decide))⟩,⟨(bitC h 30 0 0 (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,(up h 54 [50, 62, 22] (by decide))⟩,⟨(up h 29 [25, 21, 13] (by decide)),(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 37 (by decide))⟩,(up h 68 [67, 76, 100] (by decide))⟩,⟨(up h 44 [48, 36, 12] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,(up h 60 [59, 58, 124] (by decide))⟩,⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 94 [96, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1c237c6e8a1)) (leaf 0xea19431825)) (.fork (leaf 0xe20c414811) (leaf 0x1822844c891))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1fa3ec7a8ed)) (leaf 0xfe1f43d86b)) (.fork (leaf 0xbe1442780f) (leaf 0x1171bf)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3b4668ad)) (leaf 0xfe1c43784f)) (.fork (leaf 0x820fc1d82f) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x5209404805)) (leaf 0x1a625c4a893)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23a4738c9)) (leaf 0xde1ac3184b)) (.fork (leaf 0xee0dc19817) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023fc7c8e1)) (leaf 0x1fe1fc3b85f)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ca33462885)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1fe3dc5b877)) (leaf 0xfa1d42a835)) (.fork (leaf 0xaa13424845) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xe21b42884d)) (leaf 0x1422644b889)) (.fork (leaf 0x1c21842f85d) (leaf 0x1f236464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,(up h 50 [49, 58, 18] (by decide))⟩,⟨(up h 24 [20, 8, 56] (by decide)),(up h 80 [76, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,(up h 61 [62, 63, 53] (by decide))⟩,⟨(up h 39 [40, 47, 7] (by decide)),(bitC h 30 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,(up h 55 [56, 63, 39] (by decide))⟩,⟨(up h 31 [32, 29, 23] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,(up h 73 [74, 75, 105] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,(up h 53 [55, 49, 37] (by decide))⟩,⟨(up h 27 [25, 11, 59] (by decide)),(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,(up h 63 [59, 47, 127] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,(up h 58 [62, 42, 26] (by decide))⟩,⟨(up h 34 [36, 38, 42] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨(up h 48 [47, 46, 112] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1d639471863)) (leaf 0xe21a432829)) (.fork (leaf 0xea0d412815) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe3ec7b8df)) (leaf 0x1fa1f43d875)) (.fork (leaf 0xe218428849) (leaf 0x1822c450841)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1fa3e47a8d5)) (leaf 0x1e21c434851)) (.fork (leaf 0xfe0fc1b82f) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xc21741081d)) (leaf 0x16a2644a885)) (.fork (leaf 0xc217c2d84f) (leaf 0x1f23846c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1f63ac718ab)) (leaf 0xe21b42682d)) (.fork (leaf 0x7e0ec1581b) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x60040)) (leaf 0x3104a08c11021441004)) (.fork (leaf 0x1b21842c855) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x4007c8f61e83a06c078)) (leaf 0x2ec3d83f0770e41982b036)) (.fork (leaf 0x107145) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1822f45089d)) (leaf 0x10f19b)) (.fork (leaf 0x380400610bc1702c020) (leaf 0x1fa3846e8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,(up h 52 [50, 56, 20] (by decide))⟩,⟨(up h 26 [18, 10, 58] (by decide)),(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,(up h 62 [61, 58, 126] (by decide))⟩,⟨(up h 40 [36, 48, 56] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,(up h 56 [52, 40, 120] (by decide))⟩,⟨(up h 31 [27, 23, 63] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,(up h 54 [56, 38, 22] (by decide))⟩,⟨(up h 29 [31, 21, 13] (by decide)),(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(filled h 31 (by decide))⟩,(low h 66 [65, 68, 70, 74, 98, 2] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,(low h 59 [57, 63, 51, 43, 27, 123] (by decide))⟩,⟨(bitC h 33 0 3 (by decide)),(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩,(bitC h 12 1 1 (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1c2364688a1)) (leaf 0xf21c434867)) (.fork (leaf 0x760d419813) (leaf 0x1c629c528a3))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fa3d46e8bd)) (leaf 0xfe1ec2d83b)) (.fork (leaf 0xe21842884f) (leaf 0x1822f45c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e23bc768d1)) (leaf 0xe21bc36869)) (.fork (leaf 0xfe1041f82f) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x12223c0880f)) (leaf 0x1a62cc49883)) (.fork (leaf 0xfa1842e84d) (leaf 0x1ee3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de3b4758e3)) (leaf 0xfa1b43582d)) (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1622b45582d))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x2023f4708c1)) (leaf 0x12621c42883)) (.fork (leaf 0xc21642b849) (leaf 0x3a0680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f23d474879)) (leaf 0x1ee1fc3c877)) (.fork (leaf 0x18a19426845) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe3bc3f86f)) (leaf 0x17627c4e89b)) (.fork (leaf 0x1c21842e851) (leaf 0x1f636c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,(up h 52 [51, 56, 60] (by decide))⟩,⟨(up h 25 [26, 29, 9] (by decide)),(up h 81 [82, 83, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 126 [122, 110, 94] (by decide))⟩,(up h 61 [63, 45, 29] (by decide))⟩,⟨(up h 40 [39, 48, 56] (by decide)),(up h 96 [94, 92, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,(up h 56 [55, 54, 52] (by decide))⟩,⟨(up h 31 [32, 23, 63] (by decide)),(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,(up h 54 [53, 62, 22] (by decide))⟩,⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 86 [85, 88, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,(up h 65 [66, 67, 73] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,(up h 59 [60, 63, 123] (by decide))⟩,⟨(up h 34 [38, 50, 98] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [55, 63, 119, 127] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨(up h 48 [46, 40, 112] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d239c718a7)) (leaf 0x1d21c434829)) (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x4007f8fa1dc3785f07e)) (leaf 0xfe1ec3b83f)) (.fork (leaf 0x1a615c29813) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe3e47b8d7)) (leaf 0x2003886e0d81a028030)) (.fork (leaf 0x18210418821) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x16a2cc1a833)) (leaf 0x16e27c4c897)) (.fork (leaf 0xfe1842f81f) (leaf 0x1b235464899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1fa3c4768cd)) (leaf 0xfe1c43786b)) (.fork (leaf 0xf60ec1581b) (leaf 0x1e230458831))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x7f07e)) (leaf 0x19226444809)) (.fork (leaf 0x1b216424819) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fa3ec5d87b)) (leaf 0x1f21e43a859)) (.fork (leaf 0xa21342580d) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fa3ec5e8bb)) (leaf 0x13a2544681d)) (.fork (leaf 0x1c61ac31823) (leaf 0x1fa3746685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,(up h 52 [56, 20, 116] (by decide))⟩,⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,(up h 63 [61, 59, 31] (by decide))⟩,⟨(up h 41 [43, 9, 105] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,(low h 56 [55, 54, 52, 64, 40, 24] (by decide))⟩,⟨(up h 32 [24, 16, 96] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨(up h 47 [48, 63, 15] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,(up h 55 [56, 53, 63] (by decide))⟩,⟨(up h 29 [21, 13, 61] (by decide)),(up h 88 [96, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(filled h 62 (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,(up h 60 [58, 44, 124] (by decide))⟩,⟨(up h 38 [37, 40, 6] (by decide)),(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fe37c6b85f)) (leaf 0xda19431825)) (.fork (.fork (leaf 0x820c414811) (leaf 0x2023fc7c8f7)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x110a1f)) (leaf 0x3e0400790ec1d034058)) (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fe2fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1fa3b47286d)) (leaf 0xe21bc3382f)) (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x790ea1cc390610a2)) (leaf 0x15e23c4380f)) (.fork (leaf 0xb614c2581b) (leaf 0x1e2384688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1f23c4748e7)) (leaf 0xda1ac3182b)) (.fork (leaf 0xee0dc19827) (leaf 0x16e29c51827))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023fc7e8f1)) (leaf 0xfe1dc3783f)) (.fork (leaf 0xea15429845) (leaf 0x19231442845)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1f23dc5b877)) (leaf 0x1ea1e43a835)) (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23045c899))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0xe21a428849)) (leaf 0x10d197)) (.fork (leaf 0xc217c2e859) (leaf 0x1c23644c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,(up h 50 [49, 54, 18] (by decide))⟩,⟨⟨(up h 24 [20, 32, 8] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(conC h 7 (by decide))⟩,(low h 60 [59, 58, 64, 52, 44, 124] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 118 [114, 126, 54] (by decide))⟩,(up h 55 [56, 51, 23] (by decide))⟩,⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,(up h 71 [67, 87, 7] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,(up h 53 [54, 49, 21] (by decide))⟩,⟨(up h 27 [25, 19, 59] (by decide)),(up h 83 [81, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,(up h 63 [59, 55, 31] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,(up h 58 [60, 26, 122] (by decide))⟩,⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,(bitC h 10 1 0 (by decide))⟩,⟨(up h 48 [47, 46, 44] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x400708de1b8360680a0)) (leaf 0xf21c434865)) (.fork (leaf 0x16a0d419815) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x4007e8fa1e83b06e07c)) (leaf 0x10c17b)) (.fork (leaf 0xe214426811) (leaf 0x1822e458841)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x400788ee1d83a0680b0)) (leaf 0x1e21c436869)) (.fork (leaf 0xfe0fc1d82f) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x420740c815)) (leaf 0x13a2644a885)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de3ac718ab)) (leaf 0xfa1c43682d)) (.fork (leaf 0x7e0ec1982b) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x5b036)) (leaf 0x3105209411821441004)) (.fork (leaf 0xf21842c855) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x4007c8f61e83605c078)) (leaf 0xfe1dc2b837)) (.fork (leaf 0x102145) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1822e450899)) (leaf 0x1b62ec4d81b)) (.fork (leaf 0x380400610bc16028020) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,(up h 52 [50, 56, 60] (by decide))⟩,⟨(up h 26 [25, 10, 90] (by decide)),(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,(bitC h 60 0 5 (by decide))⟩,⟨(up h 40 [38, 56, 8] (by decide)),(up h 96 [92, 88, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,(up h 56 [54, 52, 120] (by decide))⟩,⟨(up h 31 [29, 23, 63] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,(up h 54 [56, 62, 22] (by decide))⟩,⟨(up h 29 [31, 25, 21] (by decide)),(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(filled h 26 (by decide))⟩,(low h 66 [65, 70, 74, 82, 98, 2] (by decide))⟩,⟨(up h 44 [42, 48, 60] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,(up h 59 [63, 43, 27] (by decide))⟩,⟨(bitC h 33 0 0 (by decide)),(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11406805) (leaf 0x1c237468861)) (leaf 0xde19c31827)) (.fork (leaf 0x1660dc1a833) (leaf 0x1101a1))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3d4768bd)) (leaf 0xfa1ec2d83b)) (.fork (leaf 0xc214427849) (leaf 0x1822fc5c841)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fe3bc7386f)) (leaf 0x108a0f)) (.fork (leaf 0xfe1041f837) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xd212414809)) (leaf 0x1a626c49883)) (.fork (leaf 0xc21742a84d) (leaf 0x1be3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1f23c474869)) (leaf 0xe21b43584d)) (.fork (leaf 0xee0dc13817) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x2023f47c8c1)) (leaf 0x3f84007f0f41d83703e)) (.fork (leaf 0xbe15c29817) (leaf 0x3a06c0d019231044048)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1f23dc6c8b9)) (leaf 0xfe1e43b857)) (.fork (leaf 0xaa13422805) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce38c33863)) (leaf 0x1b22844c819)) (.fork (leaf 0xc21742c851) (leaf 0x1f637c6d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 34, 66] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,(up h 51 [49, 55, 19] (by decide))⟩,⟨(up h 25 [26, 27, 89] (by decide)),(bitC h 15 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 126 [122, 118, 94] (by decide))⟩,(up h 61 [62, 45, 29] (by decide))⟩,⟨(up h 40 [39, 36, 48] (by decide)),(up h 96 [95, 92, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,(conC h 3 (by decide))⟩,⟨(up h 31 [32, 27, 63] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,(up h 54 [53, 56, 38] (by decide))⟩,⟨(up h 27 [19, 11, 59] (by decide)),(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,(low h 63 [64, 61, 59, 55, 31, 127] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,(up h 59 [60, 63, 43] (by decide))⟩,⟨(up h 34 [38, 42, 2] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨(up h 48 [46, 44, 40] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1de3a4738e3)) (leaf 0xe21a424829)) (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x16a2b452885))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1fe3dc5f87f)) (leaf 0xfe1ec3b86f)) (.fork (leaf 0x1a615429813) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3d46a8b5)) (leaf 0x3c0400710dc1b034030)) (.fork (leaf 0x1821041f831) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1762ac1d82b)) (leaf 0x1aa2d44a885)) (.fork (leaf 0xfe1842f84f) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e23b4728cd)) (leaf 0xfa1b42682d)) (.fork (leaf 0xf60ec1981b) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xf3)) (leaf 0x13222442809)) (.fork (leaf 0x1b21842c819) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3ec758bb)) (leaf 0xf21d434859)) (.fork (leaf 0xb613c2684b) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x2023e4608b9)) (leaf 0x17a2844e81d)) (.fork (leaf 0x1c61ac33863) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,(up h 52 [56, 36, 20] (by decide))⟩,⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 82 [86, 90, 66] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,(up h 63 [61, 59, 55] (by decide))⟩,⟨(up h 41 [42, 9, 105] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,(low h 56 [55, 54, 52, 64, 24, 120] (by decide))⟩,⟨(up h 32 [31, 24, 96] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(cycle h [21, 29, 85, 93] (by decide))⟩,(up h 74 [66, 90, 106] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,(up h 54 [62, 38, 22] (by decide))⟩,⟨(up h 29 [25, 13, 61] (by decide)),(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(forced h 56 1 (by decide))⟩,(up h 68 [66, 76, 4] (by decide))⟩,⟨(up h 44 [48, 12, 108] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,(up h 60 [58, 52, 44] (by decide))⟩,⟨(up h 37 [38, 39, 45] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1c237c68861)) (leaf 0xde1a433863)) (.fork (leaf 0x1621c420831) (leaf 0x1822844c821))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1fa3ec7687d)) (leaf 0xfe1f43d83b)) (.fork (leaf 0xde17c2780f) (leaf 0x1822fc5e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1fa3b45686d)) (leaf 0x1de1fc3886f)) (.fork (leaf 0xfe1041f83b) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3a05406805)) (leaf 0x1a625449883)) (.fork (leaf 0xfa1842e85b) (leaf 0x1b235469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1e23a4728c9)) (leaf 0xf61ac3182b)) (.fork (leaf 0xee0fc1b827) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x2023fc788c1)) (leaf 0x1fe1fc3785f)) (.fork (leaf 0xee1642b853) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1f23dc7a8b9)) (leaf 0xea1942a835)) (.fork (leaf 0x9a12422805) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ae34c2b853)) (leaf 0x1b22644b819)) (.fork (leaf 0xc217c2c821) (leaf 0x1be3746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,(up h 51 [52, 49, 55] (by decide))⟩,⟨(up h 24 [32, 56, 88] (by decide)),(up h 80 [76, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,(up h 61 [62, 63, 29] (by decide))⟩,⟨(up h 39 [47, 55, 7] (by decide)),(up h 96 [95, 94, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,(up h 55 [56, 63, 119] (by decide))⟩,⟨(up h 31 [32, 29, 63] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,(up h 53 [49, 61, 21] (by decide))⟩,⟨(up h 27 [31, 19, 59] (by decide)),(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,(up h 63 [55, 47, 127] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,(up h 58 [50, 42, 26] (by decide))⟩,⟨(up h 34 [36, 38, 2] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,(up h 76 [75, 108, 12] (by decide))⟩,⟨(up h 48 [47, 44, 16] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1ce38c51863)) (leaf 0xd219424829)) (.fork (leaf 0x16a1d41a825) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1fe3ec7b87f)) (leaf 0x1fa1f43a86d)) (.fork (leaf 0xe218428811) (leaf 0x400608be1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1fa3e47a875)) (leaf 0x3c0400710d81a028030)) (.fork (leaf 0x17e1fc1f837) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c628c31823)) (leaf 0x1aa2d44c895)) (.fork (leaf 0x1be1842f85b) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1fa3b4758cd)) (leaf 0x1da1c43682d)) (.fork (leaf 0xf60fc1d81b) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xc3)) (leaf 0x18e23c44887)) (.fork (leaf 0xf21642a819) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fe3f47d8eb)) (leaf 0x108177)) (.fork (leaf 0x19216424809) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1fa3b45e8ad)) (leaf 0x13a26c4a81d)) (.fork (leaf 0x2003085e0b816028020) (leaf 0x1fa3846e89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,(up h 52 [50, 36, 20] (by decide))⟩,⟨(up h 26 [18, 58, 90] (by decide)),(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,(up h 62 [58, 54, 126] (by decide))⟩,⟨(up h 40 [48, 56, 8] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,(low h 56 [54, 52, 64, 40, 24, 120] (by decide))⟩,⟨(up h 31 [27, 63, 95] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨(up h 47 [48, 45, 111] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,(up h 54 [56, 22, 118] (by decide))⟩,⟨(up h 29 [31, 13, 61] (by decide)),(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(forced h 32 1 (by decide))⟩,(up h 67 [68, 71, 99] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,(bitC h 58 0 3 (by decide))⟩,⟨(up h 36 [44, 4, 100] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1c236450861)) (leaf 0xe21a433829)) (.fork (leaf 0x6a0cc11813) (leaf 0x1c62cc528a3))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3f47d0f41d83705e07c)) (leaf 0x2f43e83f07b0e41a82d03a)) (.fork (leaf 0xe214426849) (leaf 0x1822f45c841)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23bc68871)) (leaf 0xe21bc34851)) (.fork (leaf 0x17e1fc2083f) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x15e23c1780f)) (leaf 0x16a2644a893)) (.fork (leaf 0x1ba1842e84d) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3ac718cb)) (leaf 0xfa1c436865)) (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da2b45582d))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x2023e4708c1)) (leaf 0x12622c42883)) (.fork (leaf 0xc21642b819) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23645c879)) (leaf 0xf21dc33837)) (.fork (leaf 0xca15422805) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x19231444885)) (leaf 0x1762744d88b)) (.fork (leaf 0x1c21842c851) (leaf 0x1f636c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,(up h 52 [51, 56, 20] (by decide))⟩,⟨(up h 25 [26, 17, 9] (by decide)),(up h 81 [82, 89, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,(low h 61 [63, 57, 53, 45, 29, 125] (by decide))⟩,⟨(up h 40 [38, 36, 56] (by decide)),(up h 96 [94, 92, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,(up h 56 [55, 52, 40] (by decide))⟩,⟨(up h 31 [32, 63, 95] (by decide)),(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨(up h 46 [48, 38, 110] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,(up h 54 [56, 50, 62] (by decide))⟩,⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 86 [85, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,(up h 65 [66, 69, 73] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,(up h 59 [60, 51, 27] (by decide))⟩,⟨(up h 34 [42, 50, 2] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨(up h 48 [44, 40, 112] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1de39c718c7)) (leaf 0x1d21e434829)) (.fork (leaf 0x7e0dc19827) (leaf 0x15a29442825))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x4007f8fa1ec3b85f07e)) (leaf 0xfe1ec3785f)) (.fork (leaf 0xb215429845) (leaf 0x19a32462885)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe3e47b877)) (leaf 0xfa1e43a855)) (.fork (leaf 0x3004004107c0e018020) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xfe1dc1f837)) (leaf 0x1ae2dc4c897)) (.fork (leaf 0x1be1842f81f) (leaf 0x1f23846c8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1fa3c47686d)) (leaf 0xe21bc3582f)) (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1131b1))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x670ae13c24045086)) (leaf 0x15a27446885)) (.fork (leaf 0xba16c2981b) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe3ec5d87b)) (leaf 0x3e0400790e81a02c038)) (.fork (leaf 0x19a1442680d) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1a2334648c5)) (leaf 0x1ba2744681d)) (.fork (leaf 0xea1a432863) (leaf 0x1fe3846f8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,(up h 52 [60, 20, 116] (by decide))⟩,⟨(up h 27 [25, 31, 19] (by decide)),(up h 82 [86, 66, 18] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,(up h 63 [61, 55, 47] (by decide))⟩,⟨(up h 42 [41, 44, 34] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,(up h 58 [60, 62, 42] (by decide))⟩,⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨(up h 47 [48, 15, 111] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,(up h 55 [56, 53, 23] (by decide))⟩,⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(bitC h 23 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,(up h 70 [66, 78, 86] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,(low h 60 [58, 64, 52, 44, 28, 124] (by decide))⟩,⟨(up h 38 [40, 6, 102] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1fe37c6d85f)) (leaf 0xea1b432863)) (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023e4788e9)) (leaf 0x1822844f899))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x10ea1b)) (leaf 0x3e0400790ec1d034038)) (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3045f83f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3b4728ad)) (leaf 0xe21bc3384f)) (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3906a0cc19021022)) (leaf 0x19a2b44e88d)) (.fork (leaf 0xbe16c2981b) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1ee39c718a7)) (leaf 0xf61b435863)) (.fork (leaf 0x6e0cc13817) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023fc7e8f9)) (leaf 0xfe1dc3785f)) (.fork (leaf 0xea1742a853) (leaf 0x1ca32462885)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23dc6b8b7)) (leaf 0xf21d42a835)) (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xc216428849)) (leaf 0x32c3584f09812e24843016)) (.fork (leaf 0x10aa13) (leaf 0x1f23846c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,(up h 50 [49, 54, 58] (by decide))⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(conC h 6 (by decide))⟩,(low h 60 [59, 58, 64, 52, 28, 124] (by decide))⟩,⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 95 [96, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,(up h 55 [56, 51, 39] (by decide))⟩,⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,(up h 53 [54, 49, 61] (by decide))⟩,⟨(up h 27 [25, 19, 11] (by decide)),(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 128 [127, 126, 124] (by decide))⟩,(up h 63 [59, 55, 47] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,(up h 58 [60, 42, 26] (by decide))⟩,⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,(low h 75 [76, 73, 79, 67, 107, 11] (by decide))⟩,⟨(conC h 4 (by decide)),(up h 108 [112, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x20238450861)) (leaf 0xd219c24829)) (.fork (leaf 0xea0d419815) (leaf 0x1c62cc538a3))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x4007e8fa1e83b05e07c)) (leaf 0x10817b)) (.fork (leaf 0x1a21842884d) (leaf 0x1822e4588a1)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e23a458871)) (leaf 0xe21b434851)) (.fork (leaf 0x17e0fc1d837) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1a624c29813)) (leaf 0x16a25449885)) (.fork (leaf 0xba1542681d) (leaf 0x1ee35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de3ac718cb)) (leaf 0xfa1c43684d)) (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x54028)) (leaf 0x3105209411822042804)) (.fork (leaf 0xc21642a849) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x3e47b0f41d03605c078)) (leaf 0xfe1dc33837)) (.fork (leaf 0x2883103205409812022842) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1722dc4c897)) (leaf 0x1b62ec4d88b)) (.fork (leaf 0x380400610b816028020) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,(up h 52 [51, 36, 20] (by decide))⟩,⟨(up h 26 [25, 10, 58] (by decide)),(up h 81 [83, 89, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,(bitC h 60 0 3 (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(up h 96 [92, 88, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,(up h 56 [54, 52, 40] (by decide))⟩,⟨(up h 31 [29, 27, 95] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,(up h 74 [73, 66, 90] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,(up h 54 [56, 62, 38] (by decide))⟩,⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(filled h 19 (by decide))⟩,(low h 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,(up h 59 [63, 51, 27] (by decide))⟩,⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03404805) (leaf 0x1c2374688a1)) (leaf 0xee1bc33863)) (.fork (leaf 0x6e0d419813) (leaf 0x10e1a1))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3d4768dd)) (leaf 0xfa1ec3583b)) (.fork (leaf 0xe21442784d) (leaf 0x1822fc5c8a1)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1fe3bc7586f)) (leaf 0x10416f)) (.fork (leaf 0x820fc1b81f) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xb21240c809)) (leaf 0x1a625c49883)) (.fork (leaf 0xfa1742d81d) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1f23c4748c9)) (leaf 0xfa1c43686b)) (.fork (leaf 0x16e0fc1b817) (leaf 0x1622b4558a5))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x2023f47c8e1)) (leaf 0x3f84007f0f41d82f03e)) (.fork (leaf 0xee17c2b853) (leaf 0x1b232462849)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1f23dc74879)) (leaf 0xfe1e43b867)) (.fork (leaf 0x18a12422805) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ca38c32863)) (leaf 0x1b22844c889)) (.fork (leaf 0x1c21842f851) (leaf 0x1ba36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 66] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,(up h 51 [49, 55, 59] (by decide))⟩,⟨(up h 25 [26, 27, 9] (by decide)),(bitC h 15 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,(up h 61 [62, 53, 29] (by decide))⟩,⟨(up h 40 [39, 38, 56] (by decide)),(up h 96 [95, 92, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,(bitC h 54 0 1 (by decide))⟩,⟨(up h 31 [32, 27, 15] (by decide)),(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,(up h 54 [53, 56, 62] (by decide))⟩,⟨(up h 27 [31, 11, 91] (by decide)),(up h 86 [85, 88, 82] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,(low h 63 [64, 61, 59, 47, 31, 127] (by decide))⟩,⟨(up h 43 [41, 47, 59] (by decide)),(up h 100 [98, 108, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,(up h 59 [60, 63, 51] (by decide))⟩,⟨(up h 34 [36, 2, 98] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨(up h 48 [47, 40, 112] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x3d0760e81ca31052064)) (leaf 0x1d21e438869)) (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x16a29451885))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1fe3ec6f8bf)) (leaf 0x2003e87a0e81b02e03c)) (.fork (leaf 0x1a616c2a853) (leaf 0x400608be1782e058040)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1fa3d4728b5)) (leaf 0x3c03886e0d81a028030)) (.fork (leaf 0x10ca17) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x15a2ac1682b)) (leaf 0x1aa2d44e895)) (.fork (leaf 0x1be1842f857) (leaf 0x1f23846c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1fa3c4768e5)) (leaf 0xda1942682d)) (.fork (leaf 0xf60ec1982b) (leaf 0x1e2304588ad))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x73)) (leaf 0x19226444885)) (.fork (leaf 0xf21842c819) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1fe3f47d87b)) (leaf 0x1f21e43b859)) (.fork (leaf 0x320340580a012423044) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f23dc5c8b7)) (leaf 0x1422744681d)) (.fork (leaf 0x1c619431823) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,(up h 52 [56, 60, 116] (by decide))⟩,⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 82 [81, 90, 66] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,(low h 62 [61, 64, 58, 54, 46, 30] (by decide))⟩,⟨(up h 41 [42, 45, 105] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,(low h 56 [55, 54, 52, 40, 24, 120] (by decide))⟩,⟨(conC h 5 (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨(up h 47 [48, 43, 111] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,(up h 54 [50, 38, 22] (by decide))⟩,⟨(up h 29 [25, 21, 61] (by decide)),(up h 88 [86, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(forced h 56 0 (by decide))⟩,(up h 68 [66, 76, 100] (by decide))⟩,⟨(up h 44 [48, 60, 12] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,(up h 60 [59, 44, 124] (by decide))⟩,⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1c237c6e861)) (leaf 0x3903a06c0d019422024)) (.fork (leaf 0x1621c418829) (leaf 0x1c230450899))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1fa3ec768dd)) (leaf 0xfe1f43d85b)) (.fork (leaf 0xde1442780f) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1fa3b46686d)) (leaf 0xfe1c43782f)) (.fork (leaf 0x820fc1d81f) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x9211404805)) (leaf 0x1a626c4a893)) (.fork (leaf 0xc21742d84d) (leaf 0x1ba3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f23c4748e5)) (leaf 0xde1ac3182b)) (.fork (leaf 0x7e0dc13817) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x2023fc7c8c1)) (leaf 0xfe1bc2f83f)) (.fork (leaf 0xbe1642b853) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1f23dc7a8d9)) (leaf 0x1ea1f43a835)) (.fork (leaf 0xca13424845) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1aa34c2a853)) (leaf 0x1b22844c897)) (.fork (leaf 0xc217c2c851) (leaf 0x1f23644c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,(low h 50 [52, 54, 58, 34, 18, 114] (by decide))⟩,⟨(up h 24 [20, 56, 88] (by decide)),(up h 80 [76, 96, 112] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,(up h 61 [62, 63, 45] (by decide))⟩,⟨(up h 39 [40, 55, 7] (by decide)),(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,(up h 55 [56, 63, 23] (by decide))⟩,⟨(up h 31 [32, 29, 15] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,(up h 53 [55, 49, 21] (by decide))⟩,⟨(up h 27 [31, 19, 11] (by decide)),(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,(up h 63 [55, 47, 31] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,(up h 58 [62, 26, 122] (by decide))⟩,⟨(up h 34 [36, 38, 50] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,(up h 76 [75, 80, 108] (by decide))⟩,⟨(up h 48 [47, 44, 40] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1d639c71863)) (leaf 0xf21a432829)) (.fork (leaf 0x16a0d412815) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1fe3ec7b8bf)) (leaf 0xfa1d43685d)) (.fork (leaf 0xc214424811) (leaf 0x400608bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fa3e47a8b5)) (leaf 0x1e21c428831)) (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c228430821)) (leaf 0x1aa2644a885)) (.fork (leaf 0xfe1842f85b) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1d638c658ab)) (leaf 0x1da1c43684d)) (.fork (leaf 0xf60fc1d82b) (leaf 0x17e2bc5588f))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x43)) (leaf 0x2904a08c11021441004)) (.fork (leaf 0xb215424819) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x4007c8f61e83a06c0b8)) (leaf 0x106a0b)) (.fork (leaf 0x109145) (leaf 0x1fa3045e8b5))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1822f4588ad)) (leaf 0x1422744d81d)) (.fork (leaf 0x380400610bc1702c050) (leaf 0x1fa3846e8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,(up h 52 [50, 60, 20] (by decide))⟩,⟨(up h 26 [18, 10, 90] (by decide)),(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,(up h 62 [58, 54, 46] (by decide))⟩,⟨(up h 40 [36, 48, 8] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,(up h 56 [40, 24, 120] (by decide))⟩,⟨(up h 31 [27, 15, 63] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩,(up h 74 [76, 66, 106] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,(up h 54 [56, 38, 118] (by decide))⟩,⟨(up h 29 [31, 21, 61] (by decide)),(up h 87 [85, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(forced h 32 0 (by decide))⟩,(low h 66 [65, 68, 70, 74, 82, 2] (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,(conC h 2 (by decide))⟩,⟨(bitC h 33 0 4 (by decide)),(up h 94 [96, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1c236468861)) (leaf 0xe21a433849)) (.fork (leaf 0x1660ec1a833) (leaf 0x1c62ac528a3))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x4007e8f41d83705e07c)) (leaf 0x1f61fc3d83b)) (.fork (leaf 0xc214426849) (leaf 0x1822f45c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1e23bc748d1)) (leaf 0xe21bc36851)) (.fork (leaf 0xfe1041f81f) (leaf 0x1ea2f45a895))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x13e23c0f80f)) (leaf 0x13225449885)) (.fork (leaf 0xc21742681d) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f63b4758e3)) (leaf 0xda1ac2682d)) (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x2023e4788c1)) (leaf 0x14621c42883)) (.fork (leaf 0xf21842c857) (leaf 0x360680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23a45c879)) (leaf 0xf21dc33857)) (.fork (leaf 0x18a13422805) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x13225444885)) (leaf 0x1762744d893)) (.fork (leaf 0xc216428821) (leaf 0x1b634c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,(up h 52 [51, 56, 36] (by decide))⟩,⟨(up h 25 [26, 29, 89] (by decide)),(up h 81 [82, 85, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,(up h 61 [63, 29, 125] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(up h 96 [94, 92, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,(up h 56 [55, 54, 40] (by decide))⟩,⟨(up h 31 [32, 15, 63] (by decide)),(up h 90 [94, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,(up h 74 [73, 76, 66] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,(up h 54 [53, 38, 22] (by decide))⟩,⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,(up h 65 [66, 67, 81] (by decide))⟩,⟨(up h 44 [43, 48, 60] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 124 [116, 92, 60] (by decide))⟩,(up h 59 [60, 51, 43] (by decide))⟩,⟨(up h 34 [38, 2, 98] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨(up h 48 [44, 40, 16] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1ee3bc738e3)) (leaf 0xf21a424829)) (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ca2b452885))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x4007f8fa1ec3785f07e)) (leaf 0x1fe1fc3d877)) (.fork (leaf 0x1a616c29813) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1fe3e47b8b7)) (leaf 0xfa1e43a865)) (.fork (leaf 0x300400410780e018020) (leaf 0x1f23045c8b7))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0x7e0ec1b833)) (leaf 0x16e2644b887)) (.fork (leaf 0x1be1fc3085f) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3c4768ad)) (leaf 0xe21bc3584f)) (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3603c0588ae1582a048030))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x2702e03c04005006)) (leaf 0x19626c4788b)) (.fork (leaf 0xbe1742d853) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3ec758bb)) (leaf 0x1f21e434859)) (.fork (leaf 0xa21342280d) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023f4608bd)) (leaf 0x1ba2744a81d)) (.fork (leaf 0xda1a432863) (leaf 0x1fe3846f8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,(up h 52 [60, 36, 20] (by decide))⟩,⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 82 [86, 66, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,(up h 63 [61, 59, 127] (by decide))⟩,⟨(up h 41 [45, 9, 105] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,(up h 58 [60, 62, 50] (by decide))⟩,⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(up h 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,(up h 75 [76, 67, 91] (by decide))⟩,⟨(up h 47 [48, 63, 111] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,(up h 55 [56, 53, 39] (by decide))⟩,⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,(up h 69 [71, 77, 101] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,(up h 60 [52, 44, 124] (by decide))⟩,⟨(up h 38 [40, 34, 6] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [94, 96, 126, 128] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fe37c6785f)) (leaf 0xea19431845)) (.fork (leaf 0xe210418829) (leaf 0x1c23045089d))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1181fb)) (leaf 0x2003c8760e81a02c038)) (.fork (leaf 0xa213c2580f) (leaf 0x37c3f85f8ba16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1da394668ad)) (leaf 0x1de1c437867)) (.fork (leaf 0x820fc1d837) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1201c02803)) (leaf 0x1622844888f)) (.fork (leaf 0xf616c2981b) (leaf 0x1e234464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1e23a4738c9)) (leaf 0xf61bc35863)) (.fork (leaf 0x16e0dc19827) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x2023fc7e8c1)) (leaf 0xfe1dc2f83f)) (.fork (leaf 0xaa14c22815) (leaf 0x1aa33462885)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x1fe3dc6b8b7)) (leaf 0xfa1d432835)) (.fork (leaf 0x2002083e0780e018020) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xc21742884d)) (leaf 0x1422644b895)) (.fork (leaf 0xc217c2e851) (leaf 0x1f236464899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,(up h 50 [49, 58, 34] (by decide))⟩,⟨(up h 24 [20, 32, 56] (by decide)),(up h 80 [78, 96, 112] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(bitC h 60 1 5 (by decide))⟩,(low h 60 [59, 58, 64, 52, 44, 28] (by decide))⟩,⟨(up h 39 [40, 37, 7] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,(up h 55 [56, 51, 119] (by decide))⟩,⟨(up h 31 [32, 29, 27] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,(up h 72 [71, 80, 88] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,(up h 53 [55, 49, 61] (by decide))⟩,⟨(up h 27 [25, 19, 91] (by decide)),(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,(up h 63 [59, 47, 31] (by decide))⟩,⟨(up h 42 [41, 34, 10] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,(up h 58 [62, 50, 26] (by decide))⟩,⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,(up h 76 [75, 74, 80] (by decide))⟩,⟨(up h 48 [47, 46, 40] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1ce39471863)) (leaf 0xe21a432849)) (.fork (leaf 0x16a1d41a833) (leaf 0x1c62cc558a3))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x4007e8fa1e83b06e0bc)) (leaf 0xfa1ec3a86d)) (.fork (leaf 0x1a21c42884d) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1fa3e47a8e5)) (leaf 0x1e21c436851)) (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x13a26c0e81b)) (leaf 0x16a2744c895)) (.fork (leaf 0xfa1742681d) (leaf 0x1ee35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1f63ac718cb)) (leaf 0x1da1f43886d)) (.fork (leaf 0x7e0ec1981b) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x5d03a)) (leaf 0x3105208c11021441004)) (.fork (leaf 0xc21642a819) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x4007c8f61e83a05c078)) (leaf 0x1ee1fc3b837)) (.fork (leaf 0x103145) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1c236450899)) (leaf 0x3343684f09c1362484501a)) (.fork (leaf 0x380400610bc17028020) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,(up h 52 [50, 56, 36] (by decide))⟩,⟨(up h 26 [25, 58, 90] (by decide)),(up h 81 [85, 89, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,(up h 62 [61, 58, 54] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,(up h 56 [54, 40, 120] (by decide))⟩,⟨(up h 31 [29, 15, 63] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,(up h 54 [56, 62, 118] (by decide))⟩,⟨(up h 29 [31, 25, 13] (by decide)),(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(filled h 28 (by decide))⟩,(low h 66 [65, 68, 70, 82, 98, 2] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,(up h 59 [63, 27, 123] (by decide))⟩,⟨(bitC h 33 0 1 (by decide)),(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,(low h 77 [78, 79, 73, 69, 109, 13] (by decide))⟩,⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0x1c237450861)) (leaf 0xee19c31827)) (.fork (leaf 0x760d419823) (leaf 0x1141a1))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3d47687d)) (leaf 0xfe1ec3583b)) (.fork (leaf 0xe214427849) (leaf 0x1822fc588a1)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x114a27)) (leaf 0x10a16f)) (.fork (leaf 0x17e1041f837) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0xba1340e80d)) (leaf 0x1a62cc4d893)) (.fork (leaf 0xc21742a81d) (leaf 0x1b235c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1f23a464869)) (leaf 0xe21b43582d)) (.fork (leaf 0x16e1dc1b817) (leaf 0x1da2c4568ab))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x2023f4788c1)) (leaf 0x3f84007f0f41d83705e)) (.fork (leaf 0xee15c29817) (leaf 0x3a06c0d019231844048)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23dc5c879)) (leaf 0xfe1e43b837)) (.fork (leaf 0xca13422805) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d638c35863)) (leaf 0x3605c0a01322584a088)) (.fork (leaf 0x1c21842e859) (leaf 0x1be36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,(up h 51 [49, 59, 19] (by decide))⟩,⟨(up h 25 [26, 29, 17] (by decide)),(bitC h 15 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,(up h 61 [63, 53, 29] (by decide))⟩,⟨(up h 40 [39, 36, 56] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(conC h 9 (by decide))⟩,(bitC h 54 0 4 (by decide))⟩,⟨(up h 31 [32, 27, 95] (by decide)),(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,(up h 54 [53, 56, 22] (by decide))⟩,⟨(up h 27 [11, 59, 91] (by decide)),(up h 86 [85, 88, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,(low h 63 [64, 61, 59, 55, 47, 127] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,(up h 59 [60, 63, 27] (by decide))⟩,⟨(up h 34 [38, 50, 2] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨(up h 48 [46, 44, 112] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1ee3a4738e3)) (leaf 0x1d21c434849)) (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x4007f8f61dc3785f07e)) (leaf 0xfe1ec3b85f)) (.fork (leaf 0x1a616c2b853) (leaf 0x400608be1782e0580a0)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1fe3e47b8e7)) (leaf 0x3c0400710dc1b034050)) (.fork (leaf 0x1821041f821) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0xe21b41882d)) (leaf 0x16e2644b893)) (.fork (leaf 0x1be1842f84f) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1e23b4728ad)) (leaf 0x1da1f43682d)) (.fork (leaf 0x1760ec1981b) (leaf 0x1e230458891))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x7c078)) (leaf 0x19222442809)) (.fork (leaf 0xf216424819) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3ec6d8bb)) (leaf 0x1f21e43a869)) (.fork (leaf 0xb61342580b) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1822fc5e8bb)) (leaf 0x1ba2844e81d)) (.fork (leaf 0x1c619c31823) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,(up h 52 [56, 36, 116] (by decide))⟩,⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,(up h 63 [61, 59, 47] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,(low h 56 [55, 54, 52, 64, 40, 120] (by decide))⟩,⟨(up h 32 [31, 16, 96] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨(up h 47 [48, 39, 111] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,(up h 54 [62, 22, 118] (by decide))⟩,⟨(up h 29 [25, 13, 93] (by decide)),(up h 88 [96, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(filled h 59 (by decide))⟩,(up h 68 [66, 100, 4] (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,(up h 60 [58, 52, 124] (by decide))⟩,⟨(up h 37 [38, 45, 5] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1c237c50861)) (leaf 0xee1a433863)) (.fork (leaf 0x760dc1a833) (leaf 0x1c230450821))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x2023f47687d)) (leaf 0x1f61fc3e87b)) (.fork (leaf 0xa213c26849) (leaf 0x1822fc5e8a1)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe3c4778eb)) (leaf 0x1de1c43782f)) (.fork (leaf 0x17e1041f83b) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x5a09406805)) (leaf 0x1a62cc4a893)) (.fork (leaf 0xc21742d81d) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23a4728c9)) (leaf 0xd618c2582b)) (.fork (leaf 0x16e0fc1b827) (leaf 0x1762ac5182b))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x2023fc708c1)) (leaf 0x3f84007f0ec1b82f03e)) (.fork (leaf 0xb215c29817) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23dc7a879)) (leaf 0x2e83d03e0780ea1c832054)) (.fork (leaf 0xaa12422805) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b634c2d853)) (leaf 0x1b22844c895)) (.fork (leaf 0x1c21842f859) (leaf 0x1ba36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,(up h 51 [52, 49, 59] (by decide))⟩,⟨(up h 25 [26, 27, 29] (by decide)),(up h 80 [96, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,(up h 61 [62, 63, 125] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(up h 96 [95, 94, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,(up h 55 [56, 23, 119] (by decide))⟩,⟨(up h 31 [32, 29, 95] (by decide)),(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,(up h 53 [49, 37, 21] (by decide))⟩,⟨(up h 27 [31, 19, 91] (by decide)),(up h 85 [81, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,(low h 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,(low h 58 [57, 60, 62, 50, 42, 122] (by decide))⟩,⟨(up h 34 [36, 42, 2] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,(up h 76 [74, 80, 108] (by decide))⟩,⟨(up h 48 [47, 44, 112] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x1da3a4728e3)) (leaf 0xf21c434849)) (.fork (leaf 0x16a1d41a815) (leaf 0x15a29451885))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1fe3ec778df)) (leaf 0x1fa1f43a85d)) (.fork (leaf 0x1a21c430851) (leaf 0x400608be1782c050040)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1f23d4728b5)) (leaf 0x3c0400710dc1a028030)) (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x620b414825)) (leaf 0x16a2744a885)) (.fork (leaf 0xfe1842f857) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1fa3b4758ad)) (leaf 0xfa1b43284d)) (.fork (leaf 0x1760fc1d81b) (leaf 0x1e2304588af))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x64048)) (leaf 0x18e23c43883)) (.fork (leaf 0xf21842c849) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fe3f47d8db)) (leaf 0xf21dc3a859)) (.fork (leaf 0x320340580a012422008) (leaf 0x1fa3045e8ad))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1fa3d45e8b5)) (leaf 0x1ba2744d81d)) (.fork (leaf 0x1c619c32863) (leaf 0x1fa3846e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,(up h 52 [56, 60, 36] (by decide))⟩,⟨(up h 26 [10, 58, 90] (by decide)),(up h 82 [81, 86, 66] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,(up h 62 [58, 46, 126] (by decide))⟩,⟨(up h 40 [48, 56, 104] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,(low h 56 [55, 52, 64, 40, 24, 120] (by decide))⟩,⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,(up h 54 [50, 62, 38] (by decide))⟩,⟨(up h 29 [31, 13, 93] (by decide)),(up h 88 [87, 96, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 35 (by decide))⟩,(up h 67 [65, 71, 99] (by decide))⟩,⟨(up h 44 [48, 36, 60] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,(up h 60 [59, 58, 44] (by decide))⟩,⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 94 [96, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(up h 110 [112, 126, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x20238468861)) (leaf 0xf21a433849)) (.fork (leaf 0x1660ec1b833) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x4007e8fa1d83705e07c)) (leaf 0x102a03)) (.fork (leaf 0xe21842884d) (leaf 0x1822f4588a1)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1e23b4748b1)) (leaf 0xe21bc28831)) (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3a06c0a813)) (leaf 0x13a25449885)) (.fork (leaf 0xfa1842e81d) (leaf 0x1ee37c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x1da3ac718ab)) (leaf 0xe21b43284d)) (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da2c4568a5))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023c4708c1)) (leaf 0x14622c42883)) (.fork (leaf 0xb215c24819) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x4007c8f41d03605c078)) (leaf 0xf21dc2b837)) (.fork (leaf 0x2883103205409011421004) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x19a31446885)) (leaf 0x1b62ec4e89b)) (.fork (leaf 0x1c21842c821) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,(up h 52 [51, 60, 36] (by decide))⟩,⟨(up h 25 [27, 29, 89] (by decide)),(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,(conC h 0 (by decide))⟩,⟨(up h 40 [38, 48, 56] (by decide)),(up h 96 [94, 88, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,(up h 56 [55, 40, 24] (by decide))⟩,⟨(up h 31 [29, 27, 23] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,(up h 54 [56, 50, 38] (by decide))⟩,⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 86 [88, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,(up h 65 [66, 69, 81] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,(up h 59 [60, 43, 27] (by decide))⟩,⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨(up h 48 [44, 16, 112] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1de39c718a7)) (leaf 0x1d21a424829)) (.fork (leaf 0x7e0dc19817) (leaf 0x1ca2d452885))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x4007f8fa1ec3b86f07e)) (leaf 0xfe1ec3783f)) (.fork (leaf 0xea1642a853) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1f23dc738d7)) (leaf 0xfa1e43a835)) (.fork (leaf 0x3004004107c0f018020) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xfe1ec1f83b)) (leaf 0x16e25c49817)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x1c236464899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e23b4668ad)) (leaf 0x1de1c43786b)) (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3905a0ac15021012)) (leaf 0x19a27446885)) (.fork (leaf 0xbe16c2984b) (leaf 0x1e2384688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f63ac6d8bb)) (leaf 0x3e0400790ec1a02c038)) (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a46c8c9)) (leaf 0x3705e0a013a2684a08c)) (.fork (leaf 0xd219431845) (leaf 0x1fe3846f8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,(up h 52 [36, 20, 116] (by decide))⟩,⟨(up h 27 [25, 31, 11] (by decide)),(up h 82 [90, 66, 114] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,(up h 63 [61, 55, 31] (by decide))⟩,⟨(up h 42 [41, 44, 58] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,(up h 58 [60, 62, 26] (by decide))⟩,⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,(up h 55 [56, 53, 119] (by decide))⟩,⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,(up h 70 [66, 78, 102] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,(low h 60 [59, 64, 52, 44, 28, 124] (by decide))⟩,⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30be375811d057530b64e4845f172212ba615c891112a10c4610c4b5139212ba614c94312ca22ec61486b10d022dd44488895086212d44458465184130a64b288bb16aa2dd460b8431029a0662613cae30d461bac08e82ba984b2b8c5b84b5b92f2250c4b288bb11da24f44478b5b112610c425a84651841308e4b286b10d561a0c5928b7098432fcc3758c1f824a0aea60cc20712c530564bc89431156259445d88e511ce305460c820712c530664bc894312ca22ec49e8c1912c530763fd8b70983327fc4b780371831306e19484ae983327fc4b7843f1696259445d8193182e2dd44478893065212ba60bc9650d0219143584c1592ca22ec455894311ca239c4ff896f11de304c1bc8963087e00dc09689630192081c4b1822b0321304e4b287bb0f5a30465b886830b6e1aba607cb710ff63036477893a98171b0435b8969050e2592604c28705462ec2603c465180b07f42564c0392d2081c09682ba980315a44b04bff918a22f44b284e712f12ff63bc897097f71b044b1814d17f3021c1184bf78862258a5fac6370c5a2dd25f9c8ab12452fc6018808d01912fbe25f84c512452fb61cd83e697d705940ea4be98c0e015404280f497cf143c47e897897cb076c5f1c1a5035a2dca5f0c96711ee17943694bdf8f861f043de80c917bb00dc4b74bdb8fde1fac07c8bd980b225c25ebc55512f12f5632881a916ea2e245b94bd386ca0d6c5b74bd18aa625e25e7c96902421caa5e6c12502522f2e3958968979304944b44bc792ee239450188e2978b0bcc4b74bc392ea24025e0c9730a392efe4b984e8977b25ac1714bbb92d60b825dcc96b05bd2ede58b87df16e12ed64b08019130e006a5d9c49b0a860faa5d8c73312d12ebe00e8960975b09844b24bab8652119410084ac975325dc36088ab11cd2e9e0cd8962974b25cc4bb88ad099d2e8e4bb86c3174322ac46f4b9f92ee1af45cec8bb11c12e6e1f18a8507cd2e66055808706c2033a5cbc7ed0de6246a5cac8ab115a08d25c9c8f1123d2e4623f848716e52e3e0438234971b02b4057896516de17045c08b70971700244eb800a971300244ea800a970f00244e9800a970b00144e78006970700144e68006970300144e5800696ff00244d6800a96fb00144d1800696f700044ce800296f300044cd800296ef00044cc800296eb25d44b6898496e725cc4b5898296e325b44ba898096df25ac4b9897e96db21ac0054b6b90d2002a5b4c86700152d9e432800a96cb218c0054b6390c2002a5b0c85f00152d7e42e800a96bb216c0054b5b90b2002a5acc84300152d5e420800a96ab20fc0054b53907a002a5a8c83b00152d3e41c800a969b20dc0054b4b906a002a5a4c83100152d1e417800a968b002c41680089687002c41580089683002c4148008967f002c4138008967b1f740034b3b8fb6001a59cc7d9000d2cde3eb8006966b1f540034b338fa6001a598c7d1000d2cbe3e78006965b1f340034b2b8f4e001a594c7a5000d2c9e3d18006964b1e840034b238f3e001a590c79d000d2c7e3cd8006963b1e640034b1b8f2e001a58cc795000d2c5e3c88006962b1e3c0034b138f1a001a588c78b000d2c3e003878900092c363ba8002961719ac0014b098c56002a583c62900152c16313800a960718940054b018c46002a57fc62100152bf630f800a95f718740054af98c36002a57bc61900152bd6300800295e716640034af18b2e001a577c595000d2bb62c9800695d716440034ae98b1e001a573c58d000d2b962c5800695c716240034ae18b0e000a56fc0030b0a000256ec57b00052b6e2b7800295b315b40014ad7889e002256ac44d00112b4e225800895a311240044acf888e0022566c44500112b2e2218008959311040044ac7882e0022562c41500112b0e2098008958310440044abf881e002255ec40d00112aee20480089573101c0044ab7880a002255ac40300112ace200800895630ffc0044aaf87fa0022556c3fb00112aae00483f900152aa600483f700152a9e00483f500152a9600483f300152a8e00483f100152a8600483ef00152a7e1c38004953b0e140024a9b8706001254cc38100092a5e1bf8004952b0df40024a9386f60012548c35700092a3e1aa8004951b0d4c0024a8b86a20012544c34f00092a1e1a68004950b0d2c0024a83868e0012540c345000929fe1a1800494fb0d040024a7b867e001253cc33d000929de002833b000d29d60028339000d29ce0028337000d29c60028335000d29be0028333000d29b60028331000d29ae186800094d30c2c0004a6786120002532c3070001298e0f8800094c307bc0004a5f83da000252ec1eb0001296e0f4800094b3079c0004a5783ca000252ac1e30001294e0f0800094a304fc0044a4f827a0022526c13b0011292e09c8008949304dc0044a47826a0022522c1330011290e0878000948304340004a3f8216000251ec109000128ee0838000947304140004a378206000251ac077000928ce03a8004946301cc0024a2f80e20012516c06f000928ae0368004945301ac0024a2780d20012512c0650001288e0318000944301840004a1f80be000250ec05d0001286e02280009433010c0004a178082000250ac03f0001284e01e8000942300ec0004a0f804e0002506c0250001282e0118000941300840004a07803e) (ReplayFast.packedGroup 6 0xaea692c95710f6246a691c02b013603325d2c14d04712ee64b789610e8a2a045dc8ba505d212542684d2182de05cc4bd4d1f8db6347637c87309a3709fc4b34d1992ca33bc13080a702de25ea68bc0f7134a03e268ac9610ad627742b24cf999f223244b24d1380aa03da688c965043e0982687c2ff12e13436360837312ed2f6e3f68bda9a171814029839f01e934261dc897a9a0f23cc28d89789a0b12f427e4d03860225c2680c9790df223ec49e4cff99ee262c5d74cfd99f2135c67dc8e712ed33e65ff84e112ed33de4b08a291466006a67ac9770f923372679c8df12ed33c63c1897099df097c4b24a2789fe25da515c9651456289c12f4ced8cfe1a14675c27f12cd33a6339867912c6339e0a781d499cb19cc39b4ce392f2252c45d86fd1279338616682fe99bf07540ee8a4b159a2dca66ec97710a6237a66dc46903a933664b8886d16d21dca66bc19102a2291266ac08900f62dba669c6330d0e1a8a59fcb45167e1234662897899a30a54143829712f2259c478893c999f25e447886f9128e24f2666c2ef12dd332e14682c6999322444478b74998f09744b24cc5912622545ba4cc38bb217744be4cc192d2257c65fc6730e5531ee31c8c7a997b258c2188192997719b4338897c997325842bf8cb78e7a158a65ac28d058132ce18e84ac99632ffc45d8703193932be1008465095932b614e828d190619fc4b34cab8326258a654cc870969329e4b182070872064a652c14702b2321a651c96303262acc20e8b72994311940ea4c9f8f920de44b74c9d84b62592632cc6512c52e764bb89491739326e3fb8c3e977b25c44b7873f1779326664c8962986b193461a4c99974e26c40ca4c9787560e341f44c95852a259414a828d053a259c33f86ae992730ec5d34c9192ee255464688de991f12b42588aaf190d323645588ad0461322e25b8c8719132e1c2054c87890211e45b94c858df21cca641c6d312cd32062d085b316e131fe131896498fb12fc1184c7b92c610c40ca4c7992f2153c624848116e531de42b8c75832a258a639c9690c0a1caa638c675174d31be25b89b1096131b618f83e698d725a4303895d0e5531a61b5835f16dd319e36e86f50e65319642a8194978f2f1c46f8b4d10962dd2631c36706ba2dba630c6e70a1a146c444895517e5317e4b4894b18bb1bf43994c5b92f22a145438552974325dc4aa8ba098b31814378872a98af06b422d81d698ab0774138823898a71f843f48b7097ab193c5ea4c51852a0b1a627c969025a0aea626cac915a6076a625cacb15aa076a624c54f159e154a623c20f12cd311621e8962988723944bb4c418fd630fe444891a987b1f943f98b70987707fc4b14c3991521fc43c94c37927625e261ac64916e930ce3e08b289863022c2d485a701ea30b602989609827238c50288de96531f1c3e5896f16270ca41f14b1f809a011c4bd4c15802a005c07a4bbf970e21d45df4c0b851a0a1c1478c0b182a2e1c58f8b1310962144427896f12c60ca425784ad159200dc522c9630322064c5228c27958a2dca60fc6eb183d2c4e0928b1312c5303e2bf8768962725e44a188ab12ca22ec47588e716261ef4607896f184e10ec01b864103212c4e15d86eb12f2259445d89431156239c47589d11626190431f89611652304c616868300621abc2df80ca965325e44778b291276200c1f24c2d8062064421d896f16331edc3d58b7096270aec375897912ca22ec4a188ab11ce23ac6138b12965325e4477893b10062cb41f48927138e22044b84b13962627444bc894316520fa41948b1896532e1c4e38971110220cc39d832912dd2c4e4e8897912860f941f18b13163325bc3db87ab16e223bc401893a96272e1c21d8b1310661d4c58c4b1390e622142564b19970e20cc58c89710e921d2c4b08c2f80660bba58cc39d0732246a58fc20712c5303e3d48c0e977f1d244194b2587ca0f8c5478a9316dd30ae103896296b7258c21d8c18984f25943418c270d5d306601b8190982b302c1478287051a0a2460a8c1916b6258a60dc42f1835303e4bc89430f66303a614c88b08d625c25adc43116b625e461488ef18562dd44b28b250d062efc4bc89431156259445d8b71163e23ac5a58b4f184624da58fc97912ca2c7c58c86ab16aa24da5dfcb5b12f230a44778c2b16ea250c455896511762efc3558647169e064c47587b717b92efe4b28979185223bc5ad8c2b16ea2c943428683171223cc4788943115622ec3528bbf11d621244b78037029a064254acacd15a612d25dfc97912ca22ec4e88c130f661edc4b7812d006e032c0648a27171a02bc054822b045e06742838bbf09da003c0c1817d149609ec54a8a9b07d12c964bc89431156259445d86b10d5e2d543238b4f126e06644758b2502a6309c5b88c2f16261a8a615c979128622ac4b288bb16fe1a0460b86b10d5e2bdc6138c2b0332064c4c4815112c230bc35185b516e22c9458f8b29006e00e449b88eb12de2e4442984b5095e30b419789710e7a1d6a615c43d087623ac4b78b1f0f6e2dc2614cb5b12f2250c4558965117624ec49e8c2912e230ac5ba8681182e1ac43578af7164a309c618843d09f610ec475896f0f6e1ef45b88803025a0fa44e383e4986306640c9898912c230bc35185b516e21fec5968803023a24841b9839f07d1)) (q (ReplayFast.packedGroup 6 0x2e6c53e8a9b16dd38265ff88bb17a1381e0bb817112f536162148d469c0700c40c84e058142029c4bd4dfd9186310a5b6c39f065225bc1978b6116da36b46fe80f49b330ca418f832f1b32381409483a11c06368c4b04e0392de25c45b08b6d0e7a1dbc02d808701e938167028d99863e25c41978d9916c22db45b58d751af2247c02d89611c06160c1cf81291b09381618f87f712e129de53b8a7514e235c2701cd7708ca05740eb4e019a8e32aa6ffc965151e2a3412c4dfd9aee08ac6c64dfb8d5e25926fcc9670bc21a246414df792e21cf42c0876e9beb2dbc54685069be70afc4b44df180b6160407a808512c137964b386f51bc937be4b8857f0e7a1dba6f6c685043e25926f5c14b02c6321a6f4c7510e9e32ea6f3c0e301d62f4a6f2c67f1905378e4bc8ce31af625a438282be9a9719fc6a54de192ee0dcc27f4ddf8502259a6eeca3516dd36ee0438dba9bb705ac0b3897a9ba337444bb4dd99a8e06626e9c16d02f62dca678c32319e136666cc8dd30dc225a26ebc231047213241098b6e9bab07f40a681da9ba704a439082010575374625f84fc9b9f080423281da9af735ec4bc4dcd82ba014c0ee4dcb8a8225e26e4cb7d16e1371e2588abd0959371604b83489abf357c0ed4dad80b236b26e1c433086e25dc42b896e9b333664390813104020aea6e0c98d01f136fe4b8876d13fa1daa6dec38f072e2dba6c7c3711b7700dc0644db98ac625826bdc8bb1b6d369e4bc8cf91b6d36666cc8b6116d625a44f4870f0dde35dc6d38d8b1af6014c0ae8d8c978b0bc44c58bc4988b215462289769af7259c5b0839f16d60e844928d771af62db44b080871b7236ec4bc8cf91b1e25dc2628d9f92ee0dcc2804d8f915a22ec4b2820f171d36ee1cd83a11af20cbc4b88397071e04a44b383bb1b7625dc1f28d8f137e366c1ac896f0e7a367c02d876a9b732db45b0839b074225846bc8b67065e0e7c5b589251aee04a46bd8db7077636ec6dc89769b770e5c1c7896707ca363c1ad89bf1b3536e64568231029a258a6d1c0531b09369e4b48d7b12ce36644f4812916c22db46d3832f010e368a6d3c3e717360eb46d38d709b6f24f44bc4db586de0f8a61cc747187136ce1078ba49b63053411b4daf92f600b40cb4dad92e2016c029876f1b571cf44b04da983ea25ea6d3ca7114de318c1f14d91841e08e26b8cd4f1ae136961b18d831ae32dbc04180fa9b33259c5b38b6b1b3225a40988d710581362e1cf83a113de24926cbc35907c935261f383e306c6356a6cccd7b13d21c6c38781291b322dac5b38d6f12ce2d845b68d770cb635243758d971b1636340ae89611b4a0e6c1d08d799af235d26beca8919dd362e4b38d8b074236926cbcd9d12ce14641978d8f07ce0f8c5cd853d1ab6365453d83631b2603ec4b7805904ea25c4119877b1b2d363e6ce83971b1e318c1f24d9d92ce086407082829b1f259c1d78d5b1a9e08641414d4992ce36646bb827d01ce35241408b6b16ce35bc5b08b6d1682085c10789651b1e0cbc6ce8a6d072e364c1f383e300b601646be8a7b17a60da453c897112de25dc4fe8d910ed6246462188df17fe215c5eb8963190e0534230840a9b3b259c140820f12ca09f40738d491ade36746a783e518b62f4c6c889769b3336646c7c96716c22db43778d771b4a0e6c1d08d8b1b1d36960438da381ea03ec02d805900a625c44b0876f0e7a25bc6d0c3291b060f8a6cccb6716d635dc19789671ade26fc6cc838f072e36741f2835d1b35367e07f82671729366e4b38d4f1b362dba6cec967075e356c6a78d9b843209ea6ccc96707ce0f8c1d58d9501f603846314d97839a07242584d95810602546ad4d9381ea03e404a8d4e9afb259c1b18d831ab603ec4d0827a9b1316dc2de8b709af735ec5b5881710462d8448f882116da36244b3864d0ca21b844b48d8b040207640ee846902ba35f46ba4d91917625026c4cd7b16d6205c4118b61123e2db46c48d77102e20846c585f51356021c07a839b1b1f35d46bc896102ba36360eb89b703b9362e02d80591ae936265b5881710462d846bd891f1356203c5b386ef12d235c41604d8780aa361604880f49b070d641b18d4e9b0324fc4bc4d7f842e05141194d739172310a6bdcb6d16c2205c4108d7b1aea0e644d58d7300b2021c07a4d738c0e35ca6becd7912c135ee02d89ab1ae6181c1cf808701e935e64b889df0ee535de32881af12cd35ce6b989629aeb1db44b84d7392d226ac10382ba9ae30a341478d6f927225e26b6c0f5012225826b5c857180e258a6b4c5e116e1359e04180e301f534d669e8d349acb2af45b94d63898a12fc4904d6192e20c0c4c883049abf263c0ec4d5d8df21bf44b3820f12c9356e1d583af16dd35664b286b113c61aa26abc64f0c9207ec0ed4d5580a6052c0ea4d538e661cdc09382c69aa304841cf80fa9a9f03840738b6e9a9b25dc3e08bff11c9352e4b286f50d6a1ac26a4c96704fa28d41404d4782ea05a45b94d4592ee1ad468689651a87135c27f4d41841e08da69fc75f0ec225f269ec2a30df6259a69dc9690d7e1ba430287309a7318141cf80f49a6f0a7415689691a6b1bfc4b24d3380b203d2698c9790d9a1934363893d116e2dd2697c09d00fa034a696c8f112862fca695c969052a0af2694c97712a223a2693c969024a) (ReplayFast.packedGroup 6 0x22ac0ed8cf31eba370c77b4f5f92ce2f9c7188f5e9f0f0b3c5b74f8590062dc27c1c39f065229f27c0c73d12dd3dfe0fd82c69efb259c7bdcbd51dd53de61db83bd12f53dde6ad83e89eeb25c42dd8d8912fa2cec59987771ae93dce0fe81d51cd6014c4b889610e7a3dc64b78f6f865210d42564f6b916e23aa7b1c60d073e3d8c7b583751866258c2188dd09ed73d8c1cf860d186625da7b1c9631ec625dc2188f6a9edb258c0a9846503fa3d6c56a8f549ed7258c0a981fd1ead38c637a86fd1c613d567aa89629ed3067c5b94f4b99e21dec5ec8a7c9ecf142428989790df2259a7b1c96302a6182c1cf89e50c1a11940fe88ab1eb62b547b184311eb225bc7b3895b10a623ac7aa89630c1a182c4b288bb12f214344b3867f0dea3d2c6e98ef69ecf258c21881fd08ca3d7477b4f638c160e7c45589e50c1a3d8c4ad8cdd12de0ca406083e29ec7258c0a9846503fa3d6c45589e51ec6370c4aa8cf29ecb0c7c53e4f6392c611940fe8ad51eba3bda7b0c7010dee38c27afc67f1dd53d765258b73083a2b1425a4f5b83b6077c31a8c2c9eb30ca46da4f57817e3bca7aacd471ded2cbe74e8edb16222cbc5b84f53986e2ffc72a4f51806625827a7c57316a93d363bd8b549e9725941cf8d591176020c04a89790a163d027a4cc3b12c6324c4ca8ef69e8f02040498b6e9e8b1eb45b84f4394ea29cc4bb8bd309be39527a0cd5b1e7f2f4c1f44f3d92c600dc79dc4351de53ce64b887eb0f023a7279bca9508ae076a738c84d1ce135463028d5096531f045944e3f9c7e25a279ac70b120d3cce44b867c9e6324142f44f2f85661492796c3c305d53cae24a81b89e5313ac0c04f278a420b9a792c9030b893c8e28f82b09c37147c0bf4d079a0e386a6a9cd531d9936961ac8da49cd3090c7344d318c9234c2738c63b1ce1335e66b89629a1718346854d398c1a34e26a2c6c11a89328e6518ba6978f2f1c4bb4ea788c63a9a742ce8512c537c62c18df09b8b2e046e24d6d8b0635b272dc5a71cb538e61468e389ceb21ec73a4d6b90a635aa790c14d12c5347e68f896898732e0461c4d258dde34926c5cd8b1c25319e633896897d3183c5f44f1f89fa25da67cc8f319f12ee655c8bb8989331244bc4f1d970a0e2278dcb7d00f13c665c584509e2f0a0c4b34f1584fa259a789cb7f02813c4612c89649e1f153c4bc4f0d8dae259a785c73112d13c2639a89689e0f1cbc4b44f058e5a25a2781c6cf12cd3c0636889669dff0bc44b74efd89fa25da77dc93712f13be600d89609def06644b14ef5832e258a779c19112c53bc635589649ddf23844bb4eed91d225da775c6d512cd3ba635989649dcf1ac44b24ee58d5a2592771c77112e12e3604f8b8c96f32de40884ee18aa225e276fc27b12cd3b762ab89789db71dbc4b84ed98ee625c276bc75d12dd3b565c388329da715944b04b7796ee019a768c2bd12d13b3e16289689d9b0b0c4b44ecb8a0a25da764c50312ed304e60989769d8f0aec4b44ec5858225a2761c56b12c13b062b389609d7f0c0c4b84ebd97020d2275dc30512e13ae600c89609d6f1d6c4b74eb58eae25ba759c75912dd2d563aa896e96cf2d9c5aa4bd583622f52758c2150d1e2592757c96715fe2c0436a4ead82ba0752755c1d903aa06b40d28ab316e53aa60fd89629d4f0e642994ea592d21ba430387309d470c7c2564ea192ee22bc4258cfa9d3f027c03f80ce9d3b1da44b84e9b8f0a22925f3cd0717ce259a74cc9531156246a74bc09d01562dba74acb810f25386614382951c6f259c478897896ab2d5471b4bff97fe3862749c16d12c53a464b1843103212dee5bd81f29d1f0e64746c31f07c53a2e32688710cd13a2663789629d0f19cc33a84ac9d0b10840ba81989d0722045ec4e818b6a2dc273fc14502ae2dca531c4ad096a0c4c531897a950f2a4454380ce97ff13645ff89769cfb06ac0248d8c9cf725dc3e086bd11c939e602d805900a625c44b0873d0fd61da273bc87d10f22f640eb4e7590fa21e45ec81d49ce7014c66f4e718e8621dc4194e6f8abe156c4be4e6d806e00e43aa4e6b80b211d40ea4e6392c602d47314e6992ce02ac1258e679a9e09fa732c96301a6398e121819a9cc3132c25f88de9cbf0e4c07380fa9cbb08c463e84cb11bd396e04585af0192396601889609caf025411a4e558a0225da729c63f0c662dd25c7cb8f010e08fc0674e51810a0322727ca1712f5393627e89769c9722ec67d4e498d820aea723c11d0c6a25844b18033010a03226b6c05b0b0235b2722c15512c138f63fb8e3c9c872d545ba4e4192c606440ab8a449c7f0a1c1614e3d90f2249a71dc117019e28fc1634e39850e0a3c4bc8965117624ea71bcaff16e938d643c89709c6704b41f14b13824a2c4a718c9790a1a259a67cccf90a7624fa574cae9190538be08e8e2d810e0322715c5db0bbe2dc2714c67f0d45389e14b870512c938964bb843b09f9388e17a82f712f538862ba8963029a38825e4c957179132be3c0877f195d311662289631c4307ec0c84d679ace03ec70fc0eb16dd38766ad89789c3723e44b34e1999f225e270bc20f046938564bc8db71aba08d2709c39f0742247a708cb73190e10742574e0f8d8a349a706c59b16e1382e6438bd69acb12b40ed84b1156605246b24a7d81f203d44cf83e307ce))) (q (q (ReplayFast.packedGroup 6 0x18141cf89771156255428a850d1ec627943068be71862368c61d86a312c2086c7968d1112c625bc550814d1f363694027804900b2076c1f1897104f209ac18a8daf1aa23d6c04a8dff1ae13cb64b0851512ee0e7c6198df919e625bc6e185731d46258c4b88aa10e7a2a0e02d8db89f2f25840298f969a2325dc3e38cdc95b72b6c3738605073e25dc455850d12f225542898f6313ca18346198c4317fe22ec4b28c091a22368c4b04f97812234e250fc4c71a8e2eb2688c9650b521a8c10789631a22351c0ab84c7010e08ea6fcc3291b4a0f8a56dcadb12c237e40a7896295b72b6c306860b0c0a0e7c61889771156255428a850d1ec627945f389631542013c024805912e23d346d78f9b0dd61a8c0a68da504363d6c1f18965062a30246ff8d710992025411d4dff92ca0ec46908dfe9e9f22dc6db4f5b92f2338c3408cc895b70e7c4bb88ab12aa27943068c3319e6370c56d89611bf2053c4b14adb8c1a18141cf8c311ec6258c5508c0700b6014c02c832912e225bc65bc573196d3e164028f8497d7053411d4dcb885a108c5b94bd99da61d345ec4daf915e2efe4258bbe97b33454761803919992a8607c827903ae26bc0ec4f8992c607f40ed8f5d1ded3d8e37589631ec63e2421584bb15420dcc78f4aa195423d8c4b18f89085612ec0a9860d0c1618145ec86350c5a25846e08daf12e211bc16b8c889b5f0e7c54f8f3f12c219cc4ad8963085612ec5c38be710fe36bc6e58cf117d625bc42988a51992117418c832d12f2322416e8adb1e812fae1cf8f589b97256c6d78a9f073e2f9c6da83e307ce25bc2798de717a6214c3bd8de5145a28d44528cef1992372a5eccf6312c611c45ec896100a607f45f54bd99ec6258c0a98f89085612ec2388c891542182c306860517b233c47ad897106360b644b788530f8e3d3a7adcf891eb62a825ecc39f1b6a29f47a68bd89bf33704029827903ad3d6e305839f0c1a3d647a64aa19ec6258c7c4842b0976182c0a98605073e27943068be708ba3224550863512c2370416b82dd153e3cfc4b88f5b1bf2287c18c832d15b62f4c7cb8b6e943f3cfc1f183e714fa12b425b8bd3143e29ac56d4df981c2353c5e98f9787d22a347654f5b91122a7c79f863512c2258c0a988ab12aa249c3f887e31eb6259c7cb8319065a2b6c7a08b6f12f22e0c37c8df916e12b6e4b1808101be038c07a8de5002225946908c749f2f0f9c2568e87096e14f41008f969eb72a7c0708d4f17a60fa454685069543182c306839f1f123d647b184bb08ba258c0a9842b19122a8c5508b871ee607f47ad8c07096a3a8c0ea8319065e297402d805312c218cc56d8a831e5a24444878e9c9e5b259c5f38f2d12f2331437c84911b4e124c7658f2706ca2eea796c5351d912a0e52e8aa315422e1c286827912f235446628a8309222eec796849695b718343058605073e30c47b1845d12c6054c0fe81d500a6016c7b98f891eb225bc4b08573180218cc2158ea312e2301c19784b5170e18243018be7186625545aa8eb711a6212456d8b7516da21b476d8b651a7e3d846db850b0a1a14f429a853f1e5e3d7c1f48d5114562f4a7c4cf891a1618d44b080531f3136be1cf850d12f233246d78d831f293e664bb895b0c1618141cf89e50c1a29f46198329115633744b74d0b8c1a2794305839f1ec63e244bb895b1a16258c0a984711eb622ac0ea8a1300a625843198e6b12e23d342168f9b1f322a642388977154a2a8c5f38c3306522f1c25c8d770a7a29745e081b51e56148a7ccc60b0c1a0e7c4bb8f8912c6054c6858e6b12e23d8c23881d500a625847a68f9b153218cc7ad88ab12b62e1c4f28be70a1a09e413589791aa233246718f989f370fa44e183e69f3325dc1cf8c330652310c1f18b9b17fe0d8c5158b6e9f2f3db44bc4f9586520f8a6e0c605073e18346e08d509a1707f44b14f8992ee3d8c4b1845d08523e2468584ad1f2a3cbc31a89610c0a0e7c3068da29e5f182c4b18f6308521174256832912de0cbc1968319096a2a7c302839f0c1a30cc5528aa3170e054c5f381d51ee6076c029804914ba2584319857316aa21245ba8b6d1ebe06d44b281bb1e5e2f0429e83e91dee258c69080d718c53e561968319073e25dc455860d1866258c0a989e50a1a039413c80d912aa25e40ed8c430c6a22ec4b089651a4200c477a4d0b83fa258a7b6c6f91ed93e267b189630852054c6a881fd1ead3d8e7b18f890c6a342c4b04f3f947a035c79f4f6d92962ec27c4c9631f1210c4302839f0c1a3d8c07d81531a1611940fe8f6d12c2076c4b2863f04f23d7c5ea89669f133d8c7c486351a1625826d7c96f10a61dec4524f899f12258c7b18605073e183407d80f51422054c685804f12c218cc6d74f4d92de1f1c4b7873d10a615cc7a64e079bb6381c5b94f93946a28b47884daf92ee256c4b1860b073e27943068c3308ca07f445581db189633746798bc704f225bc6e18d771ebe0ca44b283e70972351c51e8a6b14ba36ba7c8c04d1bb62dcc0bb8171163d3e3e4bb88ab1f173a1c6e18cf29f1318341cf89771866258c7b1815313ca3e247c586351a1625827c6c8b710923bba7c5c9771296258c23281fd1156312c0ed8cf31eba370c77b4f8992ee25e44aa8f631a161424306839f12ee30cc4b1815313ca258431a846503fa) (ReplayFast.packedGroup 6 0x1dec7fd500d9d2e033a805c8bb1dcd29fe53f8d4ea013246c4fc8924a00f23c43718920a00b07ec0a6823704ca11b40ed500392de40064b887791f953ffe7dc8dd49ffb1fe47fdc39b12e13ab60298eac9ff33a0c5ba4ff78c6a25827facb8316e13fce444888d12e20c9c6374e71970e39c27f8c845118233ea7f7ccf313e63bb27f6c4351965380e0aa8e029fd71d0474a4fe9806e31a40644b77864a00d45bb4fe7809601444bd4fe58dca3f8e4788922994f00ac6538a0f01a53f866348dba9fbf386414389230dca259a7eecc3516cf1a2c7754d7b92ca259c4bc88f1117635ec7758b671dcd2e3e4bb88ab010e2e544b38eb10dca047445388ad1c320a5c14a8b8f047e3bac4bc8c9f1f5e30d47c6896e9fb7084c11c4fd9863e25c27ebc86f11062dd27eac8b71dd93f4e71389789f9b191c7e64c458056032c5078ba697bb05344298bdd18893f4679e896e9f3b0dac7ce4fcf8b3e16c45b84dcb806e372c7794fcd8c8a2dd27e5c73d1d393f263fb89709f8f0dc46dd4fc58e7a39b2532c969025a3eca50ccd031a1e2864532897a9f8708541078f029f8308541078c829c47029c0508e231d2d3eee4b4896303f63eec7634fbf819e3ebc67a896e9f7b1fac4b84fbb823a25a27dccc0b04ca2e927dbc979051a259a7dac05b0afe336c4b84fb392d208047634fb1890611ec5b94faf819e264c0694fad92ce085c0d28dde9f5723d44368922966f2cdc5b84fa99a9e03ea7d3c32f17d53e964b28d8916e21a347744fa3990e2e446714fa1840e0b1a7cfc6510c9e2dd25a4cb4919e53e761648ebc978b2f144b74f2b91621f9c3a38e94978307f421a84b897fb2ff44b74d7792f234dc7874f959a6e25e26c2c96f063a3332700c98902b23802638c67518e236147794f9985722f2a685c4350652301a7bac5b91b12178c7ba4c2d8b5230b2515c96100b601646dc874d12e136a60d58da89ebf01244bd4c1d8ffa3072797cb7f19893d861948f5a9a7f02dc6774ce199c225c257cc083012a3d0257dcafb15f23baa57bcafb15ee3b9a57ecafd18012d965808ef09ee714a47b94b6d80b20c6c53e4da98092075a632cdc3029a34846328ef7005a36a27b9cf7312c6053404382309e4f351c64e4dff917637ea7adc32f063e2fac4b84dc184723bdc5268c2695071cf46d74beb92de15cc7bcc73d16a92c8e07d827504692a864248aa09f07084411c4aa1909e2dd2625c08301f628d411a4daf811602446dc4f63960e2dd2706c5ab1c1937d604a8df495b722bc427873b1da93e367c689769ee71194302839f0c1a3dcc6d189609ee73dcc56d8f630c1a182c302839f186230ec7ac896f0ae6287c69c8a7d063e25c439e8daf0cca368c6dc4daf84560752796c419084a2dca7b9c605073e18347b98da312c13dce7b9860b0c0a0e7c56d86eb13ca3d8c3068c31097e258c796896f0ae6287c69c80f914fa2a7c5148bd307d236bc4b7857317ee0c7c4b88f4d0e7a16047658db9151a3d1a796c4bf073e0dbc7cd843b15323c7c45586a3029a26e411d8507010602545d5ca8d16dd36be7b18adb0c1a182c1cf8c3112c63d640fe896f0ae6287c0a681d4943f016c02c8053143d3dce3068605073e3dcc6d189609ee71814306860b1ec60e7c56d8f5912de258c3758f7317ee0e7c0fe8daf029a3a8c0ef89711366160444486689ee70e7c6188da31ee53e5e4b88cb7996e258256dcf630c0a0e7c4f2860d12ee2b6c4b386db11563e5c3938bab0ce619e468889631e5a25bc61886a3045a131c33f8c4b1e92351c4b24bab8c0a0e7c3068bab1b4625827c7cb750d0e19247754bab93ca18141cf897711563e5c393860d186633cc6e18f63175619d47c78ea3096a0ca44b88acf154225ba5d5cdc3187612b4194896f1b5e258c744c14d03a93e5e7cb8adb12ce182c302897711563d8c36d89e50b523a24669860d12b62eac688896f12ee0e7c6198f83178e016c02c8e8b12e13a26302839f0c1a3a246d189609edb33cc5a68c429d131834305839f12ee30cc5d588ab15b6259c36d8f6313ca3a244b789551ed936be02d85730b52368c02c8a1f9b721cf44b84f6d93ca25dc4b18605073e22ac36d85a919a618346198cf318862d344278b751716370c1cf8d6b03fa0c7c25a8aa112e13a264b389771f360ca4744853d12f23db46098dc3185612b25d5c60b0c0a0e7c4bb88ab15b6259c36d8f6313ca18345f38c311b461a8c4b08eb10d0e1a2433f8bab12b6258c688814d12de3e6c50f89790df23db40fd8e6b03aa076c6a98971009e012452d8daf199235bc6db8b2310063de45b8802d0f7631146794a1f92ca14246ca85410a6e287c5f54bab93ca25dc305839f0c1a30cc7b9896f1f360ca45d58e891b8614f460989789ee725844b18573029a07f47b98a8303a92eae305839f13ca18347cd832917563a247b6853d12f13d3e5ba8cc91e9d3cb63398c310cf2258c36d8d111b461a8c4b7814d0cfe0754625896500b63d246a3842d19123bcc16880391b712b6e4bb8f630c0a0e7c4f2860d0a2614344aa897911562b6c79686730cea258c6198cf318863e3c6e18bff11760ca418c832d063e12d44b2896f12e22a844b08dc104ea039413680d91a422eb26a8c7e31b4b22244934aa18b5215cc2c0873d1b72024407a80131c813cb656d871f0c16)) (q (ReplayFast.packedGroup 6 0x259c3458d7a9ef73b1c14389670dc20a4c6288de31ffe25dc7078b4708da258c6ea814d03aa013c0248f7b1b8612b425a8ef714d234827bdc14d12ee33cc5d18c91115a3dea6f1c46d1ffe0dd46f18b5f12de1f1c59f896308623ee425a4b3f88da378c1ba8fff16be25bc3df8e8d12e222043e3902f12f2258c0a68431096a289c77e8bff158613045f28f2f199e259a746c39b1d192d7e2178cd1865212b26f1c3751ffe25dc6198e0f0f821f1c1cf839b12de25c41949077110212b41f28dc3084e152c4bc8f2f1bc625946688ec69bc725e44bb88bb1bc6242467d4cd1850e3864668896711961b844904fb98a8a289a83bc4b1138a12d2839c7c50f7e3bf4217896e9c2b1ae44b18965029a10c4148829303aa3bdc25684b5009e01240b98e14a0c31b147634f4f9e9e25e2767cc3515e33c045788eea9c4f2bbc5798c829ef7053411b89791a82259c7bd8e270df23b3a7bdc14d12f23dec2148f569fff258c5c789631ffe119c8309073086222247518970a0e7418443d90611ffe41cc4b1808712ee119c48b888912e241dc6798dc31d4541864b18b8f1ffe119c4b1814d03aa0124027805b03b63ab44b0907112e20b1c7e9907320c2021c7dc9017097e31f4218896f047612b425a873d137209941978ee312ce2d7c48688811dd63e7c59f8e331d9215146d34e33858e296c7e98e3312ce25bc233890d122e22047758d571f3e2a844758b571dad38ce64f8bdf1c760324015839f1c6625ea834ca951f113ee64bb82c708ce05340ed8a5b03aa0124027907112e23f4c043890d122e22044368fb912ce41a44b2906f1af63bac14d905d1eda3e7a837ceb10cfe08e2834c96712ee0b1c0a681db14b607540278fd3010e41a47b68b751f3e3bac10a8687047141a61638293193e2f7c0679069073e38ce18c8e32a0fb41f44b34fff92c63ffc4bb906f10f62234444897108620c7c2564b4980b2077a757c977150e0d84513507d986a3baa837c9631ffe25dc1638fd320e64184043814d1cea11b46ea843103aa296c54a84ad096a016402780491d0629a44b8906f10da41f44b38eaf11e225e414d854512f62d247644eaf92ee358c75785451d9141f652d828b04ca25ec11d8b4980561304703819c9d5f25dc4908d63046208ec764869704ca2ffc6d38eaf1dcd2e3e0a68e749fff258c7ff887b111a22244b88b8f08620c7c2564e4d9f9a3b9a5c7c08712c63ffc43d888912e241dc4468fed12de220c1638fd320e63b1c8308b8f12ca39341468b49121233cc6e1831f095941de64f8bdf07360c7c7194b4992ce24845ca8c8d1d6205140ab8eeb190e30d425a8849118206345a44e4d9fda25bc4bc88bb1c9a41dc484907b99f627fc621507792f224846718c8d02ae3cba726c31f18dd2e3e1438e19171e24827ffc2c712c64184043814d1cea3234490846d1baa3ffc0ea8a5b12ce013c02488f112f20a6c82e8e4d086212b425a8a6912f600ac0698a0f033941760438c9f019236ec015896f12f60ed418c905c9c9b0b1c830808712c6053464689211cea11b47ff896711e225e414d81d50092013c6ea8a5b20e63b1c6488dc3194e12b425a8e1594d225ea839c96320e638544bb84bf12ee10c41b98e4c9c2b021c76386bb12ca3854839871520c241da83cc1451f0541de1638287121a22244b883a720eb197402c90211e0138561638ec70d76259414882930d8241cc4b1808720e2053423b897103aa08e4756804f0092399411e823f0426258401b802b1dee033c4b7897b1b86327c39e839f18c639b41d487790efa0f9a838c14d1cd541ce4b1907310f62234444897120e225dc218831f095941c61639073111225c443d888d1d8e258c83080870d821aec8388965028a055c6288e19124222b44668e1517220c7c63750739d8e258c8308087029a39d42368dd503aa013c02482c714b641c44bb8431095a12d41b98a691c760324015897aa0e31aec64689651c322482837c2c71fa625dc6288e1912f2358c76482411b4e08ec0af8f2e9ef7083c10a896711e23dea836c3a712e141ae0a48238a0d3029c4bd804903b2285c83381009693032464f8eee9fa734dc7e94b47968e2d227afcf5f03a9419e1c983a51d2d41864f69060a0cb327c1f480cf15323a5a831c3a71a6541860438ec70dd61b844b382c7185241840a68962a0c308e413281daa0bf016c75c505d993e1ef41f24d3192f2259c7808c83186a2254698503b885640ea82dc45b20b306b40ec4c2384ca08e259acb35125224cc61150578292321a82ac1a502920772829cdc70962109481150518292408a827c4db144d413620f904b89a6289a659c42f19653cbe7978b90a09301fc11c8a31019d411e1e083bf16dd41167fe87ed07c5410e0aa8230a08325c42c09000a07f213481ec7431da940d680a9034a07710845b95039829a08c280bc037202d40de81b8d6e9f1f3e3c4b3503796a230da81acd4f020140ce26f8ceea063016c7fe9026a05f25a41008ec6a05b3ea44b3502b8d321a7c48d4b938dca2e4a5c6c5bf171940a66a7901ea04f17f407a502594ce25ea811cad316e5408607a89a70201407e07f899701f540766a78edea0373ff43f587ed203334cc4b8501786ee032280ac39107462dba809c8f511da3eda721ce19052e3f02757ceaf1c8540461698eb8a01f) (ReplayFast.packedGroup 6 0x247c3f1914d186e40dc45c88bb16e225947908d411d9e259a8a6cf85228e025407d82351d6242ac64185e112cd452e4b7860b0c1a3ffa859d0b31e012d3e89c8c4319f62d3c2e58ef0a29325e41078d410472429404a9139116e3db467d87bb16963bec8a3c3b3228d37fe6ff8964a28f0eb47c28b7d16dd32ee2ae8559197545167808af12165450e4b388f11dd545066838ddea27f195c775513d91de2dc289dc96102aa015401982cd01223ae289ccfd716ea23b44914cbf92b632fa602c469180944de4bb83731df9303e4b8873d181d44d680790c8a26728b45b74c45988a258a898c32906e20f8a595cee716563ba276bc8c3117225944bc812d18a12b665aa8ad91dad44be4b4912d83f63b1a895cac7158a2f5a634ce9718d2032a725c97711e2259c10789650d76392a894c32f07c543fe11884c318fa08e462090df21fe3d02893c9471fc9449607a80ff074a353a891cffd1b45448626288ab1d91425e08e9096a23f445425a4dc589860d941ca82d51b89412e20c904a9fbb3f744b34ed1884a1304764508185b625827eecfdd16e9444e444897110f622344b19113210225dc88b8953128625546378979040e04945f6854b1da144763d487b316e144564b284792229446e7e987151da144665b78c63072a0f8a88bc12520e92bde0aa8af6a22b321c6a382111759444e444831f12e1444608e9074a21f18e431a8e591de539460188e50a21b2304475510b86ea1ef45134e4592c600e42b98e451d213f564248fd49fdf3fbc4bb5081840e42026d7c7451b5d43963bc90e4a213259433f8ee89c4b0dbc7125107840e0b1a882c27701f5440e14382c6a203072c0e984aca1ff28d407d50fd9b7a42d404190fca1ef0e5c85a8d4f116a43dc6c450fda14a08c2874c08b0b4e30c461690e901fd43ee1ad90f9875e0f9287bc9670cfe2f8287ac54b095d43ce2de8964a1e325dc1ad84d5144d43be1cf8d6ca1db332c4bc50eb873603d2874c3971a9d439e85284bf123543962318970a1c742d41f150e18dea1be44b284d712f1437e63e8231214a1fdc48d50dd88be109425650db895e12b422f8c86a1b3336c0ec8a4720a5435e39b90d59fa60b1a869cc29095940663f183a120312b4e5258ad2a1a335744bc8c871aed433e2318ea2a19b370c27b8cf2a19734dc14a8f0aa1931e1c3c283e2a18f10c44b150c592d21b7c78550c392f222e440288f1186d42de0ee90b703a943061d583e8a17f33c43bf83e2a17b057457b50bb8dc61bac4b38c0b1d8938d61cd8e35216942e62188962a16f2b345288b729ff71e147fd50b587420e7c48d4ffb8f0e1dec7fd83e2a1672ccc5b84d9f898a2ffc4678d9ea0a7414c25650b18aee3a42857c9710afe4002856cfa91a9e3ff480f897111124102855c6c51d62083c6ae8965117642a66c48dfaa14f21ec43e81d4a14b22b42628976a14718f40ad8960a14300e44b1509f9a6e25e437e86f912ca30244b3509d801a25ea84dc249019d42660ea81db1426296c4bd5097810e03ea84ac77b0efa12b279dc96300663cea849c31f2101424602d858120da03d2847cbff11762f5a613c14d12c52b4e5698c26a11b41044b0508b8902107425a50899b122dc44618c949ed3068c7b450878a122dca842c14302a22dca841c7391d29420621884aca0ff23dc48f4eb184363ac44b3505d8c6218b411c506f962e2c546dc502780b6409a531ca111476298a5abc3731d1941d60438ab11ef622244b8890b1ffa27b4100901b00b20b1c0808fd31d1a0d7483a83671a9d2bf60458afd1b5d355e77b8995174d414607585e116de2e0c6294ab19562258c0fd8b8e9433029c0508e971502286273dc8bb1cf52ac61008f7b08da3ff45008971063e01642568dc70962343c0ea81d91562414259fc213167d41965ef90649b4f00dc1b880d49e971e147a54f7b84023dea670c31d19c138ce1008f7a99c333844b84e679cce259a7dcc9ed1241338602a8ce0942303d450880fa967f02746774d7b9a9e3c525a3c6f50e6d382e705897895ef02441184b37945a33ba7d1c961059a3ae27c1c1491f0534c668189c11d7d378e3b387651d812b9e7608ae71b713dee7bd8b8f12c53ffe18d839b07c53dee7bd888d111225c47ff896308620c7c2564fff9ffe3dec446888912e2378c44189ed12ee418418f84ad0962370c7778cf3121222a44b18fed08523b1c4b78d3112ca23047d18b7f1fad34c61638fd312ee3144143897912ce34c47c688b91e5e30d46b78af1166d378e6f1897719c61efc659896e99c70dd47464de38f821f2c7464f7b9ef60b1a70ac39f16513dee2368f7b1c2a258c6ea814d08622a547c484c106e63bf2811cdc7204612c270acfff08da3ab44b08f7b16be25bc2b9902f1c2a378c7e98ce312c637540a68431152a0754256805b00b20cbc4b8886d0e7a2fac4698aa11dee3e2457b8c17098236bc81c4ce388da3dec1498963029a10c40ea84ad096a013c0248a691a423bda7bdcf7b12ca3ffc4bb8e0f1bc63f4c2368ec719c60a6414d828d12ce1b844b18dd5029a075402c804f009225c44368b471b8612b425a8ef31dee40165348b67941225ea5a3c967168e25dc7778cf3118224247cf8b6716e9338e4b28b4712ee3f4c236897911762e7c6218dc31212245445688ab096a258c6719005198a)))) (q (q (q (ReplayFast.packedGroup 6 0x44e46ae8eb1041e37fc4b28bc5117635645818aa1173e2f4c7465139915622b404382349ed7454c4b38b45115622a445690ab010e08d2541c09112c21604541510188aa424a5a2d15312ce452c3e3860b0c0a279430689550dde2d1449190b512362cc4476910118761c5c4b18f6b22722a845c989651176310c7228b650b8e36243f88971063e361c6d78a7c96cb259445d8b651bfd2e4e85a89231b86246c5988b9312c215cc82e8e0d1b5e021c07a505da16a2e0c82e914e972742d46d1505d9c8a41746c989611b5e022c2d48fa90986385a6d7ca1f12c144e661d87c712aa23ac67988bb218e25947ac87c720ba25847ad837307c5417610789630122055407a8a1101f608ec77b804d01b213e4690831907c53dae3e389550dde3dac851896120ba23ac45b88bb17ea259410780910471417655080911b0e25c43f890ab20b9402e8058964a2031bbc4aa8b45124623b448d860b0c0a42d48a9914b0f8e2794306910112e244e47b58da312c144e63f888ed1662341c4aa86ef216a259c3e389e50c1a258c89c88eb1542259c30289e50c1a255437790ab1ada19a47678aff160a2c1c6d18ddf178a427c6048ee8a27322ec495896522722ec2880c9550dde248c4b387c712c6440447588bb1256259489c8bb0a203255437790b51b86214c18f9100a273081c8814f6b8c5e18ec7b59138968b452c3e3860b0c0a27943068955111238cc4b8839b168a18bc6c38960968b22244b8831f073622345a2805b14f92d164b88b4512c215cc02c80f51b5e343a5a2c09100aa03d28a9d14b0f8e182c30289e50c1a255437788f10df2454c4918921110621ec446886f11123ff44b8831f1c662d143248b9315f63f748a18af11e02258c4b28b091666444c5d88c3b0cc6424c679914f1b862dc42598b15162e3b4c0aa8d6100aa3bdc5688d0f05ae351a5c9c6ef12aa23c449186f9172641d45d84b9392aa1bbc47889211ffa248c3e38e33111225c46c389610ae61be432b865f0cc62e4c8378e5697271a1c35186d9011603a407d4e3390de3f5c7b5caa11ed5395e377895511e2248c61d887b111225c418f888d0f8e395c86684ac9caf255437788f11246220c72b515391e2452c305860513ca1834301860912aa1bbc45688a9114e22ac8a98e331c262e4c043910517292e4e377895511e22e4c61d87c721862cb47138b711f0a22e459091510dde25544788e1312c60f9c7cd832f063e25c47c680390ae625840aa8ef29f1b1f1c75b873d1b462582713c96318761be45788e270ca6195461a8f8d218e2b947018d1495cb2b9457450c38dde25544788e13172630ec37c87c7218631b41f38f9b12e20cbc83f914515e230d44248f8d116e39144a08b531d69451686186ef12aa23c470986f9228a0f9c1978f9b18761f1c5b888b9128227647a7864b186a37a44248f8d1c8a3ad27a7c6ef12aa23c470986f91e9d451681b8c37186a22e48a250c38dde25544788e130df21f1c8618af1186a42cc81b50c38dde255447886f92186153470987c7216630d47a7d1431e023ac47a750b38a9215343398c3b1f1a22dc86390b30796141a7a7c6730cda30ec3e38b3316e222e44a08f4f12e242cc197832917b22b7458687631bd225f42b88eb697b3258c6fb896102aa08da8a8cdc3218e3bba859d0b307c53d3e18f8e8d216712bc6e184fb1ddd430e81b90c3186a42ca719c6050c1618344f2914b22a622ac45388a9115a395e339888912e20c7c32b888d12c61be447889550dde3a1c6378bed085215347978d6f228e3e144018e5721562bc28a9c6f912aa1bbc5d89153122638ca8a9c6ef12aa22ac37c88ad12c6454c8518bf8a2a722ac4568af712c223c47098c4b114e1f1c8a98c350c9219344248f8d17ee3d647ad83e322020f9c5e983ab1e9d454e334805b029a03e411b82771d62450a8a5c96f06e2452a70fc0e31c3d30564958c429e3b2b3c5688f1c9fdb30ec7f68962a203440453e514d88f239028a5c96f0c1618348a58971229a368419483e5182a36d66ca8c8c985f259483f86cd215130560a689629f0f30ec257843512c52a2e4b286f51b123ba283fc7e320fd2f162e385c91d85368644489550dde42d419483e2a29b25bc194914d0c1a182c1f2514d92f2452c4b8888912de181430689550dde453485a912712ce29dc4b18329086a36844b0809100662f1407d8ccd15162a6c7c34da192de1814306914b12e245344b18435065222244aa86ef216a368460a8c2e9b431bbc4aa914b12e222244b7914d1246246c59889e512f2182c30290b50c1a36841948db5229e38343f88b7112c610d438b8c3b224e259c6b68a77215623b4301915301f6454454d8bd9227222dc7b68b4b169e174c4038cbb1d8618d431e914897b318ec3a48bd91b722bcc2ba86a31dfe333411a8a8b15032a045b7515392de258c21a832912f2022c04a9147169645445ba87490c7636e42ba814d1de54546317856117b1453e45c87ad18852d2e4bc88b71df62d2c67d4da192aa1bbc44490b512f2449c4b3892312362cc43f890ab1a0e25bc6d0909f16262ec26d0c9671b4233aa767c9b30cd13c860e78232a29b25e4302860d214a22ac8a68d5d1b62258a8a6c9791152453447788f112ce42ac45590a5046e05344b1514d8dde25544bc88ab114e22a485288891c26) (ReplayFast.packedGroup 6 0x3ba26a9cbf31662246a87dc8890fc6246a6dac32f10260f8a8a5cbff09e6310a6bfc60b1afe183430288891eca25c25a2cbc31d0d35fe6bf8b4512f2452c3e3860b0c0a279430686030c1225543778db521f6258c6a98c3b0cda3c844b88bc5161642d46178da117863bcc2bc8c6d178a1f1c3328da301ea25840e98a1f0e7a383484a8b551d6e3b04550874f1cdd3cd645f8b709787370c8638cf29b4310d46d082ed1de52c2e8a590fb1e4225c45e28c8d185f05344b14c6d924642d45b480f503a642546d64f218c1618143068f649ddf259c6798eef1186230445488a7186a2dd47908b70954b2a9421490da9dab11e476a512382ae05146438e111dab11546374d5392c625543778bb1040e31446a9828d12ce3b544b8839b22453b564b28ed5029a2f14646891b124631b43f88c35118230ba5e2c091178943ee33090fa9e4323d457850f59bee0c644bd4a7d92f20ee41558bd09a832f447058af9899a356a851c9651f9a2a2a6fbc4af07ce122c2448d08a1f7182c5a289791b6a452c30289e50c1a25543778bb121f60c641968df72172258c85182071d22354c77b8a0905360a644bd8af91a8222ac31a90b512c202445084af9a14a13e485a90c115f228426fbc60b0c0a18344f2914b168a35fc6da90fb063e25c4377895512f237dc5d887c712c6428c1038c511aa6259414689671a824294866891b1246310c6798ef70fe2404c461884f1f9a3e926a0c0871a8143ee377895512f237dc87d90b5115a258c8518bf8a1f71bbc4aa90fb0f8e0f8c1f38a7d0756365407d90f5115a3c8451a8c629a83428c11850f5976233cc68889631b86081c87a8d529bef255437788ab0c6a42d46d18960a1f72ec485c90ff010643ec45586350c72080485a896112c6354c77b8e9107ce29f407d8a11009a28ec52f802921fb0ed44bd50fba1fe020c87d8963214608c487e84f907c543fe87d8dbd07c60f9c1d58bd29b6b182c5a286050c0618344f2914b1afe1c5c6da90ff1bed44361dc8b78a1ff021c4b190a3115622b41184a159c260f146838bd09ecb0e6c7b24df792aa1bbc6fb89229df325845da8eb91df200bc50a897a966f28d459b4df79a0e255437790b512f234dc3e38df70dea23d44b28da312c218bc31e8635154233cc67e8bd11eca0eac6ca90ff12e137de68389550dde42d44bc8d370f8e259c6d189610c5e18f431a89631f5a37dc550910d19e623ac4b28bff1a8213047054df797162da40fe8f6512e237dc197877b14fa38440e9842921293d9602c8f64a21b18bc31d8aa1221a2dd26dac9791a6e25543778db51236248c85a8d0718da1b2c5858b6b12ce2f0c53b8f351ed61c243834c6da16a19a48188d6d1b2a31b44b84db5915622b46da8235012225842b98a831fae25c26dac9791a6e36d44b38219041e25947b58963115622b40a68bf89ed73b544aa86ef124642d47b58849224625c47b18da312c13d8e2b98da31ec5448e02c8f649ec735b439e86691d822dac7b14f6b8dde25544918d07216a246c3e38cf311d638241d58f6b17a6448c4b883e31b423d6c4b04ed5909e229c76a873b0e8625c48a989609b6b25543778db51ae24294111891b2272248a6dac8ab044a2fcc48d91398d9640c43344d718dea2594109896312f234dc4aa86ef1ae225c40a6913912f2384c85a8dbd1a0e36d42728bd0a273258c6d19039178b25842b98a829ae30e6c02c831f14f935fe5a2914b0c0a2794306860b12aa1bbc6bf8d71178a25c41cd897918da36544b8839b00b203d26b8c9791a6e258c5c289550f8e1bbc59888f71672259c6b8891b115a22ac7eb913915ee25827ebc39b00b2021c07a4d719a0e25e44aa887b111a222448489711d1a0c7c1cd8c5b18de29dc6b8848108f23dac53d8a791cfe3db46798fd71b862dfc6454d7fa29627944b18b85168a25e43e3860b0c0a18344aa86ef1afe2f144b88f8b166621ec446831f18de120423c887b063e22344aa86ef20ea2ec461d8e872126370c5c48ba118952e2685290cc989739fc37786571dd63ac411b4b3392ce1bbc4aa8bc512e22e14491891f17e622b44538b3319063c047588c35109208dc0ab814518963bbc460896517122ec414a9106971319cc6438b8898970e6c6258f6a97130c7c5c48c6f08aa39fc11b4f8b8736258c3e389550dde3e2c4918bf3115a406470b8b231b2a31b27c5c39b063e2e6c746888d0f8e25543778a771ae23dac53d8f8b122633cc88b8dc31d0e2ec27c5c39b10f631b4446831f18de14f44aa86ef12423dec4558e17176135fe5c2914b0f8e182c30289e50c1a25543778b3111ee259c6bf888d111224244b8839b063e3dec53b8bb11ed63e2a6bfcb3911ee259c5988d07229627944b18955168a25e43e3860d0c161814377891b115a22ac80c8e170cca36fa70bc67318760e6c18f8c6d1b2a407c11a8e171afe259486d91510852321c133908ea27325c42c08dbea03325543778bb1051a441a7b5cbd31d19454e1cd8d86968b2d1445688ab22a6258c8518bf8a2a7454c4b38b45115622a445689550dde3dac43788ed123e4064855808704694066302860d010e40627b5c9550dde3dac477913912e22f1644487e3123d44e67b5914b22a6259c3028b450c1a0e6c89c805b010e03d289cc6050c1a182c1cd8a771b0e2e143e389e512aa)) (q (ReplayFast.packedGroup 6 0x3a5a658c9631cfe32c27fccaab16c234f40438d61041e2abc1b8896f227219cc61d915307ba2c147fc8e6f08aa408c76f511b92c619cc61d90a5157612bc869911b0a5a2ad456487eb224e351c4b8897922463bda6b0c96706e625dc36091390e220dc44b78d3d12c62d841ae86730ce219b461d90a522a629ec1ba83df07ae0f746e18aaf083a3bb47fc888d1112195c258907916e6323c76b8ad112f220346b08ebb0ffe24a44b087451e022b646618d66996332c44b14ff986ea454c85283731b863bb489c8d3d0ce6258c20e8aaf12ee1b04362871116c230ec7fc4cb19a8e32c46384ff986e225bc4b183df20f22dcc7fc8e6f12c241860aa90609ff30f7476a845512f23b5c494880b124d295e8698a569f83337c55a81d49a7b44e461d90a522a60dd41ee837306e225dc4b78d3d1f8233cc8668ff89f8334f41b98977227230ec5b0915307ba313c3608963029a3f0452b8fbd21a13f064b1814d21a630a4868caaf0962076c62690231eba41e405e8c98996302e46634d3d9a7a259c1b8913922a60f7c4b1896f187605343c290a51cea39e404381d5203614b48044d3d86e225bc1b98977227230ec5b090a522a60dd469e8cdd189e1b044b180871b6534f689c8c3b07ba34f461490d31b8e2abc6584d3da27230ec8a983dd14ae3ef45578dc719632f940a6896294ab42948a9913906ea0f7452a8c3b06e60dc44bb8fef12de214c7fcce4914ad2aee2568e8715752c1685285291a0e248a5b0d0a522a644e41ba83dd12ca29541b9837112ee3fbc4b7885312c6082c7248a56957708344b44a559b8613d47f74a57895a3ef6852852d08d23ef448d4a9f92d2182c623c9690dea3c2a88dc4ad0a5a30a4804515392a60dcc4bb5139a272254c1b98976a27344e48a98964a27344e44b4837312ee22b41ba83cf0d762ec48a5911b213e317c2948bd0a2a70dd41b98977115a0dc44b7913912d2258c1ae8a7b07be0f3c1eb83dd22a602cc0538e97188e3c1c5d888170c0e34347d480fb142203d483c896701d62a7c52b8921123623c452a8eed15762ffc76e4a5587ae0f7c30380fb153e258c4bb83dd1c92082452a4abb92f225dc4568eed17fe2f4411f82391576321a52bc977115a14b42638a571dda2ffc5b08979190e3b725b0c967116e23c46418f01124e2d845828ff89daf31bc6438b9112f223c46b74a579b86214c25b84ad14ae3ec41048e04988f29ec8a98e97014e02e4059837506e625dc456913912d2258c1ae83df07ae311c360822d219a2f2c635911b1de63ea4294820912ce1be452a4c47a2a602e40598963188e370c76b8243029a08e276bc963029a31d2623d15301660dd41b98977115a44e44b48963079e3bb45ff8f5b188e053411c5153a27225a48a9837112de0dcc4bb88ad06ea0f7c1e783dd1dae32c46218eed1a1a370c429896302d234f4783808701a643440c28245047143460698189030a12b411c8ab521a134f61b8896f10a6370c45683df07ba205c04380d303123924256852d123532c676b913912d2454c1ae837312ee22b453d83df079e0f5c5ff8cb10d7634344b18d3d1e0e181c04380d31f52359c0c28967047208f47e08d0711e22f4269ecbff079e3d6c6238d3d19dd311e1ef83cf07ae357411182131fae318c2948a9f12421fb407d4cb1a2720dc44b7837312ee22b41ba83dd19e635ac88d4ed7a27225a41b98977115a0dd476b8c431762452c353909f19393b5e89c896922a60dc44b7837312ee22b41ba83df0d763b5c0698229044631dc6298cc69daf0dcc4bb913912d2258c68686bb06e225bc1ae88ad14f60dd41ef83cf07ae0f7405e90791dae14b429484c71962311c7768bff198e392c4bc8c871db9311e4b190791b86234442984ad096e062c6438b910472333c6234cb1a0f225a44bb8cb11dda370c42984ad096e062c6438b91047225e46ae8db6996325a45ff8cc719623c1c7e086071acd32c65ff8cb11fad3b5e1b98977017a22b41ef8ed720362482629cbff1dd93b5e1b98977227225a44b18d0d017a41e435d88ad06ea0f3c6838ed718a63bb45ff8cc70442392c77b89791dba2abc6434c5392c6370c0a68ef69daf07f44b14a5592f20f7c1e783d70c0e03ec50880db14aa3b8452b848912f529564bc8a55137a25ec2448edc9c93370c42990d29eb72ffc7ad511b92ee0dd41e78c4317962ec48a588171eb6248289cc37112de0dcc4bb88ad06ea0f7c1e783dd22724334621914b19ba258c10384ad0a5a30a4491891b1eb6205c39b8ec6a27344e40fd8962a27344e41b98977115a0f7c1eb82c722363b1c72486bb12ca258c88182951c32259c493880b0fda30dc76b909718a6053404385e11f8208e289cc3df20e9418611c80311cc9454e1b989771ec6454c1ef8963040e41828a9d1530c1644e28a9c37312ee3d8c8a983df1ae144e61b989771ec60f7c1008ec69ae30804763515386e625dc7b183df0e6e427c4b18207058d3d6e683892b1fad3d8e4b4860b0d8a2f2a7ebc9791a6e2f427b5c9690d721bf47854e6f92e21fac8204e7b9cf625da636cc4112e136863778c53123530be7018962961730ec1038bca9513032454480d2978b25543778c4112e20e6c303812f178a1bbc4aa8c4100b225c25e2c08701e93c9e79389649e4303240698a79151244ca612cb2b184a) (ReplayFast.packedGroup 6 0xe7c1f14a6ba2be14a437584bf12ee1b04113822d14d6288c75a8f3c9447377c37a915494d708b42638a6b15a6288c61d8d5694471bac25f89770d821cdc511915f1fa6455c1634a6b944614a437584bf12ee1b04113822d099229ac7c387371fa61bf437a8ceb12ce2f5c7708a8d1a9d3e1e61d8d5694d712fc4bb86c10dd6131c117852922be288c53587371876292c11682c71f0e458433b866f12c6456c5ef8d8f1dfe11646e54eff8f760dd412786c103aa016c509839f1dfe0f8c521831506360cac60590991c0e25c44b38179036221e433f8ee91eea3c328b0c46520ed3e1e1948f8694d73f4c37e86f512ce44ac5f14a238a521bac25f89770d82089c11684c71e162f2c62386fd1876259c5868ddf1aae44ac5f1515f8dd612fc4bb86c1045a3e648af896f12c610d401b8ef2a2b7258c866915aa2672a6c5479132a2bf12fc4bb86c10dd63e647a781210a52089c11684cb12c6457c5d38ef71446370c67d812d188e33ac6ef802b0232285c704908f14d629744bd515f897e25dc3758f4f024214a43608227098e132c8af812d13fe311c67d8ddf15a6423a8afc4bf12ee1b043758f4f024214a411384c70996310c8478ad31bbe04946234ff78d4600c47fb4f95975a3bdc5ff8dc319f53e660908c3b1f313d3e3608abf1e9e3e528aec9631a8e355a8adc0371de54566064803712c5455e25f89770d821bac61d8bcb1f42258a8aac7371e1630ec1634eff8f820dd41f45149987607ec7824cbb875e0fa25a7cb0d19d52b664b181fd1e79446e74b911b15b12d2e4bb88bb1296310a586c2a31a6e2594382897897b3259c4bc850d1f5b3eb47054dcf9b9e08042328ad3096942ce1b98e509a4700c40644de99ffa0e6c1cf8c3f12e13e367c689629a7704745e7502d996a13241178bdf06ea0fa41d7902d1ab629dc5be83b921820f8c2868d3b1bd207ec6654d3b845e2f7c1ba8a771cb60fa45338227045a13244aa8d3b01922fc46918961063e18d48488dab12e134ee3608b151a7630ec60582c69a472df41ba86c10192033c6c78d23006a3a5c516896f12ca1eac3db8b1921663ad484c50b399d60a1433f8e2b11ee26d436c4de997be0dd4614847512e244a44aa8d3b1b1e2fc44b789610f5630f46074f4f856e0484360894b1a3e2afc4b3870505462592701c9631c063fdc6d54b939726374a75ac2b51876427c5d851458b5e00c44b04ae98f561ebc3d68dbb12dd2afe09082b71e153c9e239845b1a8e2dcc7938abf1ded2b961ba811f07c53e3673f8f54964343846fd4e3789ae083c71b4e279f52259a596c5ad2105443606c81152219430e6838ee0a1f31aec6335105823e44146de835d21f13af61b38ebca20b0f9c1f183671ab5395e63a906f8486034a769cc9f019d42360188037211a25ba58bc05919b52c5637886050e6d3f764bb843b144d2bee01b80cc9ecf321c7058a8d1dc13d2661d8963029a3d246a381751ece313422c8be512ce1be44bc8d3717ad34c6377887b12452b5e4b88acd15ae34c282ed12d12d136be86d8c87139212d25b2c11d1d8d2e4e5c58fcc973f351c6e98ee69ab330ec8638ef29c9b39344b24b23987607ec5e54e17929a2f2c68f8c3b12ce40665f181dc98973a146a390b71759434686889669d1330ec339896300b23a225c4c08706da3ea25a1c967168623d483e4b3383fa053466d4d939b2640541d1808320513e2e4558977214a35c489b4c8b92ee258c2188ec9049a3bda6b8c43112c5392e6a78b6f12ce038c868c8f10df2320a7dec9630ae615d44b7843b1de531c62c08daa99872a1c1b08e54a007400c4b04dab806e36ac4b74db99b72023c03f8e9718c6032a6dcc0c901a602746314daba14200c46d58db895b32dbc74b80af1bfd402e0bd817520153c760188ff99b5639b2658ca1f03a93f866dd836b006e021c5448faf12ce397c6a78fe1146233aa848c57d21213bb61038ec6972f143483e511b813e37fa55dc0d3151244ca79fc03112c5421e7878ee109c6421a6fac0831be93e460238f90a0a3038c82850738f8241ca653cca712c5380670089629b97372c4b14a37946e3cfa65cc03119713fb63398fec9da33b444bb4cb5996a25a28a7d14f12ed3e1e3398f86997f32fc4b44afd81222bf25bbc20916ed380e7018962978b00dc4b14ff390f63fca826d04d12ed28ae0298a2a9e571ecc7954fb58afa3ed273bc87b1ced433645690cca25f1b7c8974d579aae258a7dccfb912492b266f68dde9787254c679514b8ef225bc2178cae9ac321e448d51539bd612d265cd0a1006e32e44b74b2b92ca1bd45954b1b9d662c6c5aa4b619dc226f476e4b2b8cfe2caa52ac43b06de3bf269ec963006e05d42118c74a05b1b6c374902c9833258c0a68c18a27344e461d8c4f227234f44b18673187629545b090a522a60dd41e783dd06e625dc6b0914b17862d1462184af21a614b455a8ac912462f145228f5b01723c2c7ef8f269ac344e469e8b6106ba19cc61d90a522a629ec1ef83d707ba021c6b08abb21a6446c2968967172e3ea26b0c37312ee1b04043896316c235841078eed12c2055411c4eeda2722d8452a8d3d06e625dc3608aaf0ce6258c20e80871ac2083c1ba9153214a370c7768bff19621b141ae8c3b14f60f7c1e783d707ba353c11c8ff9031a223406984b11e3a))) (q (q (ReplayFast.packedGroup 6 0x432c1634b4f9a3e3c2c5a789669cd312fc4bb915f12ca13247348e97016e0e346194e69897e25dc3608a6b099634444b7915f12ca14a43758227045a131c1948e6918fe33bc5ff8cfb1d42258c6e188451a8e2e2c2298b751e763e6470a4f3b9e7612e44b08ad30b52334c6ef4e69897e25dc3758f4f1c2929ae535915f0dd612fc4bb86c1044e08b411784cb1cd233bc5ff907b12de3cf47cc8ed322ad39a664f8f4f019e1f1c3e08a2312dd29ae8af89650a521bac25f8977044e08b4264822f099629ac7a78e6919fa432e74b838d170a25dc7a78c9f0192029c04e8a3f04961b0475a8b251f0e432c512831912de0fa43d58b19226632046fc86890d46258c77b8bf10946258431a90989bf3259c76f829f035625ea69fc41d1ded39a625f8977073e30ca535d15f12ca1bac25f89770d82089c11684c9045e132c5358bff04aa41ec4b7896512ee3a5c73487c1016e432a734c977193e39a4064803712c5432e1c691309cd325dc3608f991f2929ae113915f175a29ac4bc89650a521bac25f84c9045e131c2658e69175a25944bb90cb1a7e3852865c977193e1b048658121016a38bc68f50cb9d2e2e1404e8977193e1b0467e8f87164a0ca44b7907b163222dc344896317e2351c4b08b8b205929ae8af89650dd612fc4bb8227099208bc53590cb193e3a5c08f8c9719fb2f7c4b150cb92ca1b046778f4f21963b4e2ea8ed294d729ac8af89650dd612fc4bb86c1045a08bc2658bff04aa33f483d8dc312de37e47d78f991e7929ae8af89650dd612fc4bb8227045a132411784cb14d625bc84f89bd18fe327c74b8bb3192e2f7c4b14bb392ca26f44bb86c11f323e526fcc3750f820ca46fc8f9919a212bc2958bb29bf31f041ba8b2907ca14ac2a184b6a13f1b045d68eb51aad29ae4b289770d8241ec1ba87bd17fe2eb46638f4f192e3a5a8afc529097e25dc3608227045a132411784c70996457c535896f20f62ffc45d8979213e1bd469b8fd71bf2259c6ef8ceb211e382c5698a5d036628f42448c770f8e0dd40674c7792ee1b0467990cd18ee3bdc4b18209005625ea84fd09f097e25dc26586c114d625bc83d88bb12f2230c4608bff22be14a43758227045a132411784c7195a0dd467990cd109e258c877908f1c163e8462d8b7f17622a8461d8ef31dee30bc6e780b9172605a45698a4f12c218d46ef867f221230d43518ae3228a16d45b88d6711fe2dbc83e8d4f1e3543be4b186c11d6a3bcc77b8c2f141200d452f89611b9e43bc8488a631c06433c4b84a63a28a168c5318971176e43d2531d01f074e118c53150f5a19e0f747249000a1df258c01a90cf12e20e7c8778e03228a43d26e7cf3708ca3e2287ac0fb142228ec87a4cada13e12fc4bb84cb0d8229ac4b7907b117625e44608bff22be14a4375822d045e131c65687c712c633cc866884f1b9e45545e8908f1c163e843028489176230ec1dc8d39073e3bcc77b8a1d1422376a6e7c9631d6a3bcc77b8a0914be373c30586051a720e7c50e83e901f6284451e90fc9b9f093c5c98f0b051a373c4b3867f186a3fdc83e8f0d0b5a2cf4612507ba0f625da656c4bf12ee22ec5ff822f22be033c2948227099232b47708fe117a13b8611784c9097e25dc294915f213e033c0648cad12ce3b8445d8979140e1bac36082271d6a28fc14682a51d4a3a3c899854b1dbe3ed41f18a25035643f27dac52b078e12c2747c39f07d13b8645d897917fe281c1cf80fb142203d451c9133143a382476e82a51d2712244bd4cad897e25dc45d897917fe08bc8af80cf0192281c29486c1044e08b426484c7195a2f448478e0b14820eac6ad83b509163a5c517809f22123a4c7898963006a069c4bd4cad8cfe12fc4bb88c3118208bc8af80cf14d625bc29486eb0d8208b426484c709963ad451f8253195a3b8467987b70f7a3e1c7478e2b1f6a25845f889629f6b16bc8168fb50d4618d46f7846519061b644da81da9bdf2d745b48dbf1bde3ff46da4ee1917625e45ff80c9019e1b046e1884f1dee258c5c980352212027c0578d5b16de3b7464b838d08f212243038a111c0d32b6117915f019e094c25f89770d821bac75a867f117625e446080c9213e29ac4b7822d0992131c2658f0b051a32b467990cd109e3bdc4b18c2f1b9e2e4c4b08ff7186a41f42da8c25167a3c32656c8bb12f20a3433f88c31182033c36087b70f7a3e1c7158cad1e1a2dac816896117e2258a816c5af1ca61a8a84fca6b12de457c29486eb097e25dc3608227099208bc2658d1110a633d466e80cf19f61edc3d587bd17fe230445d89791f0e427c81689610b5e37e47859155051a259c33f8e2b0d46320c7868b6b1ca537e64bc86f51a6e3f5c7f0d13319d540b65f88962a13f0e7c11784c922be132c25f89770d8229ac4b78cf51a22033c66e87bd10a633ec45d89791f0e032446087ab0f6e14a4375822707c60fa48998963228a427c81689670cfe38ac7f086a2a13f1c5c37a909f19d53f8625f897717e225848168e531b323c327c3c39f01f644cc1f45159993e4562535ca6b22be14a437584bf12ee1b04113822d045e258c7c38fe118763cf27f0c96312ee1b045d882071e793e1e7c387170dea427c4b38ceb1fc2397c3058d3901de37e27c3c6071445359e5c28a730726397c5b88d670d063c32511c32906e2) (ReplayFast.packedGroup 6 0x16740458053186232bc07f514b81c2353c5e98d2b89aa3b2a666c38f072e014c07f80e104d2353c5e98d5f1b1a118422b814b16e6106426d8eca9f3b039c6ad8b6f1d4313545e84caf81c62f847fa8dbc9f6f23dc4778fb694cb11cc5f1503f916618fc81f4cf18e7a2cba665c6e112cd42063a290809493356c76e4ab388a611745b94f098d723c22754cbff1176289a601ca8f16dd3d4e7a9837112de1de44b88469025a021c6018ea91ea60f741b8896f0f0a206c40f8201096212b46e1897718a23b1c4b286bb19223fbc5598b951492321a7a9cea912ee300c0968f53199633c435d8963040e3b1a665cccb1f6533c66788a65040232bc0a68962995f04b41638fd3065e3aa44bb80871036207c40a8c8d1922370c65790d31235363e86690d29ea7300c4b28295025a258c10382c699e33aa460180871036207c3c28cf10efe25c47a98962999708043708ccb12cd3d4e0968f5312de25dc01b8da71b1e3a844b28e97072a0b247ce8ccd219a1b140fd8d2a9d4325bc0968d8f12ee1af44bb8bdd20ba05346484f5387160eac1f64ea99d521e144b7896308763d22754c32f1d520dcc601881f102a04b410082c7051a259c6b88f53095a3a842574d71a14a12fc8044b478dba2d1a750c4990a8a141a754c81f102a04b47bd502b82c240ac1184c038402207c4068c031d52021c0968ec71d42259c6b88efb22961bc460f8d3312e21dfc3bc896f16be306c2308b9120d7085c8354d33873634ca8a5c815229604b4601881f101a3aa476389791d42259c6b88efb1aca29ac8528087065e22747a99137095e32344538f2f156e12b27a9c43112c535966148899065e434c2588dc7084a11fc797888317c635926b8c979180604b41638ea112ce0a1c4b2837317fe22ec6b88a269c732c5c4b8514b9d42259c096881f101a300c75482c706e612fc8a58e391ea5452e60184bf17ce452c75389709d4325e44788c03102a207c4068ea9025a3b1c75084bf06e630dc5ff90b90a0d3a864bc88f10dc224846cf8c369d5304b47e982c703f6258a601cc031d52313a601cc031d4225944bc881f102a04b4872896711e21b847bd891ea1cb04b4100910298073a844b2812d1806440c103896296133a5c8998b089807259c5328c031d4225944bb8979010e206c40f812d0df243946798f8b184e3972872c80d103e1b14360896320f2363c4b7832f0ef21e148728971040e433c2148ed6980725dc4bc8087101a207c0968dc318061be479d8caf0d8a23444b18efb1856363c44d90cf17f932be6e1881f104204b48aa8737056a22848678caf12e13cee36f839f1a6632bc4b84c039856313a750cea112ee25e440d8b9d12c61aec6014ea19b863a844b7832f0ef21e144b88c0512c53a866e18f48969725dc35d8b4a96bb246c5ae89209867248450089229f8f047c7e34cdf958207545568cdea197214c4b7803712c540b661d86731d8d3d264b181fb18313e5602d857d010e03d2843cdc311b23bf28acc96316463f0477b4ce58df233925a7c1fd08f212d2535c9591235424633986e70e6d3e8e2778251019d39a67348969023a3e8a844c2952112259264fc96912ee38fc7668965051a327c4bc4b098a2a33aa7d1c9631cd23bb44b44f519ea23e8a5cbcbe7172d327e4a48e7aa1071ef44b74c3d987a420a734c4bf12ee25547344c7f92ca31fc4de8cc69e9f0d7465d515b9efa375284ec961175e283484e515f86ea047c1f44f87823e3e1c0674b6b92f22aac2848e0a9bcb259c37a867f1bca2dac7864adb910e2b6a734c96303fa12fc4bb86c11cd208b48af915b12dd457e4b1915f12ca131c25f89770d8239a4866822d1dee351c5c581751de63d3c2658c431eda33cc29486eb044e132411788531542114c64f8c2f006a25847298b09228a351c2298169096a3ec41cf8a1101f628ec6904c9f92c6259477b8d4708a62e2c0ba8ef317fe1b0467789631d2e30bc4b08e53161216d464f4b0992c21a8c6698b0912ce34548488be4993f2e145ff91450b462dc41c988b901f644cc5e84f4f899612fc4bb86c11cd2310c5ff90cd22be1bac113822d1e9e3e6467780b51de539a673484bf12ee327c535915f12ca1bac3608227045a08bc26384cb169e1ef440e896f22b23d3c7cc812d210e330478589631f2a3d2412a8afa969f39a425f8977193e457c4b285290dd61b0411384c9045e131c2658963169e421c8ac80cf17e225bc74b896120f61edc3d58c9717fe25e445b902d12ce30245d68ddf035a351a816cc9712f22e145b8838d0d823e1c71583e90d120eb437c902d21a22ec44768e39040e0b1a843c121025a2f2a5a7c96314d6457c4b286eb097e25dc3608227045a131c2658c3b0ce62d3c0908f4f025a04640958f951e1605a46a38175189a116466f81db17ca284c4b38d210df225e41da9086969f29ac61d89631cd212fc4bb8c9f22be259429486eb0d82089c11684c9045e131c2659159019e03245f8896f1d2e00d44b0907b0f6e1eac5c2838d192e2dc44bc88b7169e1c5c865896718663e546ef81ad1a8d30ce4b38e97071a0a7c1f4913307523b7c0d58e04a197168c4bc84c909961a243518e5311f6223c6b7914707d12d3e25f8977193e13248af8965045e39a40678e97192e25e426586c1071a08b461d85290dd6089c1f49133169e)) (q (ReplayFast.packedGroup 6 0x2784657869d0b4e16a44b0808b1d56014c7be8c1b023e30c260dc969128e306c750843112c53a861cb8ffd12c2014c64a90ef123a2dc46838b831d42057470f8a35145a075479b81dd08c23c447aa89650cfe36247868dfb03522ffc7054f11a1c21bd45eb8ad31e21306e60d843112c5357e6af8d5515aa3cb260dca3b12d234d41cb896100a6306c64a90ef16e22e0c6de815d03aa3cdc0ee8cff19ee118452d8bbd05ca3c8c7aa82ae985b30b40fe89629db326fc76e4c2d8b4e259c6c5859d0b5a1a744b48aff128e25642d4808b1d5630b476c4dbf967236fa76cc967023e3b62506c02914193be64b1896108f212242a2897b1df23b2c0148ab91769454e0e891529793122418c84ae976b258c5d38baf1c0e293c18c8e109db33df407380e117a60364072888912c203d487f8e8d1ffa36f41978329065a0c641e3891d170613544b78d0716e23a8476e8b39054a3b644bd873f1bd62ed2755c96915fe251c4ac8d8b195e1a742d489610b4e022c0298f7d1d562f247c989bf0a2e09e40ec8d8d08c2052c6f58aad1e5a12bc26983d11e1d3e4e554826903b2363422b8461029637ac5568f2d095e134c1e88edc9793022c2d385a912c2014c7be80e121d230c487f84d5075e3ff448e8d0715523b74134849b03b13aae0298c29192a10647554aff9b16278434e89690b4e16a40458c331a0e2bfc4788bc918763ad47cc8bcb1762182c87086f517ae2f4424f83b921fe122c244896100a6080c6f58f7d1466037c7c98b67175d2f2634e8bc91bd2047c6184bc98b52258434e8bc9023e30c25e4c053216a30a40ae81d4941b2e9c5068bae95ff259c57f869d1866341c4f089690b5225842d3808b00a63df40708bc91d6a3e647508c3097932f242188962979316a44b0869d1b1632bc64a90b5023e30c2554caa908c22f22554caad15522ada57fc69d186616742d688ef023e2dc45c190e89b1725a434e89e10b5a16744bc89471b162bfc4bb4d8b92d225e44a389e10d3a362c85288ab1caa30ec5d88bf70df23c7c8ac89669cab362c4b48979128e1a744f090531caa347c47881211c2630c272ac8ab214a39544b34f7d9efa03fa72ad15917ee3c7a556cbe3155a052c6c651598b52258402985a701160d6c1b290e91a9e3df64d480f6a0a722cc4558693214a32bc34e85a912c230a444489091abe355402981d502c6414c4b386f91ef9414e82981ad17c63cb425a8ac31d960d6c1ed90e89b1725a44bc89470d3a27842d6859d186623c4477896716e22e0c6c58f9921d1362e4bc8969128e1a742d489611b1642d408f8c30997b258c77b898919792ab65f18b7308ae07626c5cc291112014c0ae81d495ff22ac89ed14f227a30ca6b2c20119292d665c98ee4992b30a444484b51bd6309602981d49793058c0ea4e259c4a25da896c97706de3f72877c8f70fc624725afceb9059e356a657ccaf16be43bc6578957024a44b44b150ef995e43bc5e48979051a259c14a89650cfe21e47e981250d3a27842d6859d20fe2dc46128d89170632545ac8c3112ce169c0458ffd072e38d46b288b316ea30b457f80ff1c3e3c325e4c879195e04944a28bc912ce23c46c58c30979332bc43c81250d3a43bc1438c3112ca25147e989e10b5a167471a8d8b0d263edc5b88d89179132be87789691a6a1a742d4896113c2169c0458957157e2ec43398053186203fc6748a631c6a09a48528693115622cc4b38caf1e1a2f54556913694c730ec0ee814f12c52f264638dfaa1df43bc4ab8bc91d8943be616808b0b4e43bc1cf811f01e943de09289690dce19cc5e650efa1de169c04590f71ffa047c07a50f79a0e21e448f869b12493a864bc83971d4236f267fc961146633fa50acd7f197d3c6e0148ba6a1df30b4877839f0b4e022c08f80f49c2f3dac70b8e8512c943be87788791e36049450a8ffd1861285637589570b5225844f085a70b5a1674045891f1236429434988ab00a625dc07a80ff071e0e5c7fa8f9d12f228544b38bff09ae1354870896521ee37ea78dd0ef10f2047c78d4acd83aa07745668963034a298c81d915922563bda78dcf1b1ffa30c2590cd211ded3c6e37589570b5225844f085a70b5a1674045891f1236429434988ab00a625dc78d81210b8e03d407f838f072e3fd44bc8f9d12ce28545ff84d716413e764bc80e11f393a866ad8ea09e3725dc375895717963c2c4b18c3b0ce633a40a781dd159a3c6c4d480f714c6259c47890e117a20f3472a4a6392ee039c07081a517a640ec77e4f1b92ee03d407f838f072e3fd44bc8f1b12ce438450aca151ca93c6e4bb81a52076452a7fac8ef1fea392a6b3c14f1de52b8e3738cc0a213453c5b850ef92d204747624cad874e344a63bc63b0c5e2dd264dc6f319353b5618f8ed4976705345f2509f8862081c25a4df99d76340c1898fe69903083c67ec0870471455e0ab8bf89da71ef466e4bfd80b20762615c14d162d35264b3821912ce03846754d979b2e36f46a44d97875e365a79dc31f21a53b5e6ad8f9a9a3b25a43708d1c984f00e477950e586220c844bd4a4783aa07645239022978725dc3de8bc2a17325540928df29d4f0e7c0804ab789a6382a6b2c8f5123d306e02b90d988d20c7c86c4b5f824a0e7c6184d33824a0e6c6184c1f9b5e25e2657c9670dc616a44b085ad0b4e) (ReplayFast.packedGroup 6 0x380645d907a974725e46b78efb11de231c5b84d0592ee3b546828d4e948b00ac05380d299e325c42d18cf09b4b1fac6d250839b8610d48418ba09fcf3f9c4bd80e51a2d36164b1896f1b0a00dc1658a449dab0d841b68d4e9b0b25bc01b8d8494c7308425a8971185244f25b5c48b09123f9a551caa316d52f4e5e98962a1830e3c8604ce19c0e3bda8a7c11f077202646de83e897a7351c64c4ff99a463fe40644bf792ee10c489b4d8b811616a42d389611b1625c402a8bf717a625a25fbc6eb17ed437656b8b7297ef2fdc2d489611b1625c402a85a701162f4a5fbcbf712ee16a44b08d8b12e201544f085a70b5a1674045896921ba25e44a5914f19c211d4531906299c3362c4b8808b0b5216742d685a713c22fdc86e897912ee25a44a5914f074e258402a846319c225bc3e380f51f32433c6e18ba0a29f25dc4b4894b12c225c402a88ab229e2dc447789211ffa047c07a50dd8116362c4b885a912c2015486e8bf712ee27844558ed51a22258c4b7814f1ea13b565fb90dd13c2022c2d38d8b0b5225dc4b8896100aa44045e58c3b063e258c76a8aa51c22051c7a8896f0f8e2e8c6e18971180a258a86ec96917ee25544bb4bf797ee16a44b08d8b12e201542d3808b17a5344e090860b1d8d2fde5fb8d1312d234d44f086eb0ba23c2a5fbcbf712ae25a2689cd130b5225846c5897100aa27842d385ad0b3a022c86e8bd31c012b2656489669c0325444b0805512d21bac7009101197e258c70b8a14a20304848804a1592d21bac50a896100aa254470088ab029e3d4485381d512de354c22d847310a61f1c5b888eb17fe230c6258964a1bb362c86e4bd3824a43aa86ed0dd12c538064b48f9922030e6c07a4a15942a25a286ec431180a25c2699c7e111de2492689cd131b1634cc4b84b3795362cdc5b74ec99d9229ec51350c792d2182c4a78f6a998333044b44ce199c225c2660c60b1981385e0a78e6a94c733a45e74d139a2607f44b150f7a1ee25a286cc45b08e63d52689c9630862344a727ca371c9d344e6c5896913c2344c86c89570dd617444b48f0b21c2378286cc97108d2424c4b150f7928e32125fbc96317ee362c60289709a2725a437585a912c2362c4b8805513c2169c045839b01ea04846898947179e3e647b5896521ee43646748a6308e6070470b50f78dd63e6487b90c721ba258c8808e009a27259c2d489611b1625c402a808b0b4e0e6c07a89690dd627844bc8d1301ce03845e98aab1f32256418f83eb1b8a356a555c96712c20e6c689897900aa03d409089690dd62aac86c8957179e258c531814f04f22b32555c96712c20e6c02a80f5022a048c4b490f721ba2fdc18f8daf1556329287bc95721ed2e0e1ba87c1144d30c678a8a5119d53c6e496907c9af7134c26a8be31af5339e0298ce69f23047c5114adb8c6e2b6a506c2a912f532964b18961179212bc652848b141a2c7c7c88f1a9b17362c1cf811f18612e1e5c38b7299cf07f46734e019c023d52506cf7d141a03944bd4fb791ee354285cc3d521a542262348ea2980b0c7c6024df38f7e1de4412510992a63102756c96912aa35fc5e5513d8fd629aa86ec31f21b928364b18a0d12c132be4a388f11865362e34e89e10b5a16746c58125195e25dc4558201227a25e47568889221237cc8448c0b21de259a756c59d0b5a278434e8caf12ee22ac89e89790b52362c100812512c230c47fe8ead216a247485c8fb721113ab66148eaca27b25dc4a1913ca21316742d689e10d3a32bc4bb88ab221225e46c5812512aa43ec84482c6a21325dc4a190fb221132be657843112c532be6c582011b1604947638caf1b16049434e85a912c227845c190a50d2622ac459905312f231444b28ccd220e259c37a8b43224232f45ff8e4ca20f0494146910712c533364bc8ccd22b2259a829cb830d26362c092869d20a6251c2d489610b4e16b42ce808b00a630c47be838f072e3fd47094b83995e362c092869d0b5225844f085ad0b3a2e0c4bc8d6518a22594874896721de1bd433f8b711b1237ec5ff88c31bc143a64bc8d8b024a0a341634b839b16049434e85ad0b3a251c61988f111de259c5b88b8321d1362e34e85a912c227842d6859d12d2362c616897712aa22ac6198d071d9632546e18ba31752173c3e387ad17fe24b4785896f16e234d42138d5321f6382c6148d549d9707f44b14c95985a25dc455869d12d225546c58caf0b52258464a90b5023e30c2616c6a11859456604585a70b5225840298f7d13c216b48ac80f51d962ffc26b90e112ca2f848544ecb872e0e3c0298ecb06b6379c1ea83c51c9612b425784611bd607745ea8d2b9e1a3c0c6838fd6a2b3456469590e8999b022c2d385a912c2014c7be80e721d230c46668a6d09aa0ebc554914b1e1e12646af4aff89de3b72616cc2d03fa258a616c11f18593aae26b8a26946f036c51b4c2d8b5a167434e8c2d1d5622248778b7117062784657896917ee2bfc4aa89471b1616a44b085a70116014c8a98c311efa3ff46de891d01ae28d451980df1a0e2ebc52d8ef908ae11840e38c1b1e26258c7aa8dd31655306e70584d316e53be625684b5065a0c64245897b0052258a52dc96112d22fdc8a98a5b08ae11844b18f551656374c65e4a5b895a077c25a832d07aa296c77c4eab985a2bfc6c5859d0b5a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f043da9073170613045ff8c0d2096321c5b98457096930364b4860b0d7225e437e8f6b181a44847a94d87823e258c61189690c1607f44b38fe90862361c4bc8f6b0de21bbc81c8c2b098205345d28f371bce3c644b0805b155a25bc8008c291f112ab64b18431029a3cdc6e54d879fd210c46c386f10dde2ab483b814d095e12d44b78f19065e30a473c4d8788623884821823102ae36bc6438971095e298c1ee832912c2421c7d34e21a14a13046438a629847259c4b18fe90862081c6118e211ffa1fb43f087eb0fd225c46108d870f7e41cc5c1896f09822b0c5da4d87840e10c46108d890d72344c7f4811d1f26425c1638d8704ce34d44b08ab9046a175c260859b17222e8a710cc2312c6081c4b384311c421ed45c18bff023a3a5635c82c722060a3469a8c0d1ea737ec7588ba49c43047410384311ef60b1c55b89611c42081c68982c7051a25e47bd8ab712c23d4c69a86b90bae16f42db8e951b1230346cf8d329d2b081c7bd82c7156e258474a90a520713a566d08e9518561d1c4b84f538b3616ac60e8f52956f410c6e686ef21cd308e4b18207023a3b1a55cc431184200e42b98e41157225ba6ffc28d161a37fa6e6cdcd02ba308a6ffc97912ca22ec4548b95181a37fa5a6cb4d16e93eb64b39057047209cc1328fac955b41ac643905782be13041184f93851a0b1a5f4cffd0fd62fa44b84f539ea6209283bd07708ae11841948f92a0ef41dc82b8427065212b282bc48120ae2f92632d0bd12c13e4e6438f9316e529fe07f8a7f01e93ec67d8897b090a3192523c05908d2291a7c9c41b095d36365f18d8c976b2dcc55cc45519653c8e0df80fe977b2a140674b4392ee1aec7694c3d8c0e30b2762ce1f01f53cb68528f2c9e4f3c9c4b15061a0c2258a50ac7ed142937e66fc897096132c244b35155a2aa3b12719c9431c65420e3609082a2031814880514f8146453a587cb0f18793d9e7b3897899cb25346724b8986c22e22649cc9312d1343e6878968969330ec5a44a33946625a287cd0f912d1311e62389689f6f1b947db4eab9d5625da596c7b916592b963de8ae49b6b04846da4b4196822d0a67bc1210c2133fe61d867a987316ac61c4c9d993a25925bbc11b16ed448637591209d973b2c4b4503f90e640fa613cc3b184d28a65148cfe96c32d844bc510d854e4432843d0a5210d2afe69a8abe9ddb3bb44b4504ba09625da795c5b51e553cb64bb89631da62f7c4b790cd183135863788d6099bf318c80650dd9a7a43726b0c7f71ac1324e37a86e117613ef64b18673187600e47de8ef3192625840298cde95ab36f47d44f11829a025426182309d4336242eb4f138dea3c4a50dc8ef14352cae5338d209e271b847654c1b95de17fa5bdc60516f625c2632c47d16e5286e3f189249a073ff44924c398f7630e2687c60521893f8e6d991211fc6259a56bc97100b2258c0a6885315ae25bc16584731a1e340c0ef830f1436319256bc97112c6370c4298ef712de312c56b8d469df340244b34b498cb206c40ed4ad792e2016456b8b4894b7048408e8f04a1d701648754a338de231aa823c273208d31a661481d4981b25e42db8d89183a30328a4d14913ee2c8a65fc05903aa11cc85b5033815640ca7a8c96100aa3d426cecd9d16dd29be5378037197e01ec6344fe9828a085c11c4d5f8f62357a538c48f12f534be01b80851a5e414a537ca6f14e202247f45153948225ea571c9690c161afc5714b7780a22dda62ec9690d6a31727eacfd512ed41be4b1808702aa00c464c906f19f9357e3f48fea9e1f181c3f6914b8afa17fa6ffceb11bfd409e7fe9026a1ef25a437090f6955305345fc4a6d86ee3b5470b896e97ab21b44408b749bd71b846574e139732384c7d489711ffa30fa6b9c15f098e08c288ec97716e244746b94c2582ba3092725c7bd12de0dd45ef814d15f610d401b8dd50236044c73e84b3033a068418b8a0f12f5379e02980ff04e23632854ca1512352f8661d815d18492a4e5498a9b01f52cfe59f89649aab1b9447889269753370c8658e56992b022c7fe85fb0fd625c402c8c5501ed3b2e5d889e51e0d30b643c8e7712e209c480f50e9a072406c8734d6592c6053463a82430471384e5cc90289a3b3f948898d1ca07b213c81e4e0192ee1aec7004abb8d76091c8668ef6953b3afc0808d0f153a2ee416a803115753fd67588d5d228545660908f069c9b21e489e51218dc236cc4b34b7b80b2440278ccc5501fd2a2680f8a3512c609c413a80e501b2099c5448f1901e9411e4bc821904ca411c5e84eef92ee2a847774e6f92e222247374a89932e405480f8b7715122a1c072827101b2099c0c2818d00562f445bd902509653c66028896305f20bf418982fb1e32381c6518b7b005637e2883d13d12e141f67fe8e9c9dd73bac83e8657207933360a68238a0a7397c7f44ca59ef22582623c6bb188d3de601b90a121963de44b74ce980a633a2566c9690d822f2a6e2c9690d822ec25d3c05312c6053c0188d6719be2e9a6b3c9630062359a555c121023a3c2a63ac963195626bc63a4c4b88e6116c6a350a792c632ac77981511a8d4066210842b210a4062769ced312ed28567fe87eb01ea01644b84e178f0a407c07f897110f239e25d1c979183a2e8a65fcfaf013a3fa2663c11d12d1327664e89bb198d) (ReplayFast.packedGroup 6 0x21c0928e94985b258c4b4811d20b9436e4b190db214a2aa286dd0db212e258c76389671fde30b45ca8c3b0ce62e3c0a68f111f7a325448d870d1d4225c4744805908e6116c0ee905520322dcc7798ef7158e02fc5d282191d6209940638fb91d522e7a750cc3b0ce605343bf8b5b174e2fac4b04c958fc21fa464a8ea0972b258c7638b9521da07f45c750ed985a436c8768f050dfa259c5868963212e3b1c861897100b22cca861c9790efe1fac4528825124a12341dd90c2a1db258c0a6909721b63b1c4b38fe703f643b44b8805919b543b63bf87eb114a20944928125125e43b25cacc2d12c6425c7f78ec70dde10c46608087172930b64b18969023a417262bc05912c605344b38ba504ca11a40ef50db92c60484305905ca12f258c7638dc3212e30ec44f88a11f7619cc0a68aa918323bdc779896f219639e47e08ac71bc1425e84b90a51552258a84bc96712c6425c0438ec71f762e940a68dc321b6315c5ce8f0517961bf437886ef185a44247698fc712dd30b608f8c2ca213258c55484c312ce384c0438ba5043244243f5897100b22cca5cec1fb1ef5315e0438d3504ce3c1439b8a5b1e921bc470b896ea1b7259c4b19097010e3b1c7dd8aa90242436c0fe8f2ca1b7181c0908aa9010e370c80b84c321b625bc8658e171d5e353a84bc963212e05347638d1115b225ba84bcfbb0c16370c4b18ec712ce425c7828bcb161a1bf437886ef029a021c7098fe9174a315c4b382191e222e748844c579ffa1fac80d8971018a016462b8c751a2e2dcc13a912aa21325e44928fb91a0e35ea7dcc979124a341c6ad8bd0973b05343788b8f1cee06f45ce5097810e3eec6e18b9592ce2e54146896303f63dea5cac9671d8e258c4bc86fd162a05345d281fb1de600dc08e8f7b12de099c70b4fe783f62e3a8a8c4690596057c2138c88a1b704843038a6d01912e761388f7c9ef704741634d7b9af6259a763c0871d8d35f64b2897709be35f45134ec792c6259c7638db312c9308e06c82a119d5305660a8bb09d8f3b1c611897712c6259c7f48f7b0fd63eec4b886bb18561bbc5ce881117be04743de8f0b12de1bf421a831d21b625e25cec7eb12e230ac3778b7712ee1aec3f68ffd1fd22e744bc8a1502262afc8a8815708522a9477b8ef3184229a4504848b1fcd3e4e08e8f92973b1bbc4bb86bb16961bf45ce8b951556425c13382c69ef7259c4b18c231d8e25dc7dd8f7b029a38fc3de8f3d12dd38fe5d28977029a323481c86bb1fd243345a58c4317fe38fc23084ad1baa099413983d317a138fe4bc8f371c220f4c76c4f7b984625dc4b18f7b023e2f7a7bdcc2312ee258c7638fbb0dde3dec0ab842908c232342568c41063e25c27bdc96712c6308c76389771f763dec5ce89790dde1aec71f8f0b161a3ee271fc97912ce258c7f48c87184625dc35d8ec71c7e048430391091842370c20e90cd19222dcc11a912308aa2a22884c6ef221225c25cec6ef12ee1aec7f48b4b0dfa2e7445d8ccd214a32344538aab1e16370c758820f2086055c3038ee712c22e4c6558037006a00ac4b78e6f203e308407280d91f613dee7dd86ef222229ac85290389c7f3fa44bb86bd0f82344c71f8f7b0fc21fac3f4897118561bbc83b89791be63c2c5869151063e2a928a8cc8722a236ba6f9c28d023a0b1a83bc977169642ac5ca4f7b92ee1af46898fe91ef630ac0a69039174a25c46468e7b1a9a25e483b896f1be60eec76c8461099a411c6ea4ed992f2321c76c8c789ef725dc35e8e3f1a261f043778f7b1ed63c2c4bc8b0d1f72055c2148461191a12b46208fd89f733fa44bb8c871f72429482189611bfe454620e915116e6145c8474dff895e30841948e6f12dd3dee4bb86bd1c7e1bbc0928f7b058e440c6ff8a6a9c7f25dc4b48e3f1d9a37fc64f4ec783fa258a7dcc97718863ee4683908ea213053464691089847258c4b38c23023e3b1a659cc2112de0ddc65984551b09372e5b98dcb12de442c5638ef69d8f384c0fe8fe908623b1c7fe87ed0fd6284407a8b8901f625c402880cf019203646108a071f61384e0ab84c117f13b1e80b896f1d8e07f44b484311c26415c0a690391e6e42948498dc114c5424e82b8431029a3cdc61589710ef21bc478c8e7918523e22709d01712de3b1c0fe89691fd210c43778e130c0e424c8218bf912c2055c7378daf12f21bf478586bb17ed424e4b486ef214a439c6208c29212625c2709d01712de3b1c0fe89691fd210c4709904317f225840ab8e6f18422ddc80f80e501b23b547d88a8780560322709c6ef214a130c71090e72052384c4bc8a7306c22a1c75786fd019e3aa488586bb1c6602bc7788b0122353d9e13a8f66a15b405c4b789690dde2ec478386bb0c0e3abc81490431dfa25841b690aca05342942618c41205225c2763c11d202e25bc7638207023a0b1c1458fe908623ff43f687eb142203d45c4909712e201447178267184200ac11a84c11f613b1e103811d1f260b1c7639111156e258483990411856053480090af00b63c62820cec7156e258469a8fe908621bbc82090e714d6308411a8bf92056099c0ab901f172215f46c38ba30b3e306c68a4d8791522fda839c72121d1308e4b389631fd210c461189690c1607f48398d870fd625c461586ef1ed625e471091571b5d41ce0fe843106ea)) (q (ReplayFast.packedGroup 6 0x25947f38aaf212e1b8480d8f832012248461488f11a0e25e46478c8707a62d82711cfe721ce2b5c27b8dc3214a425c76386e112c62e3c49188f112f2388c08e8c5112ca2d0c7f7896f06ea1f046dd4e23a12e3b1c37090e71c4619cc0438e9b02423c1c69a8963188e25948528fe7171e248c4788a6b1ffa2c14726897115ae2abc27b8dc3029a016467e8f831cc63c9c0ef90dd12de1ef46298e0a9c47258c84b8ec70dc242947f38e4d185625c274dd0971d8e258c74d8fe795ae26c44b14ad7a12e3b1c3708ad71fce388c1f08a569c473f9c56b812112c6388c0a690a521ce425c76386e11c9a25c402c81d5023a0534623896518963bda7f3c1fd12c52b5e71190a5212e3b1c3708ad7156229ac043901a95af2b5c4b18e23029a3f9c85290e7212e3b1c3708e9b14c6295c79b8c2b093625c40ed81d5227a22046578c3314ba01244bc8d0721163cec55280870d762f7c11c8e3f1eda29445ea8f9f1de63bdc55d8645036a00ac0be8f29036d3cee3628d4d17a60f4c7eb4aa592c6259485290971d8e1b847118ad7029a298c52b849b03aa012402781db14ba29a40438e052272033a74dd0a50dc22e3c535808720352b5e0fe896298ff1aec6494e23823e388c3338c7e97a7182c3628f0a98ff3b1c85290970dc229ac043901a9c47425c76386e1214a31044b88e2318fe21ec18f90d298ff31fc0908e23212e3b1c37090a51882439c4b18b0514d63f947fe897917a6047487c8f0712ca34d4089811b029a306456b8ef719fa25bc1228e9b091a2f5a5e9d0a5212e3f944bc8ec70dc231fc7118c4112e2439c4b18a6317a60c7c5524bd3a14a3f944bc811d21f22f4a63fce23212e3b1c37090a5188225c463f887b063e434a63fd0971d8e1b848528a6b010e406a5e9c96508f2321c2408e7f1a8e2f4c10880b518fd388e0fe89629fcf258c2608fe71c46053479d8c29171e3cdc7c44f3b92c6388c7f390a5212e3b1c370913d185625c2711ce231fce429484b8ec70dc2310433989711e76347476390a51fce425c3708e230ce6298c620897121ce13e426089631ae22fbc7f28ffd11ea25e4710847909022dfc7c68e4112ca00c465986bb188e25843de8db5154223ac73688c10e862dd268ecec7214a3f9c84b86e11c4619cc4b187250e5234744bc80871ef9388e7f38963214a425c76386e11c460534874915912f2021c11c8d6318522e3c0ed8a511c41358e84b8ec70dc2258c89e8c2b12e143a6874811d20e943a64b190971d8e1b8408e808721d1388e7f384c121ce3b1c84b8e231ac630a4441887b096a2ddc4bc8f2f21ee235c6674b7792c6425c76386e121ce388c8528c4112e2358c43d8b7718523f9c25a90f912ca13c4260911f091634d45cc4d63a12e3b1c37090e71c4643e485284f10982258c5828fe51ac625e469a911517ad388e88890971ae2021c08e901a9fcf07f44b14b99a12e3b1c37090e71ec6021c4418c29214a31044b884f90986258c7838bb10242236c46e8e2d1b762e640678a45201a00e44b78fe70142388c1c88df921022d541978ff316d63afa6b1d0971d8e1b8404389631e0e048487450e792c625dc21890e6a2b31b8437c91591ac5439e8738c2912c640a45c784ad18aa0f7477e4c5592ee130481490e71852258c62a814d171e3cdc7c44c55a1ce30a4814887b11123a8c4b8502983fa258a6b1c6e111e2358c043901a9fcf130c37089790df223c47838fe71ac620248148ffd206e016461a80fd20a23c02873c11f12c625dc84b8ec70dc2021c8744f7d886229347104ec792d204947634c3d8dca19647864a4d828a08e45268ef69d8f41744b1509792ce258c84b8fbb1d8e25dc35d8965010e36ca763c9631d8e259c4b2814d19013b1e4b389631d8e30f45c78fbb212e021c0a68b5b17f225bc3c28f7d0e3219cc8738ffd0fda39e462a8d169efb425c7dd8963029a2fe426189f11efa3f9c08f8e169efb258c7dd90971d8e30f45c780870e3a04748744c3d83fa258a7f3c6070de23c1a70bc967212e3eec35c808712c6405c4b786bb1d8e10c47578d4f1c2d425e4b1909712ca259c0438db2a12f258c7638967010e3eec84b8879171e3f9c4b88c3b00b205345d28e7704e230f45e586f11ef930f60908c3ca12f259c4b180871f763b1c84b8c3b0ce62aa486d8e13023e3cb2709c087174a3ac40a68e1316b625bc3c28e7903ba42dc132827308422e7477b8ef3158e44ac37e900b1e16289c37880c314d9436e5548c3b010e048438f90e91e59425e4b180871f76425c86d8977029a324408f8bdea1b7259c4b190db1f7641cc69d86f10dde2aa48528dcd1e0a2c3437e91089b9b258c0a6808712ce07ec08e8b9d20363c6480b8dcd18ae016c8014d3b97961cdc69d8b0d040e0b1a839c96312ce436c0438fbb1d8e0484303901712de1e148398087029a07f473c8f18a0e7258c86d80870242405c4b789671f76181c2188e131fd241cc8568b0d0dfa30b48528af7046a25847378059203e3d9c6c94c2d8dde181c09090a8a0e7258c0438fbb024241ca86dd0db0f8225dc4b187bf12de10ec6168c3b183130b661690db0f8225dc4b183750f7e25bc21d8efd098613047ee89e712ce3a547828b0d0dfa25e482684d51af62f8c28c8d9c9d2b258c4b390db06ea1f043df896f1fba30b40fd8bff0f6a) (ReplayFast.packedGroup 6 0x2a4c8998bbd16dd2d9623c8dc09d8f3b1c4ac896912c6081c5b2896895f71b748708eca9d8f3b1c57d8977097e2aa44b1502da05a19cc6634cc3998625da72ecd0512cd2bee57d8962a0c71b9447a8da498d71bb463550c592d2181c8624a91951e2a447eb4afb95522bec4b390631cba1af476390a5097e131c6a68e7b12f2143465a828d1f42382c61880ed1fd132d676390631cba1af457d84c70f82398485284bf1a9a39ec4b38979196a2f6428684c912d234dc78589eb1e0934de4bc8d351fae35246ad4bd992f2259c0a68bd903fa119469b828d17ca3c14451908a996b04843058cb495f72bec043903895f7418c72e86bd15f62a7c08e8e5d1d8e12fc83190a51cf61af46a687c1219a2bec54f82071a263bb45a38f99028a293405f8ef29f3325e42638c47190e149c25783d31db92bee55481fd1d8e1194612896120c6397435e8afb0f8243347cc8f4907c2301a7a4c9711e923d327ccc14d03fa3b1c2638e5d20c61f047cc86bd219a373a7ccceed0c1612fc7cc4a9f92d21b7454f4f499e92048435e89692292306257dcafb15453e6635e9149214a34444b787c1219a30625a3c673168d2a8e4b48a9f0c161bd436e8f05187641c257dc1fb20e1397672e8969023a3bb272ec14d12ca397464089669cbb2fe472e896520c61b1476384bf214a35343e090cd098e182c67e8afb0dba2c2c7798ef7018a351c11e91550df22a8a7e9cbcb0e6e3f4c7bd4afb9d8e418c36287c1219a131c30591491b9d39760a690630c161f0476386c512ca021c5fc8c811cba43344b390cb22923bca831c14d20c604744b48ec7010e2bec4b38fe918fa2fe46c890a5098e259435d8f9914b638c45a14f999f322bec4b380871b2225947638bf9098e2afc831811d12d23fa461d89eb08ca311c6ea8e4b17ca06b455e8dca9687259435d86fd1a6a382c5ff8cfb20f6370c4b7803703fa3bca7cccec717f24294831811d12d22bec4b380871b22259435d8c7d1da625bc0fe8f3c957f0534831811d12d23b1c0438afb12ce3fa463e8bf91b22131c4b286bb157e2aac7cc86fd1c622d0c3de8f3d12dd2d0e8528c4317fe382a831d05d029a021c7638afb12ce31f45fc82391b2225940fe84651d8e2bec4b3808717be429410c84c720c63fa46238b4312de1bc48295063a0ba021c5ef8afb1d8e418c0a68f929c33429425f8b4a9f27259c0438c7d17f236448528965169625e41038f92a0c705348314c478d76429425f90cd169632a44bc5063810e2f7c7638afb12ce3fa463e8bf90472364485284c70432259435d8fef16964334621897917fe14348318c871c1634d475a82671e1612d4303852b01f5418e35d8b43219625bc7799053187631aa57dcafb023a4174370906295f7418c3708968a0c7418c4b4811d20b940f681e8c349caf39944d88e56994b00c46525063810e418c1ba8bdf0f7a048408e896f15f605340438c4712ca00dc11c8243086a07f40ce5063a0c638644b2814d0d76021c7638c7d17f2323464884c70a5a43345a5897917ba081c25a8a4d190d38660a69063023a41d40438ec717f208e464684c90a5e3e8470c8e43124e1fb482880faa0c7021c7639063188e259483c8ba91e0e30ec3398b410e221be44bc8d2902aa055c4b08dff219a328a694c08720f22fe411c84c7099214a41098d28968325940a68b40994737fc0c68187083a328c5598509073e14ca5a0cc3b1d8e021c83c8c7d17f208e46468d911e7a131c26485291d62084c4b78b41227e456c3248653154234a44788fd521a235546d28eeb0fda41444b88cad12c134a64bc8c871ab62d828adc529228625e46438d5b16c144fe486913e9e0f418c62389651e0e1be40a689791d8e021c83c8bf90472131c26485290426321c6ad8b609753418c0438ec7029a2aa46b9852d17522f2c59190cd17c239ac6e78ef312c225c43bf8f7897533b1c043814d04723ac4554852d20c6311c4b28db31ae62ea461d8be10e2239ac0ea896112e2016c3f5915b20023f1c4b74ba9a0c6311c78386f9023e25e44b28ec7010e053411c8213155214a429684c9191a31f48118ba91a522ffc6ad8fd6a047021c0a682391ae641e46738dd503fa2b6458b89612046373c732896f12e20cbc6e18fc4a0c7418c69e90f7155219cc38b8ec7024230ec3038087214a12fc263852d0a5e43345a280f501f6284452684b51442321c5c8897911e22d2c6b78965101229146aa8fb10cae036406e8f00a1ef34f40438c7f176243dc4b28d3520f22aa476390a5097e131c2948c4317fe382a69ed0630c0e048435d89651552053476380870a5e03d411c8d3d20c239944b0803712de01647374d3d9d8e021c29781cb01e9418e3038121010e3b1c0a68aa91ae6418c11c852d0a5e25c475880fb04ee34f461d87230e2e43348ad90db1b9d34f67638aa90a52021c0a68c8d047231f46b98c7f12ca084469e8bb1188643dc69a8bff1c1534f67638087029a08e410881210c0e2aa42978da312c203ec13b80f500b63ac483189710a5a32346b9901b0e26456c493900111e225bc69e8a6f1f5e2dcc549823f049231228adc90d1102456a6ffcc871bfd3b1e7638aa912c530764048c1d1e0e195c5784ec7823e3b1a506cb6117ae290c5064ec79d8e439c56b89631c4610d44b787bd010e370c27b90a51fde))) (q (q (ReplayFast.packedGroup 6 0x37625dccffd078e24946838edca1ab2c5486a8c589d673acc61d8bb91c1e349c4aa90a512c62d8c33989eb1afe2d240928f0b1fda25c46198f7112aa1f1c83d8b4507a23d6a7f6c9eb1bd20c7c7f68b4515ca25ba5a4ceb31876349c5b189eb12aa42946f48bb90ce6383c5a48b2912e243346218b451112326c87d8c3f1ada334419780871c1a03d2530cef71de629845b34e0d92de19846d18dad196e25843b189db1c1a40165938eb696c7258c7598c3b1772383c6938955214a30946ea8c2b029a25844b881d5187201240278b63022a03c411c900512de0ca45e0843514ba12b47498879143625e2802d0a50f8e34448668ef71de612d42568a5920092d8e7598c3b12c605340ea8bb91c1e349c4aa8b6301e62ca486680bf1de5365e5b48dac96c72d8c4b38eb31876258c0a681d5009e01246158971184a25846ea8bb91c1e349c4aa90a5047236cc6cb89651ee237541398265214a41ec7008bff211e25e42408bb296c73acc61d8963029a075402d8c2b12e230944b08ec71772383c6938955214a1b846f58fab12f22d8c11c8d9501e62ca47cd8cf312de2a8439e857315f92d8e7598c3b1a4e25548528963185625c43708c3311ee341c6f589791f5605340ea804f009230944b08bb9187237547078eb11b2e29446478319065225bc3e38cf3219a213c77b8b6321452ee608f8eb31876349c4aa90a512c63f1c4b78bb920f634245a48971023e30ec69389eb12aa42946f48087193603ec07a8a1112c63f1c4b78667029a246c58282390fe2368c4b0804f146a1cf4598896720d6320407380d904ce25946318e09211e311466384cd1f612cc651a8eb11d8e30ec69389eb12aa199c491891b1662258c0a68fc712de047c0438fe504ee25e48828e5712ca230c37a8b710bc230f272bc31912c62d8c72b8a0d1ded2d26763831f19c62d12684cec71d6630ec6938955214a258c7e3896f177241ec5ff811f010e30946ea8c2b1cf634240a6896112e2259411c81d50e7a380446188c11d6229440278979191e422c19783191766259c37086f516923c345708f0b22aa0a6c84c8ca7188a0dd46794ae192ce25c461988f7023e2b842f590b5123603ec3f88d6896932d245c38f9e95c32b844b3805b12ca25c45008e8317aa3b8c7cf8f0d0bd62bd456e8cf70c2e18543098f331e623c9467f8adf0c863ba457585e70b8603ac5c64bb992c63f1c4b7811f010e3acc61d8d2712aa429438886bb0e3225948378961177234248168de917da222464d873d160a03ec50880f5205a021c4b190791f8e25bc08f8c3b1a4e42940a68db31fc6013c11c896712f23ac472b8c8f187a0c6450680dd164134264b18fc712de047c0438d2712aa42946ea8c2b1cf605344b881d50092013c6844eb39d6625544b482011a4d3ace75989690402349a759c11f1d653a4e4b18329086a355c5e08ef314123a4a759c9631d661b1474e8d4d0dde35fc10390d69d3b3a747594d979d6230e44b186c51d8e2e3c7a68a1b0652355c4bc8d9714b2086454589669d3b258c0a681fd03aa013c0248c2b12e2339c4b08dd50d8a3b1c0438ad9047225bc7a687c70e7a433484a8ef71de612b452c8a09018e02ec18c897b1d3a0fa41dc8a3d12f203ec6ae8b149d3b016c7fe80ef078e3a745bc8ab11a6a09946658eca996b0e5c5924eb392c63acc4aa89631d663f1c4b7811f010e429465a8b9d0dde37a452289650d76380483d897917fe2a7464d814d111203ec11c8b05146a43e44b3821704ce350287ccec712c63f1c4b78eb31c0225e408f80870dde37a464d80fb029a08e451a9105065a0c6435d907b118643ec61f87f116e23ac450890f91f5609dc37a85e1040e3dec7868299053619244bd8eef06ea311254ecfc7023e021c4b8831f00b22a72522cec7214a258c75986ef1bd23f1c4b7811f010e41bc522896117722fb464d873d029a222450880fb047236445828a351cae259c01a8fe512f2441418c8b63141a3bdc0fc849f12f628f45b04a0d86320cbc4bc8035148a370c24e8e6d141a0dd484d4bed9d8e047c0438971063e2fb46378b9b1d762b4454b8db92232084c11c8e7f0316371a5ceccb512c63acc7e3896f023e021c8528dd503fa053461581d5047225c4024804f14a234244b286bb1c0241ec4bc8bff191e422c18c8bb312ce324c5ce829b2132329c62283751fdd2ece4bc81fd1baa0864132827317662be45e84d0992c6053411c8a5103fa429452291211b2230cc4b38d071bd625e4647908b06322d8c77b8429093a3da46848b6096c7091453e8d20996b258c7598ec71f8e25bc08f8087214a214c73d887b1a4a34c465a9027166241ec67a8cdd01923a345f88ffb163242844b88961114a1cf45b18b5118613ace4b482071a4d32d685289631f8e25bc73d887b10a6047c0438d251a621aec7fe9027166225948378961196a1dec39e814d114a08e45b18e57214232947598b1916a630c663b8ae6996b3f1c08f808712e20c7c02c8a9c9cf7258c763811f010e37546738fb303fa05344b08b8f1856075411c897100b6013c024877b1ac21cf474e8ffd01f609c451a89671bd625e4882831909523bdc7798a59005632944bd8a3d22bd286e6f58a1b215742ac4b34a8b9d8e1b848778e351f360ed41dc897b1a4205e45454d4d92d21b143778eac998f) (ReplayFast.packedGroup 6 0x2ffc730884f1eda433411c8eb11d8e0e7c6b5906f19ba132426389670dba3c6c83c89651bfa3c3437a83af172e2f4476e8eb516c941e675884c9098e41e41098c871ab635da78dc9351e3535de6bb8b9716c1337625f84c9214a256c66e896f1f363b5c4bc8e1912ca36444b386dd19ca18146ee832917353b5e76b83af0756375a639c6ed18e5375e11c8ddd1bae08643028965168e259a837c955214a349c25f8cfd1d8e3f1c4b78cdd04723ac426484c71ad60e7c8668e6118863db44278bff20de259470c8dfd12f23d3c78682191fd23aca786c39f12ce1b7461a86f51e1a3b142f585ed0bb638ac5858b0f219e25c2837cfc712de33f46938e61109e12fc8528f6d188608e475884c91ad60e7c6409079042641bc4b38cdf12c21b7461a8a731fea25e46ae88b91e1a3b142f68e2b0bde3faa7facd6b12ce1b741098d270992131c6438d5b0a163fd45b04cdd92b6337267eccfd12d2049482e4cfd9a4e12fc26484c7214a35ac4fa86c50d763f1c4b28087023e3e0c4b78c8119fa084c66f81fd20de351c4b08b8b0a2231dc4bc903d9ab6321c5b04c7792ce1b747588d5d1faa450c63b865d207928a651481009ae701240ee8a1701ed35ae6b589690402313a6eec23901f62a4c6ee4d6b823e35aa652c53304e6076a626cc4d1db935ae6938d6b1d8e32941cf837107c535ae08f8ca51a4e25bc6b58963029a25546b98e6117f135ce7638d27073e32945cd83e712c605344aa86c50d7635cc4b280871552259c6eb9121191a14b41d58a931536408c4bc8f4111e238f44b84ca592c60ca44aa8ca512ce35cc0fe8c649ae705346938fc7010e32044b78d7318fa32344b28fef1b86214c6e74ca592c632944aa8ec7024a080469382c71a6a41c44b8814d1cf61b141cf8c651a160c541958f9b1aae36c44b28cbb162a451c4b08ce90a5a42f28a3c7f70c0a053436286e112aa349c61c85a50afe451c2ff8c7d191a37f47154cbb9d8e349c1cf8f9b1b4632ec4b08c39228d36c60a6829302e608f484c852d1b613196693907112e21b144b78c651ec1451e4aa80951b2a25e445d9146997708e411880fb0992386451a8ed712f1325e763839f1b2a325c65d8dd69ec305342328ce712c23d846e18dcf1de602fc6b94c659a4e214c7a68c64994b258c08f808712aa39ec18f89710d8a0cbc693814d1552131c73090cd1b9e214c652896f1de6369c61d8d651e2625926e7c1fd1b9d29467b985329cf70cbc693831f12e239ec1008a5117f61aec4b18ba70a5a25947e389611f023992528ca5112c531967308c6494a3349c0438d7312aa05345548fc718fa3234866896f19ba373a73dc31f12e20cbc4b1808712aa349c0a68aa91f8e31f464682390a5a131c4b78e7b18762f840ed896114a21cf473289650d7633746234e659f8e25bc6938087029a08e408f8e651ce6408a73dc9551a4e021c0a68fc712de2aa42968239023e31fc0fe8ce712ca258473290230e7a39ce8658e6ca28f451c61b4bb991521fc461f514d893a127c8a64ef9895e3be42564be588ae2f9261bc8f10df230da77cc461190d3d061cd80590201387625584a71849303e4b887f7181d37f65748dfc977f229c5df4a1b88c23222855c8ef11e242aa805c9551f65349e6938aa912c5349e6938969024a3eca693c11f1a4d3ace6ad8ed89a4f349c4aa8eb309f2130c8528ec71d1a25c480586ef1112326c6f48c3f07d21fc404380f501f6286c0e782389437255450d8a351c39402e805814d12c5402e805896303fa3acc27b8f571a4d402e11c8ec71d6613e474689711a4e255427b84c3098213c4852896303fa3bdc69f8c4d201625e47a083e321fe3ff410c8ef89e8308e47a08bb9043228d44b380fb0dc2437a805ceb10d8a255450d8d5d201630e47398960989b31346e04d2792c6053476389631f8e25bc08f8eb3216625845ab89710e7a13e404380c9019e255426190a520922c941978d271cf61bbc4448c9b216a03ec66383e89cf7021c11c8eb11d8e047c7598b5712e2258c4aa84f709f2130c26084f1214a07f45268ef71a7e39ec24d84571e822dcc6ae900a9cf7258c0fe8eb309ee13048528dd51cf641a269fcc2910f23cdc7c44d2791b623747364f419d8e25e45dc90c11e813efe26190a51d8e1b8485a8bef07d223c470e4e4f9d8e39dc43c8e7514a606f44b8839b0622393c0804eb39d663efc4db8d269f7f047c7df4e0b97fe24ac7054dd9969625e27dfc08712aa3acc61490a51f7e1bbc85a8fc912353efe7df814d12c53efe4b18eb308d225c44db8fbf174e3cf44b0896f1e9a37627dfc9551d6630a48528087023e3efc37790b512363f260e984691f9203d251dc6e11f553efe7df89629c232c143708e109f7f3acc55a90a512aa3efc7e38dd912dd41fe5738b2e9c23259c378827501f537664aa90a51d662ad40438457136e376483d8bff029a11a44b88ec7023e30a46a38965118638044bc8e1112ce1b84804907f216a2c143f887f714222dc407a80fb16fa013c88283190936128c77b8bd71476381a708c979029a39f48358ed916e638441da83b9083a0cb46704d47a0f2351c69f8b729bb31aec6ec896312ca107483c8b729f7f26dc22b84a5094e37644b18ec7023e021c7df8fc7029a25bc11c8cdd19ea28c465a8ae49bb31aec4b18965029a)) (q (ReplayFast.packedGroup 6 0x3b1c37790a51bd23d644b78673187610c425f84c1029a199c3308c051ab240247f28971007225e45418a4d1f9232a26f5cd6b187637ac6b080871a4e25dc260814d12ce2f942188c2b12e241246d9906b15aa25945b986050de2437c6149075096a076c7b58ac31f5935866938977098235ac61d814d1bd6259c5f28431185625c425f90a51ac2021c56a4be5954e2f926f5cd2712ee10c46b58c3b185625c40a684bf098242947638deb12f243c46268f3715fe020c6ca90ff1b7a0fa42778edd09363e2257fcd6b1876349c4bb8431185625c425f90a51bd625e46268bc9029a3cdc37090490986130411c8aff1f06259437a86b9207a437c83a8d0ea07b053461d8d2712ee13047638a1101f603d451b804f1c0e3bda7c1c9791f06084c81e4aff9a4e25dc87884c1214a36f485a821d185232a2626c9790dc2429469389771d8e313471a8d9515fd41260a68d2712ee12fc852808706e63abc8248ae91b7a25e47ed8deb1e6e3b2c4b34aa9993625c257fc3e707d2128457f4d6b9a4e25dc21884bf214a3b1c6b58c0512e22aa44b38c81209e1bbc64d8de9222e1ae45608a8d86b6289c54683e8a22f349c4bb84c3010e3abc7d4504f99022aa44b38d2712ee10c46b581fd029a3cdc76586b921aa021c56ac9770986130411c906b04322dcc56a835b209d3b2e6028971029a349c4bb84c30982021c1b98de120d63abc8248b7315aa2b0c37890df185212d2640caa912ce053464089649553349c4bb84311ad630144b881fd029a12fc85286e11bd625e48788bc915521bd45748ecb0d72445c16390d5201242d414d8fbf1eae07f421880f51f9228440278a61213d2ba6693897709863b1c1b990c115d12aa66938977086235ac6028971097e42946f589790dc207f44b28aa91d5642e485a4d6b83fa42945c78d6b12ce3f1c89686ef1afa38d435c8e4f158144b66b581fd1a4e25dc25f90a5185625c46b0912d174a25ba896cd2712ee130c763836f1eb244b4194838f07ca29d45d54ba583fa259c5c7808703fa30ac4b8877b029a349c4bb84c3174a3c646f3821900b6258456a873d20fa393a6b5c1fd171e05346938977086212fc26090a51d8e35ac37090091c6a248c7ac88f711e223d44b789791c8a2aa478986b90dea0b1c62890d505363d947a58da312e2258439e87f11b123bdc7df8e711726428c7d28ef10d162d3458d4a5594aa25da626cd2712ee12fc8528963187619cc5c786e1124623c44bc8e35029a130c2608239189a35844b88e891e8232fc22d8a350842134c6e08a489583259c69389770986353c56082231cce3b7c69a81c5162a03e2560c0fb0202072c86a4d7d9a4e25dc25f86ef214a25946be8d351fbe3b2a6bec9671a4e25dc26184c112ca083c80e8e671bbe2eb46be8ac117c53f6e6938977097e130c8528ec7010e0dcc06783e922663f6c07d4a7592ce349c4bb84c314ea020c10c80e11b363c8c11c4e4f9a4e25dc763835b07d210c45468a269f8f0534693897709863b1c7e390b3010e0dcc4b78961019e03247fd9049164a00d401584311c9e3abc6a78dbd1f523d046074fbf9a4e25dc25f90a50dc2248c478897909823b1c62680831b2a3efc87f84f509de3bcc77b8edd144a2b4c5348a6100920772626cd2712ee12fc85286e1124623c44bc84c3098208e407d8a351f7e356c27a84ef189935ae76390a51a4e25dc3708e35029a021c1b980c907c6412401a802b1c9e3efa80ec96709ba137c5f1901c9fb73d046b08970955305344b28d2712ee130c7638aa91b2a3f6c6ad4aa986e60fa2628c1fb18a1349e6938aa912c5349e08f8ec71a4e0e7c6b58c971f4238541ba83e3065225bc043896309920dd4832814d12f241247bb4fa1992e349c1cf8fa108ca14ca64bcc971876313a7d0c11f1f4225e44a58d27097e13248528d6b1d8e0e7c8af8c9718760dd41f18ce31c2a0ca44b8896f010e1eac7008965019240345c28a9315362c64753805b2142258c83089611f9e1cf465c8c0102c22bcc5778d9112ce44bc8684fa1823e35ac7638d27073e457c2648d5b06ea38544b1814d2091325e08f808712c6325c82e50659296429426484bf1c0241944b24ae9a0922dba64bc963192e3b1c6b583751a4e0e7c1f483e314ce0cbc5748ce3162638541968fa1040e25c44b78e2f1c762fc406780390056258439e8a9918be35b4597907f16fa05845fc8c7d04724294264823f1ab625944bc8c039296380254cc14d08ca426264bc08712c63b1c6b583751a4e0e7c1f4814d192e2a6470a8aa90992033c8248c02992f325c4b48ec71ad60dd4693839f1c2a119429986f109923e1a64bc963010e325a62fc889063e25c264bc9691d8e35ac1ba8d27073e0fa464b89650d76317c4bc8cdf1c6235246ad84c908ca14ca66fc96912aa2ec264bc14d12d23b1c6b583751a4e0e7c1f48db3046208e464b89670992084c4bc86f912963b2c5d88cdf11aa0eb461b4d6b92c605346b58bf89a9334d46a44d6b810e35aa642c6dd190935ae08f8d6a9a931bd46a44d6ba0ba349c7638d6b144625ba6b5cd271ad633f425f90a51cc225e44a58e1918263f544b2884f1b2208e44b38eb11aba1b7461a91429cc32554693823919fa12fc26484c7214a310c5ff8e61043236447f48d5b12ca386476c4e61a14a349c25f8cfd1886) (ReplayFast.packedGroup 6 0x33c0648961140e290401a81fd1d1a12a42538dd5181e2966508897b14b23bda51ece1112ee22ac4aa86c112de41ec3758ab1185228f4518837517423db46e18963029a37540fe8ce71de6075477b823b228a2a5458b8e49096a2584850802b00b6292c7ae8ac512e20cbc39e8e81191221b45008bd51dc63adc53c8e531bc62c9c5dd8dab15ce2c1c58182e50b6a2dc470d8b3b1f8605f2518c963147a30a40a68dd503fa339c06780c9162e07544b08a07006a25c4024886d146245145e183e907c60c648a9514583fa297425a841d08523da25e1c049214207f4614897712aa384436088ab0f7a2f0c8418f6d1c9212d47298a6914c2287c51c914501f528c6614814d03fa2c5c4b880cf156208ec51880c9006a281c708897711562554360907b0dd6295c1cb839f071e36f48068b2518662a3c05189650632341c84c8e0894af25dc45586c114ad28f67088977115625543608ed319ea21e44b8839b1e820fa41f18a3d12c6053406780c9140e39da7a2c97711ea23dc7a28bc69ebf053473a50059ffa14bc48d4cf199e2258258ccb1920094006029896100b6406c8004a5792ee2f0c1ec896303fa3922558cab114ae3d7c7dd896f06e22c4a7ddcfbb1c2239a44bb88ab20163d7c52b8ab1045a1b0483d90bb06ea33d453d8ba1219a3db44b18207141142ee4bb8e110d8239a445590bb20163d7c83a891b204e2fcc52b8ab107c60c7c1008971058e1fdc809908f1b46323a7afca5715623d7c4b783711b2f0ca41f14f5f92ee38444b486c114ae402c5588e69045a22ac83d8f5f1876365c1ba8cf514f62e848668f6d1413384485d88ab20162c5c4b88c331de63bdc50482ed2142258c1ba8bff06ba00d45d389610e7a3a0448d90270fee28447628fa912ce34b47d589791542394c6fb86871d820f2c5838d2a9d0325c44b0873d1c2230a44368a0103aa4254729805b1dc63adc50f8ae716722c9c7404d97987625dc70886c114ae402c55890bb1cd208b445583e3065e3a344b88c33211e2ad448d90270fee368c07a8d97191d2ad67088977115630a44368c2503aa016c647508f9c2225dc85d8e691156402c5588e8d12e230cc6838a5707c60cb41f48a670d8241ec113822d019e38b45208a07211e30a422b8ab50946246c3fb8a1119c333844b1508f97fe076c0ea9099009225ec52c8a5d211e2eb27afce1112ee22ac80589690d8241ec5ff90bb1cd2089c6e28d351ebe0dd467a8a7b219a258c60281fd12e240e46198f5b12560f2c542897917ae12b47338ab518fe44527afc96912ee384480590bb1b8a34d445586c120f62ffc52b8ab11cd208b41f483e314ce3d7c6888c590f8e258c87580fb142243340fe832d12e228f45309039186624ac5eb4f5f94ce2ffc708900b217639a411688ab019e38b45208a07144a3a344b88c331a0e24ac4bc8bd70916126c24f8f5e9cef21e473a8e7712e2294c7a08a1721c9295e4bb8e11201642ec4558a5720ea42d252bce1112ee42ec455896912aa38d485a8c2914ae25bc7d9896294af25dc70889690d82255445590bb1c6a42d41168ffd1cd22d744908a571876363c61481d500b62f841cd8971191e300a6c7c37507aa363a647c96112ee38446c587c7196e3db47294c039c2225dc455896912aa1b0483d8bff045a42ec85a8c2915623ff4734892114ae30ec0ea804f1a0e38d41cd8971072e0e3c0678e2d201a281c4b28c03118225e45ea914f16fe323c1e3831921322f4252bc97712d2255470890bb1b8a295c4b78e1112ee22ac85d896912aa38d485a8c2912c63ece0fe8f6e94af34d46838e1112ee22ac4aa86c1072e41ec5ff8f5b125625e46ad8d49167d2ac67088977217639a411688ab12a6406c5ae891b124230a4558896914ae3ecc89c8c3b17c2075458b805b1ec6340c4b74f6392ee25c44b08f2b0d821ef483d87790e7a258c8668f6d1dc63dbc7798e53167242845738a339d6e2c9c5b8513992ee384473488ab2176254c80d89690d8224846838b5d22722b345198f631b8a37ac693881d01f6033c69a896f22662e8462184cd15422dfc7054a5792ee38444a98e69115642ec80d891b156225a4360892107920f6471a8d271876295c6e18bc31a0625ba693c97712d21b044a988ab159a371440e8f5b1885340e708822d15b137ae708822d15b13ece70889690d8239d473b8c3b037a28cc07a50bb8dd642ec4b44e119c2225a40928fb29f9725c42c08fca9e131bd47844e11810e384281cd0a51a0e30cc5828971063e434a563cac71f81384608f8e109a63255c6984e119c2240e44b14e1192c605344b18e111bd6340c4fd894712f2349c4bb8963086212fc68384c1214a3b1c0fe8c05149a3bdc7488acf1df22f244b88a2518522b2c48e8ffd0fee3f246b980fb146e381a681cd2712ee08e44b18e11086212fc2608deb1a0630a40fe8acf896a2b3c6e04e119bd6349c4bb84bf12ae05340fe8239171e340e68390a51a0638426f5c0871a4e258c5fb8d2712ee37ac4a38957098225dc4b1843112f207f45268c87096a115c5b984d31eb23b726f5c0871bd640e44b14deb9bd6258a7acca27079612ba6f5c11f010e3b1c6938977086237ac37790a51bd22a347ac8967097e130c6b58aa91f512a3654689769ad7349c4bb84311bd635ac3398c049eb335ac6f58d2712ee)))) (q (q (q (ReplayFast.packedGroup 6 0x16c02c80531f2d3e2e7c58e10a2030e3c07380f89ceb10c489b4b7b9c2225dc4558cf506e225ba6a5cd4b12c930466088964a19330941b98963219210c461250c992c643244b2896f226a38448228d8b12ae1bac6128dbb029a2dec73a8853108e3bf45139005220225c45d380f501f6016c02990011b5a32dc4b08a8d1ca62da449184bd1a0a387c6f24ba79c221afc3758605181e2c8c5d38960a203384435f805922022c8c5638ef69ceb41146128b7b1c221bac35f8dbb2192255c0fe8e75216a3d345d389609e9b25c4708814d12ca25bc89a8d8b0ae640fc6078f4d17d603d477e8a270b9a287c5ff8ef709821a445ac4e7583fa053458b4b7b9c221afc4ab86eb10f22dec73a50c992c643242188c24a193258c7088c251b7641144b7913521921afc4ab86eb029a2cac429884d108e3c7c5138eab200a2ffc26f90d9199225840298ba701ea18145914cc992f238446c589570dd615cc60780f501f6287c3198e53199223b46808e5d1245436670886bf00b2440459190d8965738446dd81fd16562e9c4b04dbba14a36ea595d04512de255c6129135219207f470886eb029a43644b88c0f216a2fac07a8a1101f61efc02783e3146e0fa45958ef6a1b3016486c81d4a193384435f89570dd621e44b880592202258c73acb23029a39d26ddc8ab1df941164b190451b763092822d04506ea25bc89a808712de41141ba90c912ae38443758c2512c6348c4b0903f143210c40fe8375184a032401a896f1a4625840678a871dfa3abc85290051472303c07a80fb200238741f44a3980b204040a68a39145a405402c80f51cd6040250cca1920ba30ec7af505d9c22259435a90c9208a0dd4064905d1dfa429443c897100b23abc61480cf150e255c3758c9312ce29fc0a68e751b5207ec0fa8b2318ba181c4bc8ae5229e4392649ce1112ca1ad44ab8c9303f63d7a50cd0c9208a0dd4064905d144e2ffc43c897100b23abc77e8c29006a033c70886eb1d5602744bc90150202408450c896721a21a1c667ccc9199d28664b8805901ce28640fa81a117f92b9671a83e2a08b309482289631b770ddc6dd4ff982c23bca822c0872089421e4238b74a0bb063c0c68e74a08b25bc4b18c25208a417402c89710ef60dcc8438ff8a0bb4114852905d15ca07f461290c9020203d41b98ffb216644dc54380cf0192421c4b084210856063451c8e6d181e07748408a171ed23af4872913307d9411682e8ae5184a4324822805900a640044b889610ef6303c1b980fb019e0fa47fc8a2d198e370c2619136a08b417457281fd184a255c70886eb020203d41b98ffb21662a1c06780c912c228e401a8c0f029a39ae612837303aa0774735845b08e6285c48d904506224394703819f20763bda82ecc25219241748528cc306e6403c06790871ff225c480a8a2d1e8141764ab8e110dd638d2572c1fd029a39d2864c087184a432480b8962a19343241ba896f0f7a384437588ab12ae38d41f48ae520ba38b40678a25140e29045c74e1d898644ca5c7cb8f0f7a384437588ab12ae38d41f48ae514ce3fec253831f1c3a12a44b08963181e053452c8dd4a1933094864901712c543264b78c2506e641745c78e111156255c3758e2d1e7e258c4b08c2b216a25c48648f78971f2e3c4b1505d83fa258a596c7f1165930960438c2520ba258a612cc2508ca258c612913d12de38e45588a3d156a28c47cd81fd1c221bac4bb86c1115605344aa891b1aa62fcc8a8845708c20ca44b8915d07c62e6c3f887f712ca0d8c5498dfd1b922dba5f9c97712aa38443758bf31156246c7cd86c112c62db44b887f10fee03ec6d18961150a365a5b6cf9b22762db47ff8f410fea2a1654d8a8494633844375897711562554518513d956228f471c8ab503fa384437589770d8222ac0a6895508ca44f46508c2b17e6409c4b88a950fee014c6478a3b16d223b44b38dad12f229dc1979104984b28f44bb8ab11c722ad44b181fd184a05340ea805900b630e45948e1112ee1b045d08dc318312a167088d8b12ee22ac1b18a851b062dbc4b38b7d19a63d125f3c91b17ce249a61cc97712c225c461c8e111b16255436086eb115625bc83d87c70e7a15cc6478ba1180232846e187e3212a3b6c75b8b69164e2fcc5b88a5115da175a55ac963156a25bc0fe8c29171e3eca55acab5147938e64bb89551c221bac45590b5147a258c6148ab512de3ecc4bb89551c221bac4558e34956b38444bb86c1029a25540fe8ab51c712ce659c8d78947b28f45ae83751b76258a5aeca3d12ee38443608ba11b8630640fe8962a0db3ff4436906d16b945468a8831d148d2a4654880d0947f25947e68a0f12f6029451f8ced1dc928c680d8ca0947b38444bb88ab12aa1b044b7907b0dd62ac451e8a3119ea0dd45d08f6d1b86213c4b1814d03fa08ec5d38b17227a3ac44b08971216a0d9c1ae8a0908ca14cc6528dd5212a341c4b38c0f1f3e3b147814a319462258a54ac0f50fee328648d892708ca2f9e5f38532946328c44bb89551c221bac455814d03fa394406780c9162e25845038035216a44f41f483e32252299c5208c0f142225ec8a2845708c2128c6705145a28a375289ecb1712e23844375913d20023282518ce1112ee22ac4aa86c11da6258c70888ab12aa1bac71a83e307d2299c7fd814d1ca2) (ReplayFast.packedGroup 6 0x37ec8798c1099ab0eb41d98cd5201934860248d209c6b047c7088e35115642944b18fa314aa021c8644e35823e38d47d18c249b7342846dc4f9d92ce08ec67584c31f39297e52f8a66948701240728100967325c43f18b39124d299e1f483e314ce290c4bd4a6580b2077453281d49c6b047c1b98e110dd6255c71a8fa3010e365c8644eb19c221a8c043814d1d6208ea7d1c9571c223e8c4bb88ab0d823714316863512c633d45e68ed312de2f3c7238bc720c644ec4b84bcf9c22371431a896112c6255c7d1897711561b045e68ed312de00cc33986eb179e2b8c0438b7b01912f3667a8e111b8a18d44b0896302c23e8c4bb86c1115619cc4ab86eb179a38d40438c6b01ea2b346888b1512de1be40198f9b14522d7c4bc4acd959a2582635ce111b8a18d40298960959b2dec7284cf59c22371431a896112c618b40b08fa312ee1b0445589570dd633d4769896f00662b340438f5112e236943bf87eb1c8e2f1c635901119b1391e70883750f82391a635ce110c6a014c4b04acd9c22371431a896112c6255c7d1897711561b0467a8ed312de00cc4b3816110f619cc3758acd179e2b8c6358be91d32249c0438d2f1ea225944b8877f1fe22fd45b48cd91aea0b4c82f4ff19fe225da67ac9671c22371431a896302c23e8c4bb86c1115619cc4ab86eb179a38d467a8c0b010e3b3c08080e701b2038407289611e7e318c7bd80d5175e0fa41f181f7040a282c8124ecf9c2218d4029896099eb38443758fa312ee22ac4ab8e350ce61b045e68dc50c6a25844b1808719ea3b3c07a8c731ca133d667a837112dd3b3e708863500a625826e2cdc51c223e8c4bb86c1115621ec33989570dd6049471a8ecf010e2efc07a8b75212242fc33485f9204e1a8c3648926a17f384436386cb0d4617ec4934b759c2217cc2f885f70cd21a8c3668926977f3844375867310f63e8c4bb88ab0d82371476789571c6a049402d805900a619a44b889610c9a19245df8bc716ea0dd442290bf19f62d444524ecf9c223e8c4bb8dc5024a259c6058201058d371670886eb0ce621ec7d1897711561b044ab8acd1b8a3b3c8758e110be617c433486c70d4543ae70886eb12ae3e8c4bb88ab0d8219cc5e78ecf1c6a21ec6e2808701ea43ac02d805312e219a44b08fb71d162efc32486c70d9630d45e386a3124e211458885a31e6a33ea767c9570ce63e8c4bb8e110dd6371469a86c1179e2b34455887b12ce3b3c5828ed315c625bc0438a152152249c68390cb178a316c8928f1517cd316e62d8a909e2b03bc0e28f1497cf249c68380f5038a074c6ef822717cd432e4bb8dc5159a305449883751032229486580c8960b384437589570ce621ec7d1897711561b045668dc51a6a3b3c71a8b0518c225e2767c9671c2217c47678ded0d45318604389670ce625dc7088dc51a6a1b045e780f501f643ac02d8053038a0384073897112c244146318c61065e0fa45648ddf1ab61a8c113820f1d7a362c2d1896512c63c843a68dfd165e3de2582ce110dd6255c7d18977115619cc6e28d3510f62b346ae8b051d9f17cc2fb8ecf2282249a582c9571c2219cc3758fa312ee22ac3608dc51aba38d469a8087179e21ec07a81cf038a377c582823aa067353c137827720653e2e4dd8f14a06740cc4b24fa3823e021c7d18e111f16258c4ab887b1cea10c435f86c10dd6405c4b7903f1ca23bf44b090051cde016407a90212036396c303914aa07f38446868f8a9f4738447c5896308621b0485291369ceb38447c589630d8221ec4ab86eb1a1a047c73a90a5200a0fa42188de11a8a08bc4bc8bff1c22258c35f8e5112c218d4375887b12ae2c1435a89650ce6405c0678fa312de092481f8d25206219a47678ddf0c92333a692d0a510f6255c6928d55097a2c227c5c67312ae38443758bcd12c60dcc7c58e110dd63dcc728808712c2405c06480cf12de00e489a8e6f00b22e0407a90211cb63c3a5c0cffd074e349289ac96f226a384437580870ce6255c71a83e307d22e045e581fb1fa52e0670886eb12ae38d44b7896110f62e0418f8c0e97032584708896f207e18d443d867312ae1bac07a80fb00b60164899866912e23f2c5c08d99143e1cf43f185a31d822dc4583908716353dce4ab8e110dd63dcc660860b212234d410382c69ee738441b98f8b10f619cc4ab86eb1c6a0fa42188f731f2e18d44b08c851efe081c86a4f7f81223dfa642c3e91c221bac5d88c8518ce2bec62c8d3512f2259486083af1d563d1c6a6850701f612f459b4f979c22362c37586a30cfe25947cb8fdf153607ec86a4fdf80b6072c33482c70d8e1b340e98fdf0e6e2fbc5284a9b9c2203d407c822f153637d27cbcbb115f61b245f785069ee738443758f8b12ae38d433989671ee618d44b08f971c4a07ec86a4e25886238447bf8093131a03e41038d4f058e302c5464f7f80a603d27cbc6731c221bac4ab8c591ee63e2c71a8e110c6a25840488e110c6a258402980f49ee7259c4ab86731c221bac7c58e3508623dcc7cb896f1efe07ec60590d51c4a2a3411784c31f513e5e70886eb1f16255c33983731c6a10c41f48f97220207ec86a4f739c22362c3758f8b0d46259c4ab867310f60dcc71a843107d22f2c5d88c591a6a440402d8ecf1592341c7b98d30a203384407a9101045e37d27cbce111b16)) (q (ReplayFast.packedGroup 6 0x2e847b68dc3185e25842d785b50b463edc4b28dfd16e235443f18dbe9f6f25c44b7873d1be222247db896714ee397c6318db922522ce45194fb792de1cf44448fb7186a2dc43348465029a2c9c84a8c271d6d33c64b18e1115b239a45ab8cb712ee22ac36086eb1d61348e1ba87ab2252348c67850cf823e38445ab89770d8238d456c90cf1d563a3265bce151c222d5c4bb86c1023e309404381610c6a258c4b080311de60324755cdc31d5538564b181fd16ae38444bb86c11c6a2b6408f8e151742370c6128f9112de362c8678971185e32da5abcb5715b225541b98963086237425abcad9073e38445ab86bf0d821ad4686896312ca047c2188bf71a8a2a341f48de1097a14a425d897917fe335461b89671a0a40764b384dd203a2f8c7c54b5796ae07f44b14b579c6a2b6408f8b5712e2373c444839f1be239641b983e306320cb419783e91f2225bc6798e11010e258c2188e510192033c4b08dab148216bc7e580f514223f226e7cad9097e373c21889629b9f2b6471a8465073e14cc6838dcf1cb2047c1b983e306320cb41f48cf31c221bac25a853d12f2258c67389611d62141c2d785a30b6a022c5ff8a111f0a03ec5438d81146e29c26e7ce11214a22ac5fb89629cb338443758cf315b2362c25f8e5911563ac44b14e5995b212fc5fb896299e73844679896303fa3962679cad91c6a11940b0839f1c2233cc08f837307d2258c21881fd19ce07540ed84b512c2373c7d186330c7e12ec1de8cc50a6633e42834cf395b238d42328161073e25e408f837307d20ee44b1843103fa07540ed8fa380923e8a56cce110dd62b646e18963086210d44bb896f11561b044aa907b19e62c741ba87c7023e30947468de9010e25c4444912917e203244b090a10c6a160439e907e95b338d470886eb023e258c56c8955128e25dc89b8de112f20dcc5ab90a5098608b45ff8d4321e243046a2897112ca2dbc76f888922663ff448e8d071a923a7c0fe8963185e39647488c7112c13a7e7088d8b0d2a3a7c6fd51339c6a258c56c895512ee44dc6f0894712f20dcc6a18edf12ca38446a290f1045a089c8528087023e1bac89983e91cb614dc1dc85471f3a31ec7144edf97fe384411684c112c607f476f8f371dee374c6a54ad992c6047c70886eb15b236ec4bb88ab0d8237a4898896f20f6326c74683e312e20cbc87d91271c5a2fc485089610c6a160439e8ae716322ee264dce111b7625dc45586c11c6a047c56c86eb1bd244c44b7907b17fe258c1ba8f6d193630144b84c9b9c221b04755884f06ce0d7437588ab1bd2258c043811f1c6a326c7d48967195e3eac61a8aa116fe1a1c0fe8979023e0d741b380871f523be476283cb1a5536ee56c8963010e047c71a8e110dd60dcc5ab8dbb12e237a464d8c3f22620f8c1f4896f065a0c6489380cf148207f407a8a111f91449e70889631b1632dc0fe8c2ea2670dcc08f83e9010e44dc54684c31f5203ec4b39133224e033a56cc963010e047c71a8e110dd63094602814d03fa2b641b989711de63bdc617896f1b7630cc01a896121a6341c19783191da21b047d380cf1ae642d41c7839720da30a44408d3f1d2e076c0ea91450982284c077850717fe28fa6b9c96303fa3cdc60283e9148233846b9804918d2303a7d3ced11c6a3844375896303fa047c61283731b76434c18c8c0512e230cc6838c2f12c2053477990a115b225bc79b8ef71b161f1c7d3884911a6213c7428bc9165a42d48368c291ca632c2596c9671c22258c71a814d15b225bc6dd8c0512e22cb468381fd1de600d40158ef7010e047c5218ce114be03648a78d1b215625e25e4c9651a963eac7e64e859c6a258c6028971029a38443758e85195e2f22768ce110dd638d44b181fd023e30941b98dbb21a60cbc6178961180a25c4619814d15b225bc79b8ef7010e44dc6f08ed1098613045ff8d3f1ba642d46078d4b151a389a755c37506e62e82893ce110d7e258c6dd912712f2362c3758a271dfa3aac5ff90e1098208b44b28d4b0cfe1a8c31a863712c22e4c65e8c99040e00cc61d896f12e2222459690ef21e5449e70886eb128e449c37c8caf1852444c5d88971063e3a1a76fc4d309aa259c7088227098613046a78be31dbe14e478b4e8592ce258c0a68e3503fa3bcc01c8f371d0a3d541078d8d0982286c73e8a2a9793258c0fe897917923cdc7aa816909ae118477c8a7d03aa0cb469050d3a1a6438a768cd071c221bac7aa84c11da2286c6458f1f1e8638dc26b8a791cce32bc4bc4bb9a1f62ee45b84c7b92c60dcc08f90c11c22058431a8e5912c207e4104803101aa31ec507910506322c7c84e8a811d7144164b0811f220a0f9451783b5163e2eba61dce351c221bac1cd831f1d1a0fac090854318763c227e4cfc9039e298425a4e5992c6058431a8e591d21377e6ef81bf1ded39f64b181fd12ce058479b8e7d1eaa11840ed8c231f453fe64b181fd02c23fe473e8f37006a33828a7d14f221933864b181fd19c2298423084b49f47058402781c3096a12b418c8a60987730ec6104cb792c218d42c08cb69c6b384471a86bf1f46047c8224e35823e3e8c6128e351f46255c70886eb12c62c8c0a6808716b6432271ace350c163e8c8224d5f8b6a357a82dc05920b642145324d8d83aa11846c64c11810e406a879cbff09ae) (ReplayFast.packedGroup 5 0x25ba741c963086230ba7e8c059039e39bc7e84f399c6a258c21884ad065e12d45fb8f391c2a256470886eb00a601644b08e83202a34d41b9908b12f23aa45348b5b00b225c4029896100b6258c2188e111cf2357c4368e53029a25846af897912c610c477b90b1182e2bcc6628ba29ca725e40b086331ca63bdc66286471b6e2cd477d4a6992c610c44bc8aab00b225c43f5805312c212b47418049096a29a45108ac312ce440c8638e11010e2974067508b86e6258c71a84311e722fdc80a8d351c2a014c4b084ad00b23a0c4b88049096a29a4510832f1c22422c5a7908519ae338479e8ef712de39e44368fcd14c2442c7788d4b014a44344b3510b97fe289c88588d31e39298679c8e1512b238443758aab0092258c2188a611a8631445e98087019d34d670a805912e21fac02989611c6a12b47418049096a29a4510832f12c6256470886eb1a6a1bd471886fd12ce25e48458b4f091642146708f3d1dee03644b78ceb1cf2091c436910d07a628fc5ff8fd6a02b385479c805912e21fac02989611c6a258c21884ad1d06012425a8a6914422fdc4ac8e110dd6259480a8aab06e63e24561896722063c2c3058087019e38142428a60958725e4555805312c201244b184311c2223c40438ac31b6e121c6628a6119a6362c0674ac39c22401c5ff84bf0a0d3e261b989631c6a10c44b2908b09ae2d3c283908509823e2280ac9631c6a10c470a8f3900b2014c4b084ad1d06012425a8a69144238441b9901512f2047c37c8d3512ca3ce402c897100a62584024805b1c6a258c2188e1512b22b0c6774b5b92de05345ad4cef9e7201244b1843119de3842561c9631c222b0c7fc808714c203540678d8b1b5529864b180a11c0a298423e90849ff3259c70881610c663fe477b8cc5014203641228ceb16f2200467c4cef9a6a25942838cef1aba028468c50159a6a25944b18431096a12b453484d70916141c7028cee97ef42944b18e1111562fda79cc96303fa3ce27fece111ffa0e9c8034f399e72385470886eb220e4052636cc291ffa14c45354d8da10a363280acf39202a2584636811f1c221bac70a89591bd2408670886eb010e385407a86070fda15f42d790210bfd31b64b1814d03a940564b184311acd3ce64b18e11214a22ac5fb4a5d9c0a095c52e8507045a076a741c97100b63a0c3a48f389c63341c7188920a0cf02ac04e9067202a31b259fcb3f16dd441e614846908ca441a677c22719dd2bce4b085a30d462bcc7614e159c2a07f44b14e159c2a38445ab897711561b043758ad9023e309404389551f2225bc83d839f196e433c4b8888915b637c44b18cf11a46))) (q (q (ReplayFast.packedGroup 4 0x3e545794eb99c6a0c7c2564f51984a30ac4b14b17984a335c7088bf712ee22ac70a89591c6a058458b80870c6a258c4b090831ea20154018896f1d722ebc77a8e0105ae293c60f4c259c222fdc4bb88ab1c2a1bac883811f1c6a2fdc4bb8e111c2a258c84184ad096a30944b888890fd64234455808719ae2f7c8a68dd8984b2fdc08f8c2499af258c5fb89771c2238548418cd71ace25845558fd1221e047c7088bf712ee22ac375808712ca258c70a895917be406c8108c430722419c1d183a717fe29ac49086672226341c6048c151d5a2f445de8b3ea21f38444b2896317ee25dc70a90831556443c6b38961115625643758971169e36947958eb112f223bc2d1911c95572fdc08f8c24a21f443c4b14cd792ce38445fb8977115638544ac86eb010e335c4bc86f911e22aac737897100b23ff46084e6f97ee25dc7088e15115625643758da51849335e70886eb17ee25dc4558e351c2a258c8419107095a0c7c5a7cbf712ee38d47088e1512c6420c6b389610dd622ac88384b5169e335c01b896f1cde047c6124eb192c6359c4b08e11029a3ac460c8ef31dee39a44b790a102ea310450f8fc098232aac60880f5124e44448625059a0b236325fbce151c221bac5fb910712c607f471a8f3912c610c470a8e8312c23a8c4b18e6f1ede) (ReplayFast.packedGroup 3 0x258c21890a512b21ad489b8d45200e259437589711866341c5ed8a2712c6137c6a7901d02a23bdc122824d19d52f6e7088d0d17ed401e708900720362f6c04490329a8b351489b90a51c2238544ac86eb12ce23c437c900712461fa4657911310de220c7c78c1d206d32be70889630dd644dc8528967195e30ac4b84d459c222fdc360897712c610c46a251379c222fdc4b186c112ee25e42188d44a14b2fdc70886c112ee258c21890a5226d2fde5fb81fd12c52fde08f8bf712ee38d47088e1512c6420c6178961184a30847a886eb11562c5c0438cd712b22f7c6fe8b4b12f211e472090a11d7230a463684631b42)) (q (ReplayFast.packedGroup 2 0x42244b851379c2a25647088bf70d6a1afc3608977214a44dc6a2900712c610c4375910712ca30cc1b680892036033c4908d071d92258c21884dd04a2092412a8ddf20b130ce6a28e1117ee1b044bb896308621ad44b28c3320b6016455384dd02ea429c64e80b10156027481a4c339c2238545fb86c112ee) (q (ReplayFast.packedGroup 1 0x384608f8e1117ee1b044bb8963086238d468684bf1df934367088d0d17ed38d64b181fd1c222fdc36089771c6a258c2188e1512b2429437591371882) (ReplayFast.packedGroup 0 0x38444b48125205d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000000001000000000100020002000000001120200022000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000001000000000100020002000000001120200022000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000000001000000000100020002000000001120200022000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 29, 45, 53, 56, 60, 97, 113, 128, 168, 253] 0x2000000000000000000001000000000100020002000000001120200022000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
