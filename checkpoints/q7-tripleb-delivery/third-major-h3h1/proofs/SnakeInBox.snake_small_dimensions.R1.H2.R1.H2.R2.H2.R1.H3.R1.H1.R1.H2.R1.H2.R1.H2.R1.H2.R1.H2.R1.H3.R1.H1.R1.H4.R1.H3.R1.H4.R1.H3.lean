import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d239c728a9)) (.fork (leaf 0xf21dc2b837) (leaf 0x13666527e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xce595242)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xf616c1d81b)) (.fork (leaf 0x13a2544681d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1025fd3f8)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16228448889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xe6dc638a)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x117e2826c)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x15224444809) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xca13422843) (leaf 0xdc5b1360)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023e440879)) (.fork (leaf 0x1c22844e821) (leaf 0x2b3))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10d613424)) (leaf 0x1ea3746a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x5d03a)) (.fork (leaf 0x1422644b889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf55e3258)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbf57723a)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13b846)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 29 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 4 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fe3bc678af)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd5da4246)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x20230440841)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1328b4)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f636c5d87b)) (.fork (leaf 0x16a2744a815) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xeddd4254)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0xb6565234)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x11fe38270)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19e2444788b) (leaf 0x14968b514))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12789e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3945a8a5)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13583a)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x15222414809)) (.fork (leaf 0x1762744d81b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xfc5f13e0)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xc6d8623e)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x12fe5827a)) (leaf 0x1ee3bc738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(inc h 1 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 36 4 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x140850))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xd1d9c336)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x7a0ec1682b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x1318b2)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16a2644a893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe9dcc252)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb255d2b8)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x11be3026e)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19623445883) (leaf 0x146685286))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xdf5b736c)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3545a895)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x110619268)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e2744d893) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf95eb25a)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xc357f23c)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x13c8c8)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 9 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ee3d479873)) (.fork (leaf 0x2022043c861) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd95ab248)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1a233c2884f)) (.fork (leaf 0x1c22844f891) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd619431843) (leaf 0x10ae0e264)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xf15db256)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xba56d236)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x13a844)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e27c4780f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xe45c124e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x114e22442)) (leaf 0x3b03e0700d91ac3504c058)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xff5f73ec)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xca58d240)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x133e6027c)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 18 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 2 7 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩,(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 37 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23a4738c9)) (.fork (leaf 0xee1cc2b837) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x122894)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x15a29416825)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1035ff3fc)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x12e25449883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe7dc838e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3cc738e3)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1378be)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f63cc59873)) (.fork (leaf 0x1922a444809) (leaf 0x145683286))) (.fork (.fork (leaf 0xca15424845) (leaf 0xdd5b3364)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bb))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x10e615428)) (leaf 0x1ea35462895)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2102202402803004)) (.fork (leaf 0x1722844c889) (leaf 0x14c868))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xf75e725a)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xc157b2f4)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12964b276)) (leaf 0x1d239452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 20 3 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 4 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023c4768b1)) (.fork (leaf 0x104a07) (leaf 0x13de74282))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x124898)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xee19c2b847)) (.fork (leaf 0x1822844f89d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x109e0c264)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x2023fc7e881)) (.fork (leaf 0x16e27c4c897) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x12b826)) (leaf 0x37c3f8600bf1742d84f03e))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb8569236)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x121e3c272)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15e27c4788b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe35bf24e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1622bc568ab)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x113e2043e)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xda1341680d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xfe5f525e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xc8589310)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13e8cc)) (leaf 0x1ee39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 2 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e23bc678af)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x10a13d) (leaf 0x123896)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x106605262)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x16a2744c895) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12a824)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb4561234)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11de34270)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15a2744688b) (leaf 0x148689288))) (.fork (.fork (leaf 0x10c147) (leaf 0xe05b9370)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be36c4f89b)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11161b268)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x14620c11803)) (.fork (leaf 0x13e2744d81b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xfb5ef25c)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0xc4d82302)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x12d653278)) (leaf 0x1ee3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 35 6 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1ea3cc71873)) (.fork (leaf 0x14624c41803) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xdb5af24a)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xda1ac32863)) (.fork (leaf 0x1822844e891) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10c611266)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x4f01e)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14b866))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12c8a8)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xbd5732e4)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x125643484)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1a224447889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe5dc4250)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1de39c678c7)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x1368bc)) (leaf 0x1ba36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x150870))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x130830)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x121812)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x134e6227c)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e23a4738c9)) (.fork (leaf 0xee1cc33857) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xcf597242)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x14227c1081f)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x102dfe3fa)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1a22c448889) (leaf 0x1478de))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe75c738c)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d239c728e3)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x118e2a26c)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f63cc718b3)) (.fork (leaf 0x15226444809) (leaf 0x1438d6))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdcdb2362)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2023fc4087f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b7))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10de14426)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x6a054)) (.fork (leaf 0x1422644a889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12d82a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc05792f0)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x128649276)) (leaf 0x1d2394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 29 7 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 4 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 34 3 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2023c4778d1)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x141852))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd65a5348)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xea1942a845)) (.fork (leaf 0x14227c4e899) (leaf 0x15587a))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10960b264)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x16e2644b893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xee5d53a8)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x11b806)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1398c2)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19e27c4888f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe2dbe24e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1de39c578a7)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x11361f26a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b627c4d893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xfcdf23e2)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xc758730c)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x130e5a27a)) (leaf 0x1ee39c638a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 36 6 (by decide))⟩,(up h 115 [123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1da3945686d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xd2d9e33a)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xf61ac1d82b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x153876))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x105e04262)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1aa2744a893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xae15429843) (leaf 0xeadce252)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xb355f2bc)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x138840)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13a2444688b) (leaf 0x144858))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xdfdb836e)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x14227c4e89b)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x110e1a268)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x11620c05803)) (.fork (leaf 0x17627c4e89b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12e8ac)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xc3d802fe)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x12c651278)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(prev h 9 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 35 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63d479873)) (.fork (leaf 0x14622c41803) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x12581a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c22844e899) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x133836)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf25dd256)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xbc5712e0)) (leaf 0x17e2bc5582f)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x124e42274)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1141f5)) (.fork (leaf 0x14224447889) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x128820)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3946a8c5)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x115623444)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xee15c1b817)) (.fork (leaf 0x1ba2744d895) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xffdf83ee)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xcb58f240)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13466127c)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d239c64869)) (.fork (leaf 0xee19c2b837) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xd159b244)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xee19c1b827)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x152874))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x103e003fe)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023e4748b9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1298a2)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb155b2b4)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x11ae2e26e)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e634c59873)) (.fork (leaf 0x13623445883) (leaf 0x145e84286))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xdedb624c)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1de33c5788f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x1348b8)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2402803004003004)) (.fork (leaf 0x1b22e44c889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xf85e925a)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x11e88c)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0x108a0f) (leaf 0x12a64d276)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 20 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 34 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2023c4688b1)) (.fork (leaf 0x1021fc3783f) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xd85a9248)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xda1ac2684b)) (.fork (leaf 0x14227c4e821) (leaf 0x185703604))) (.fork (.fork (leaf 0xce19431823) (leaf 0x10a60d264)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023fc70881)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xf05d9256)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb956b236)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x122e3e272)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe3dc024e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1722dc5a8b3)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x114621440)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0xba1540e815)) (.fork (leaf 0x1b627c4d81b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xfedf63ea)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x120890)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13365f27c)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 18 3 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 32 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 37 4 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de39c678af)) (.fork (leaf 0xf61cc3583b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xd4da2246)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xf61cc1d833)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x154878))) (.fork (.fork (leaf 0x10aa13) (leaf 0x107607262)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe615429843) (leaf 0xecdd2254)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb5563234)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x11ee36270)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15a2744680d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe0dba372)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x17a2d4568a5)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x111e1c268)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x12222408809)) (.fork (leaf 0x1b62744d88b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xfbdf025c)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x108139) (leaf 0x11f88e)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x13d8ca)) (leaf 0x1ce38c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 1 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 3 (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f63dc798b3)) (.fork (leaf 0x18628c41803) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xdbdb035e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xde1ac33863)) (.fork (leaf 0x14227448821) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10ce12422)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x5a034)) (.fork (leaf 0x115197) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf45e1258)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x11d80a)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x126645274)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16224446889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xe65c5388)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be36c678cb)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11762726c)) (leaf 0x1f636c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x101dfc260)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xcd593242)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x13f84e)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d239c72869)) (.fork (leaf 0xfe1dc39857) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xced96242)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1422741081d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x151872))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x102dfe260)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a228448889) (leaf 0x14785e))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xe75c7250)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1f63cc6d8d3)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11862926c)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x19224444809) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xca15422843) (leaf 0xdcdb224a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023f44087d)) (.fork (leaf 0x15629451883) (leaf 0x2b5))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10de14266)) (leaf 0x1ba35462895)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x6704e)) (.fork (leaf 0x1722644b889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf5de4258)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbfd782ee)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x13b8c6)) (leaf 0x1ea3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 23 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 4 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x114a27)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd5da4346)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xba15426845)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x10218428821) (leaf 0x108e0a264)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x10ea1b)) (.fork (leaf 0x13e2644b893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xee5d5254)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0xb6d66234)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x139842)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15e27c4888f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe25bd24e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x17e2dc578a7)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1358ba)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x19222424809)) (.fork (leaf 0x1b62744d81b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xfcdf225c)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xc758723e)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x13065927a)) (leaf 0x1ee3bc738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 36 5 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1021e43a859) (leaf 0x1408d0))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xd259d338)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x14227c4d897) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x105603262)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x16a2744a893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xea5cd252)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb2d5e2ba)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11c63126e)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x146685508))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xdfdb824c)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x17e2dc4f897)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x110619430)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x13e2744d88b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12e82c)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc357f2fc)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12be50278)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 5 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 35 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x12622c41803) (leaf 0x142854))) (.fork (.fork (leaf 0x10ca17) (leaf 0xd9dac248)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb215c2a853)) (.fork (leaf 0x1822844e899) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10ae0e41a)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x85)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xf1ddc256)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xbbd702de)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x13a8c4)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x19e2bc4780f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xe45c1380)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63cc5d8b3)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11562326a)) (leaf 0x10e1d9)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x13e25c0f817)) (.fork (leaf 0x1422744d895) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xffdf825e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xcad8e240)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x133e604be)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 28 7 (by decide))⟩,(bitC h 43 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 37 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1dc2b837) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xd0d9a244)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x7e0dc17827)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x103e00260)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x13625449883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x129822)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb0d5a2b2)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11a62d26e)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e638c69873)) (.fork (leaf 0x11e23445883) (leaf 0x145683504))) (.fork (.fork (leaf 0xca15426845) (leaf 0x12681c)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bd))) (.fork (.fork (leaf 0x101163) (leaf 0x134838)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22844c889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xf7de825a)) (leaf 0x3883906a0cc18a30842044))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x11e80c)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x129e4c276)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 30 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 20 4 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023c4748d1)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd7da8248)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xa213c2684b)) (.fork (leaf 0x1c22844f89d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xce19431843) (leaf 0x109e0c416)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2023fc78881)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x12b8a6)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xb8d6a236)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12263d272)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x19e27c4788b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe35bf37c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x17e2ec578ab)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x11462126a)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17627c4d81b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xfedf625e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x120810)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x132e5e27c)) (leaf 0x1ce31c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 18 1 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 2 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd45a1246)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x106e06262)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1aa2744c895) (leaf 0x149862))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12a8a4)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb4d62234)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11e635270)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15a2744888d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe0dba24c)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f636c5d89b)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11161b434)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x18620c21803)) (.fork (leaf 0x1b62744d893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xfb5ef3dc)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0x11f80e)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x12de54278)) (leaf 0x1d239c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 1 3 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 27 6 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 35 7 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x18624c41803) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xdbdb024a)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xea1cc32863)) (.fork (leaf 0x1c22844e891) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10ce12266)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x5602c)) (.fork (leaf 0x10d197) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf3de0258)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbdd742e6)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x125e44274)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14224446889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xe65c5250)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee39c6b8c7)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x116e2626c)) (leaf 0x1f637c6d89b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1422744681d) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1308b0)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x121892)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x134e624c2)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 12 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 19 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 37 7 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e23a473869)) (.fork (leaf 0xee1cc33837) (leaf 0x13766727e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x122814)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0xda19416825)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1035ff260)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x340580a012223846010) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe7dc8250)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1ea3cc728e3)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13783e)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f63cc71873)) (.fork (leaf 0x19226444809) (leaf 0x144e82286))) (.fork (.fork (leaf 0xca13424845) (leaf 0xdd5b324a)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b9))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x10e615266)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x72064)) (.fork (leaf 0x1722644a889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x12d8aa)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc0d7a2f2)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x128e4a276)) (leaf 0x1d239462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 4 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2023c4768d1)) (.fork (leaf 0x102a03) (leaf 0x1418d2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x124818)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0xbe15c27847)) (.fork (leaf 0x14227c4e891) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10960b414)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae2644b893) (leaf 0x14a864))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xeedd63aa)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb7d68236)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12163b272)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14585a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1ee39c5b8a7)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x113e2026a)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12f82e)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xc7d8830e)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13165b27a)) (leaf 0x1ee39c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e23bc738cf)) (.fork (leaf 0xfa1ec3983b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x10313d) (leaf 0x123816)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1622b41882d)) (.fork (leaf 0x17e27c4d88f) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x105e04406)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xeb5cf252)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x11a804)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1388c0)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15a2444688b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x101147) (leaf 0xe05b924c)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ba36c4e89b)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x110e1a432)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x12620c09803)) (.fork (leaf 0x1b627c4e89b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xfadee25c)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0xc4581300)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x12ce52278)) (leaf 0x1d239c71867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(pinD h 10 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 35 5 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x18622c41803) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x12589a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x20238440861)) (.fork (leaf 0x1422744c821) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x1338b6)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x87)) (.fork (leaf 0x16e27c4b817) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12c828)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xbcd722e2)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x125643274)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16224447889) (leaf 0x14685c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1288a0)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1be35c678c7)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x13683c)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ba2844e895) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1005f93f0)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xcbd9031e)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x1346614c0)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d239c54869)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd1d9c244)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x620bc1682b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1528f4))) (.fork (.fork (leaf 0x10815d) (leaf 0x131832)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13a2644a893) (leaf 0x148860))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe95cb252)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xb1d5c2b6)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x11b62f26e)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15623445883) (leaf 0x145e84506))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xdf5b724c)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x63e))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x10fe18268)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x640a813024043084)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xf8dea25a)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc2d7e23c)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x13c848)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 27 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 20 6 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13f677282))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xd8daa248)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822844f891) (leaf 0x15687c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10a60d418)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x2023fc60881)) (.fork (leaf 0x16e27c4b893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xf0dda256)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb9d6c236)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x12363f272)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ea3945a875)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe3dc037e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x114e2226a)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780e018) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xff5f725e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xc9d8c240)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13365f4bc)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 18 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 2 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 32, 48, 80] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 37 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de39c6786f)) (.fork (leaf 0x1f61ec3983b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd55a3246)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x132834)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe615429813) (leaf 0xed5d3254)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb5d64234)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x11f637270)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e2444788b) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12781e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1da394568a5)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x111e1c436)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1322240c809)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xfbdf03de)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xc658523e)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x12f65727a)) (leaf 0x1ce38c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 36 3 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f63dc79873)) (.fork (leaf 0x13224444809) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xdc5b124a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023c440871)) (.fork (leaf 0x1822844e821) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10d613266)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x5b036)) (.fork (leaf 0x13225c4a889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf4de2258)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11d88a)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x126e46274)) (leaf 0x1ca38c628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a224446889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe6dc6250)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ba36c6a8d3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11762744c)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1025fd260)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xcdd94242)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x13f8ce)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 7 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 29 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c1e7478abe9e0b3a3c55e4f039d1e2aea746ce8d15693c067468ab29dff3a345584efd9d1a2aba77dce8d15593a2e7458a969df33a2c54a4ef79d162a4a77ace8b15213bce7458a8e9de33abc5434eef9d3228c2776ce99145d3bae74c8a2c9dd33a645154ee79d4a283a74fce9f13fd3b9674f89fc9d433a844f84e959d4227ba754c9e11d523a544e94ee39d52273a770c8b30d913b7e45a82549dbb22d40924edb9162043276cc8b500713b5e12786c7118d3b563c0897d0f093b4e432849f0c2d3b4643f86e10fd93b3e45c80731d9b0c540644ecb8e661e743bf4ec98b9625342e44ec789d222743354ec58ab21722761c52f0a62234a760c0cd11713afe5e08bc31d7b1b8c12988c29d772e8c73a8ba49d732a642a98a9a9ad722e40648d6b019d3ade02f805a9d6b22ec2d4845d05093ace45d85a7128e1692758ca07141237de25088bc9d2312dc03b88be9d172a2c7398a8c9d1b2aa42b28aaa9d372a644848a9a9d2f2b145638e93829215ec45d4e8f956e39ec55c4e9d89c2027c4604ead94ee29d44818a4a9beb297c05f8a609d5f3abc5388a5f14c23a8c7578ea71d3229c46fa8a211462290c7578e991d4a29c46fa8a7314ae29645258a3f145e3ab450f4ea3946a23fc51b4df594c2297c50b88f314313abe7578df51d3228cc7538a251d46285474f8a051d3a3a3c7498e971d363a347458d4d1a962652745ce8b13453a3674689b09d373a6c4dd4e979d2e2722749ce9313b13a3e74789e89d3b3a744fb4df59d323a9c7528e9f1d42291c5248a35146e28c45108a23142e286450889ff13e237d474a8e9113a2274c4e689c11bee26fa6fac9e113b627740608df49d5f3a647538ea514b629745258eab148628c45118ead941e281c4778a089d57292c51a88fb146d3aa675489bd1cde26fa754ce91138137d628a88b89d33289c73c8a289d4f3a947518a129d4b3a947538e991d2a3a444f189e513ba27444e989cd138237d44df4ea79d4227ca752ce9f14013a8e7518ea11d3a27d2751ce9f14053a864f58e7713d93a7e4fc8e7113f53a767478e9913cd3a3e7498e8f13ad3a4e74b8e93138d3a5e74d8e9713713a6e74d8e9d1a9635244c94e9d9d16268274dce8d135d3a667478e9513a93a3e7498e8f13893a4e74b8e93136d3a5e74b8e991a92351c4c84e999d16267a74bce8d13593a567478e9113853a3e7498e8f13693a4e7498e951a8e35144c74e959d162672749ce8d13553a4674789b31d223a4c6a18d4113153a4e74589989d233a344d34e8f9d1e3a446a28d4313193a46745899a9d1f26a4746c8b513493a2e45889969d1300244a2800a9d0f00244a1800a9d0b00244a0800a9d07002449f800a9d03002449b800a9cff0024490800a9cfb001447180069cf7001447080069cf3001446f80069cef001446e80069ceb000446d80029ce7000446c80029ce3000446b80029cdf000446a80029cdb22dc45988ce9cd722d445888cc9cd322cc45b88ca9ccf22c445a88c89ccb002c45780089cc7002c45680089cc3002c45580089cbf002c45480089cbb22940054e5b911a002a72cc82d0015395e415800a9cab20a40054e53904e002a728c8250015393e37b80069c9b1bd40034e4b8de6001a724c6f1000d391e37780069c8b1bb40034e438dd6001a720c6e9000d38fe37380069c7b1b940034e3b8d72000a71cc6b7000538de35a80029c6b1acc0014e338d62000a718c6ad001538be2b880069c5b15bc0034e2b8ada001a714c56b000d389e2b480069c4b159c0034e238a86000a710c4cd000d387e26580069c3b13240034e1b898e001a70cc4c5000d385e26180069c2b13040034e13897e001a708c48b0005383e24480029c1b12140034e0b8906001a704c481000d381e23f80069c0b11f40034e0388f6001a700c479000d37fe23b80069bfb11d40034dfb88a2000a6fcc44f000537de22680029beb112c0014df3800e11240024df1800e111c0024def800e11140024ded800e110c0024deb800e11040024de9800e10fc0024de7800610f40004de5800610ec0004de3800610e40004de1800610dc0004ddf800610d40004ddd800610cc0004ddb801210c40054dd9885a00226ebc413001137561e880089ba70f3c0044dd1864600226e7c3210011373618f80089b9709940024dc984c600126e3c2610009371612f80049b8709740024dc184b600126dfc23f000136f611e80009b7708ec0044db9847200226dbc237001136d611a80089b6704e40024db1826e00126d7c135000936b609980049b5704c40024da9825e00126d3c12d0009369609580049b4704a40024da181f600026cfc0f90001367607b80009b3703d40004d9981e600026cbc08b0009365604480049b27021c0024d91810a00126c7c0830009363604080049b1701fc0024d8980fa00126c3c07b0009361603c80049b0701640004d8180ae00026bfc055000135f602980009af701440004d79809e00026bbc04d000135d602480049ae7011c0024d71808a00126b7c043000935b602080049ad700fc0024d69807a00126b3c023000135960028021000d358e002801f000d3586002801d000d357e002801b000d35760028019000d356e0028017000d356600080150005355e00080130005355600080110005354e000800f00053546000800d0005) (ReplayFast.packedGroup 6 0x34a747c2e105ba234274dc78312fe1dfa841d0831d363a3c7468ef9154e3a2c7778eed1d5e3a947538e99150e29d45448a351d5637d451b8a7709e628226faca0f144637d451b8a3514ee29d450b8a19017a144c45c4df59462287c5178a4514ae37d45364eed9dda28fc7788ead14a53bbe7788ead1dde295c5378eaf15113a6e83a8ad0a1072b94571908315a63a6c56a50839df22a8c7808f091d4341d45674ef99df23a8474f8a6f21063bbc52c4ea1950a3a7c5348a5f14c22a0c53b890514e93a7e8418a5514a63aac842ceeb1475420e7758eed14813bae7759083210a3a7c75090811d5142167588a0ca10741a450e5081a10222e44ee847113b542064ed8ff913b941fe5ca8e7f172d41f65e78e7d17a141ee80d8bdca0ef41dc45c8c850636320a83bcc831f6a321283cd07920ee231c672881519cd41e645d8ce50776339a83bcce5075a339a7c9cf931a1e40ac6864f939f26231a773cd2f1d0e34c274bcd371d1234e2777ceed148a3bbc8348ea714413bb67768e971d623b9a74bd069143d41d65629075158a3a5c4608581158d41d645d814d158d41ce0dd88bea0e33d7473486fb0efd41be45e886320db1544306506b917e158c34786369eff3dfc7ae884ea0d3285c7488a18a0cf29d453b853d0a6e39b2832cc0b183a307c6088c13180e24c45fe4f5f917e158c3478f5ea0c739b4830ce791cd5417e37e8f76a0bb116c2d4505b8ab2171a82cc71b11a5415e46187050e1e119482a8e6d0e26234a82ac711209540ce81990538c2622f2828c5510c25413e40687f6a09b33241c88ccaa0971c5c7365049918e393472287d0a08f134c22c8452a08b1594748862b0375410e45e88650c1d41062e28e271c1a39b281fc74f118940f630588bc9c4f170471385c4a0770a441448e6aa0731a742ae85c0a06f2d2c5a68651117940d60e288bea0670fd481588c6a0630b446e282d6a05f22ec0a383af02d940b62d188ba9d273a4c2c088c0a05721bc45e50299172147480b90278a4e39b2812c8610f5e2162811c121037540861bf83811cd5407e04980951ccd40761a283431ccd406e37f827b11854066462875312ea1d5280bc8b90a3a385428c50158ea22312809c3f3065e0fa2808c7cf118d403e29c853b11a5403640087fd0ff61ffc73685330a6a234a805ccc91006332a804c76d0ede39b2803c78712b61e22802c1091ed9400e463838102120d6a800c92f07453ffe463838102120d727fec8c1045204f47a34ffb8f361e844694ff9806e11cc4614ff7913a1cf4277877e9feb2d2c0ea8b4c9fe714fc2a088d29fe3179c2f288d29ebb1cf47ae4fef9a2a104468b4f83918219d47c14f939a1a343c7c9886711893e0e460857709aa1a547c14fed8dae3e8c7f5c8051012234a7d8c7a51f613fa657f8b149fb715847ed4fe781a222e27f2c8c10aee19a27f1c8bf0d3a12bc3028f849fc3123c7b14fdf83f623027eec39711a13f6e4408f371fb31fc44bc87f49faf15f47eac5490a893ec63528fb09fa733e47418cfa9fa3246c0fd4fcf9172088c0694fcd918208847bd4fcb98aa0b9462b4fc99992332c406880f1cd93a4603a8e9111713f1e6178c409f8b323c7408c909f7334647dc4fc3917208a40664fc18c7222fa7dfc6dd1c721fca7dec6d71cd93eee4c18f769f1b3e346914fb99f1a34827cdcf9b11893ede3fe87fb11a53ed63d5831711853ece2ba855f1e993ec644b88a69f5f21ec43b88d29f5b1a7434a86a71ef622fa7d5cfab0a3d3e8627a84f71f423eae4a485209f5322042ad87ec9f4f226443d869b114d3e9636b8e491f471fbc4c487f29f4313d427b851e9f0b3e1445f4f9f89a212327cec5f50a893e6e15f892505813e662e785d311a53e567418f949f2f33241c18cca9f2b0e941bd83bd07a53e4e68683fb1a1d3e46387894d0e193e3e3b588d29f1b34747428d1e9f17158c3f64f898d3a3e127c0cf8111713e1e79b884e9f0b22042b1862e9ef31ce47bc4f838cc625cc3344f818a32255428d4f7f8c0a180c7344f7d89b614227bdc8c103523d927bcc7371cd13dde26b87a30f053dd670e8e2b1cd93dce2e089690b853dc670f8e6c9edf22ec2d089690b3d3db61ad892506b93dae5a581cb16993da60fe88c09e5f3cbc4624f679e6e3b427b2c1f911813d8e39e860509b612327b0c7330f3a1e227afc8bf0c0222043174f5d8e7639a27adce8508293d66460822904053d5e10188c09eab0cd47684f5384d6099c7334f51918e0d5c1af8daf06fe39aa795c2711e553d3e45f88830c5d3d3673985fb0a8e15127a5c5fb1e9321944284f47840624740fe4f4585c60b7c7354f4385c2100416a4f419d12225c40d887b114d3cfe42e88771e713cf638489790e193cee432886905753ce642b898310a53cde3dd87bd1cd13cd62fd896f1cd21eec42c4f33918210740d8815903f13cc619483e89e5b1d8c7964f2f9e2e1d4c796c7651cd93cae1368e669e53157c3de85449e4f172c4b285c49e3f0cbc1a388c710da3c7a792c0d701b239aa791c8bf08123c8603881ba9e3f1b143ff87d09e3b0a941518e669e3722fc0e2890d03813c6638588c29e2f23143a88e470ea53c5614f829d1ccd3c4e69f8d4e9d773aec5d74f119d762eb2787cebb17553c3675d8ba89e173aec5d34e8f9d1e2b0a784ce8f1581)) (q (ReplayFast.packedGroup 6 0x3f4e6718fd2a33f33847e9508199be420283bccdd21013b8e66d8ee29d2b320474a4ee598fe3b927e2cc7d1f8a41dc6444fc59f8a3252859cc011d7f41ec5f54ef5977e3bd277ecbbd1df93bfe5dd8efea0fb2edc783507b9e1641ec83e8bb51d7e2f1283ed07d17a541ee83d8bde9d772e1475d4f1197063c42787cb811e1d41fe5be8f0c9e174674785907f16f642cc5c5507fa0fe2e628cecb6523372d3c8cccb39232f2c8c8cacb1323272bf4779cae91df741d456b4f0394f641a283ad07920ea3c0c77d8a9d14f23bca83ad075159141e65318ee794722932774c9cd1dd13a5e4e58ee89e273c4c74b8ee71a693a5e74b8d3c9e273c4c83c8ee71a6541e674b8d3a9fa73f4c67b907919d93f4e7e98d00a103420467a907919d542067e98cfe9dc73b8c679907919d13b8e7e98cfc9d2b3a5483b8c8c9d2b3f1464c4ee59dca41dc6454ee59f8a325a758ceb120ee321a758cfc519253bd677a8eb11d7e2f32758d07d17b53bd683d8be69dfb3bf477a8ebf17953bd683e8bd89dfb41ec5f24eff9dfe3bf475f8bc89dfb41f45eb4effa0f62f8a783cf071dfe3afc5e34effa0fa2f52783d07b17c13aee75d8f0721662e4a783d07f17413c467888f0721662e42783d07f173d3c3e7878f0721662e3a783d07f17393c367868f0721662e32783d07f17353c167828f071dee2a8477f4f05a0ea2b32834d0691e0a3bf477a8a9ea0d341d45654ee99dd241a47588ee51d2a3b8c84051918aaa22f28c7c3350f6a231a8c6ccef215233c28c5c7b90a9617ec886505998f231dc82c8c77061231e282cc79511893ed67da831b1171415e31e88c30c82190c31f90570dae39b4232870920aa41628c4ce7302a2047407e504f8dae413a8c3ce750df61b7435d51859182051c843505b8b9a416a852c863118e21a443290a506bd460e739832d020603f282ec8bb0ba2417284bc863212d411e73790469fab39cc7ea500d9ce201c402d5005918e0e04802500f8ff61ff4807900ca30339c402f829900b53ec6739814f023e03f2744ce891f6145fe7388f9e9eab0c9c7aa4f639ce23d8a7d3ce891f4d3e867d088b8a2fb22fc1b98377037545ee137826904e63b2c4615179a1121aa28bbc8630f6e2142794ce731e5135b616b892905b135c645c8d711ada034a8bac2db11e20b528b9c78112b21e228b8c8c11fbe244c0ff516f917a18544a88612a2db1a9474488210f52229a7b6cf6d118d3ece3de8fb29f233e44461516b9cf202328b4c637117d459e31988bea2cb184445e51638c1e22f28b0c6151179457e31a88bea2bb18c445f4e7f9cfe1aba8adc5a91175456615d88c4a2af39d435d51559d0620ba8a9c7d1118d3a16742888ea2a339f437c514f8e0a230a743ce870855453633288c0a29739e426751498eaa23127a0c7a11e813b762b28edca28f3a4445b84b8a28b1d4c46251439cee121a79ecf3d1185450638788c2a27f1c34461513d8e0e230a89dc709118544e61ab88c6a26f39cc07e513585722312899c2bd118944c615f88c4a25f0b0c462512d9d020c92895c2c1118944a673d8572a24f39c402d512586be231a891c355118d44861ad88c6a23f0d64463511d86ba231a88dce8307a544660b988baa22f05b445d51159cee012a889c169117544460b788baa21f05c445d510d9ce61512885c1bf117d44260e088bea20f06f445f5105838622fa881c7d3118d44063ea88c6a1ff167c45d50fd8b4e22ea87dc667118143e630688bca1ef1f3446350f5819622e2879c0c9117143c60ff88c0a1df08044604f479e8e2302876c51f117143ae738848ca1d3146445c50e78a4222e2872c51b11713a8e28e88b8a10b197c46050c9870a0e244684ef79dee432453f8ead14ea29dc540852d117229845328a4f210a28d474e8a369d3f28d42768a36a193432474f8a6114be3a8c74f8a5f219243948428a5114723ba48348eb11dca3a548408ee31396239c4e64ea39496293c7519084a1cb28d40488a36a1c7088c10250e1918219844b58664a1bf22f424f88650aa6183286ec16b1175436e3c984df1da9436613a82791ccd435e339849f0a19435645c823100660322869caf90baa2bea868c3331ccd433e744841b085d433606788b89d8b17347625081a102277a74fce9f14d13e4e7c98d12a1973e4c68850c99d3e29aa758ceb1141541a68348a1aa18f22fc039823120e5431645e849d218722f43208610a18330441438c12a17f2d2c3228b4ca17b22f431f854d0c2942ee45e88d32132190c30850b998aa1d9c62b50b78bbe067c73690b59cfa39aa859cb8921122e1a858cb5916b62d2c5a68b3f123e2cda857ce9100e242b631788bea15719c433050a98796207c46150a784960aea852c24b1189428e45f840d00d641ca850c33f213f0f1484a509d918a0a4c18082c2a137048434788bea133217c42e88d2a12f231c4328869118a092c1ab5095925a0e8a849c8c7048e0dfc1ad5091918e092c847c3f306ad423645f80732117103483950898d322304113822f117e1a8c45c50879182082c7ef4ea99182082c0fd8ef1836606c47334df58ac61702755c8c7065e0ea41ab4e999cde114a753c8bd0c2a25843084ea5917a218c757c54b0c193bb66d08dbf1ccd3bbe45f855b0c7e18ca7c4cf89117d3a2e39587271cd13a3645c8ec111e2) (ReplayFast.packedGroup 6 0x4bee7058e070a0d4be645c84b51f014bde2e685590b854bd672187eca5e7230410581471ed14bc611488b8a50f30ac61f8c4d250d4bb697688bea5df1ebc42952ed91024932975d0a922754ba679b8852a5cf0e94468528d9182088494652e58b9a39b2971ccc323ae4a0c970ccd119a63e5c65c8cbca5bf1af48ab52dd85220a1296dcb4b0c8e2d3296cc3b525a53d6e1fb8f5aa5af22f432092d5893a3ab2969c3f91d0d4b4661c92cf9892316a834c49f1d5b22f48b1895d22c93be677c8ead20d14b36030920aa543082c95088bca5972fc460352c995f2178c57d4ed38a9a19f476952c7918a01841718f9aa58b2be40c98afaa58731541788c56a58322ec735920b004e491295fccad19794af645c807321e537fe6fa85631bfd4aee57c85df15f54ae65908b28a56f08a47b452b588da39a270dcb4b0c922d32804cc552012315a710ce211c364512959c1a5034e399a958c21f1ed14abe033916aa55b230c89d89771e314aae460820b027a3da294ec8bd0c7e4a72954caf90bb62bea953c2431ccd4a061be92809bff37fc2e452a588ce158c40e85d10b854a1e8e491fb239631bc8e68ee5250d4a5631e9294a54711bc45c524d917e18fc92652a18aa222ea94fc20b1176084482888bca53b22f4108820b20a6153445d529ba21a39a294cce2d20a54a5e45c822921e54a5632188d2a527313462f52919762494c5d9528f918208a4946c1531ec94a2e1118f7aa5131b548a05287a3a2328c9419285996233046685283a3b241dc7c691a11e123ee477b50ff8aa243fa940c37b11a143967008e0b21c949fe3208e6ca29719048a5527d844622e293dc5750af239a293ccb29167d49de2a690f8a4eb124c875527391823d9448890f0a4e322fc2ab863f22d149be0a3926d87564002935c49f0cfa1422934c675248d499e863926324cb15943f65263917e103409190c6a05721c481588c4a4c3382c703850aa4bf43e470d9052a4bb1c7438c88d2a4b7149424c850ca4b3231c1d788bb0aa220548805225a44a22fa7f2c6711fc9495e20488bea4ab19c491a866aa4a73b5c12688c49f6f1e3c3cb8fb6a097412c326864f24a5412e325864f0ca2193482588d2a4a71c6c7365251a1520f248a7524f8d86461a885d10b12164422926c55b22d1492e748806f21d1492633892478aee19aa90cc3f32431491645d9117120e4462921c8c504920b7c8975241a1520f0c8a7523f903a37d291ec5850b0639a291dc1431ccd48e6748807321d1440e46388d31f6e204488152378d7e1b448ab5041a29e44ec71f9040a46b15fc2be8e68a4670cb41958e66a463047c89b522f827644da7eac57d1fa948b62a78e6ca457153c8b152298f621ecc7345227918a12748b28e212289489625486411f82259c8af52178f62485a911d02b07e62152910c4090822213a8c4c1a52311487e3ff88011cd948768c783270676231c90dc86310a1441645f910511ea40d290cd02b10a1485e3609186a1a30cc486852158212443a909c1af035a399a908c18b031e3d12907c20b04264532906c11d226d444e889890f21b9482e0c5818f1cd548261f983e8a40f0884105813d040940ae81583fb118d481645d8029031e4442901c27d04fe399a900c7b70f7239a28ffc5f1117947f63ca8309118947ee62f8c611f9631246198c38a1f723042bb867121f547e6460858509e242128fbccab197d47d66558cba9d63327c63d8eb0a3e7316463451f1986e312a8f7cc37188d47b660a8c28a0f741ec601507d97da300a83fd07f20f947ae5a88b669d6f2d445b65195964a2cea8cecb2516813bce7798b14a0eb41d45784f0b95b22bc2783d07515d53c3656c8aeaa1673afc8598c169d7f41ec75f8c04a0f741ec7868f071e162ee283dd07b17dd3c368cd8f0d233a2dfa8cdd19923362da28ccd19723322d4a8cbd193232e2cf28c9d193232a2c9a8c9cef323262c5a779cefb1de62c0277dd0751df62bb278ace711aaa3c5475b50759e0641d456d50ab82a6230409f8157215622ea8f4ce710126017c0d3805aa0c70a4438a871f0512418a85bc5db032e42da7cec5830f6639cc2af854b1f393e7e39c84931ce217f42588f9e9fb7378c6ef8fda9fc339c42528fe09faf39cc3dc86071fad479e3d684bca3cb208c36751e391461dca8f0c8a30d99477e1198126a3bb0c7407851db879a068a7c9c3cd00753b9e21481daa0f3109c0ec4eeb884e043a77ccef91dd541a677c8a6520d241e453e4f039df23c0c7738a669fa73f4c7c9519fa33e3e4a8d1cfd3234547668cf91a2a3af331c66b51d5998a335a8e9ccc719a947466628cd4a39f329465b51cd994a32d28e5cc731d2947266298c64a38f314463251c598a6318a8e1cc5118c547066178c42a37f30c462051bd981a30828ddcc0f184146e66068c22a36f303c61151b59dea2fe275dcb731d7546ce5ba8ebaa3632d245ae51af968e2d728d6cb4916bd46ae58e8b30a107420c58651a9a1062c2a775ca651e053be677c8eeb14793be651c8a509e27349c7894ef79a4a3c4a780cd271a553c266928d2aa34f469c57a4ea1a34e2bca841d1a721062bda782cf0515b9469e8d38ea11e123c0477b8ef91549469e7828ae0a34b3c1456f4f139a523c4a7c6cd1b1f193e4e6858f92a34734247c950cb9a0e432a8d0cd052195))) (q (q (ReplayFast.packedGroup 6 0x433299aca7714ea038499f88b8a647231c6538cad1986475c8ec8f8d26463ee48d0933520ed507e608828f18255076609828d18213ac66088931182547ce8f98eb0a8371cb414b88c4a833230c3d1846f22754a26461879d2511505e20f88a1118143a645c87a321d150563d187930f15446645d911911d2443aa09d15f12c6459a815d02b117950462718a371df2298452f933f011e292c781540f9172088c86653f789b6124c2f793f6a81b05040a28e66a81725b481e5409852e231439690da9b9337247355407917e2cd485f9405967e2d52942d35f25094ca68329328a8071e8c45c4ecb9d96255c7b054018f12255c3bf530590ca4c129ffd30511893dae7fa8f6b11a14abe79292aea7fb156440e85c312d6171a9fdc8bd0c7e3ab27a7c8bf096618147a753f98e621cd473453f78e6a12cc87550c981b603748648f24a5cf0e9c97350b196b642c459a8b3ea7eb22f4432849d20794fce14b840920254fc687788f91ec93eae7d588b8a7df11b42bc93ed88b23a629f5cfb50f4635aa70dce731e554b6e96d8e1b1cd94fa639493e78f261e029f2d1fd2331411e2bc9046a7c722fc2069022a7c302649ea53df96c607dc5b053dd8be23e1a7eeccc9199641347ee53db96964d445a653d99176082c88b5399a7321dfa853d1fd0f26429c46253d7833206744685191a322154c45d53d580de449a9d0c3991cd620349d053d3a3fa1e129e8cc5f19a231bc6608ee5279f4d7c65853cda3fa14229e5c92322614f2624d8e6ca78f13c42778e68a78b231412493baa78743cc47b90f4a463054491853c19106216a9dfcebd22e94ef616b892705a94eee462912f11da44ca9dcc11d20e54ede3fb89650fe14ed603982d6a76701cc45c53a991760ebc9d451f9a3f223029d8c5f710ca216a9d7c6011102216a9d6ce7705da39aa9d5c5f711794ea601590dca74f041c08188bb117a19c42fb93a590ca43e29d1c8c5228a219445e4f5f9d2201cc7af53a19cee39b29cfc6df22ad4e76431885aa7373b2c3ce93998dfa41c29cbcff720e14e5692986c122b14e4e0cc819d1d1d35a66b48e8ca72342243479391117d3b4640e8ed0a1f743ec460539180e641ca9c7d08922d147e634791f8a71b1ebc43f885aa1f71a3c87d538b917a041408190f92713218c463538791764644888538580e643d28c8c10b2322231a9c1cbfd18362fa483e5327a64e06ac45f53819102213a9bfc8b901ae01a4866537d9182108404b92f2a6f72be457d8197033e39aa9bcc07305a1409e29290269e77218c79d93778496231a9bad0dd1b56445a9b9c8b91d46254c873537188de3a8a9b7c0db01ba23429b6c117226d4dae34a9248a6d301c48c05367884610744285365828a43727c3c8811f0d46664968284a50f231489a893322b13a5e3d184e90efd4b8e73d8e6c9daf23144328ed6a31b230426f889d21c14a0e941918d25c54a0e463918d1986475c99a9282a0b3463482c8e97183e30b460c9286a34b4634941519fa31a467a8e5d05923953ac674b90591d613b8e8c68ee29f8b41647e24ee99dd2469283fd29120fd3bfe9488efea64b3ba4992919916d93bf69488efca36b4a448da4ea19dd23a82782cee91e0941d69928ee920e9469e77491a69d7f3ba494893251d7d41ee9928ee9252241ea8cbcee9264a465a859d3251dd24a448598c289e0f4c947748f06a3373ba4992919aa6c74c94774919916cd3bce77493251de53bee77493251df53c0e77493251e053be677493251df1464e774932523262d028d5d1a9235547668c691d89fa746347e951a3a31a468a840d18d210141de8c69076a39f3a5c8e751cd9d2e4732772d0591dc93a5682c8c751d294d8674b8ca0a6bf3a5c651535d89ca1cf43bf535b918a092c180829322b14d66749814711754d5e0ac815b1ccd4d568588b1f16514d4e45c8ded08c640a29a8c64f0c9a39b29a7c8bd0bd64d363208ea6a69739b490f86d70fe54d2645d820b028e43729a3c88125df2184977502d9176456c4af902ca68b30448318c12a60b1e4c9825343918611bc40e914ea68322fc440856322d14cfe53b852d14e94cf64628c351f964b4299dc7af243e440299cc8c102a64cde11090eea66b402c66853339182088c04790f0a6634c947748efb21a63fa2997c8c10416051c7ab532d88be115c74c532b8be217dc45f81ab04423d5a994c8c321823072841d18d19864b848eb91a320ee4c867c691a11f724c8a8aed15d12da42b2993c5f3117946a677491a9264e2b9c75c932121054c9e75090829d734b145694e979936463c64e4ee995323ba454c8a9b1d2e3ae445e4e97821622ea774c8c723222a6a992d3251dd2117474b532591763a5c0178ee8a64734b478953219e0a469a98fc4e5095e43aa98ec8c1011e08a4955531ba1a62b52950c211254243e298cc8bd117e19047568e1322bd48560c59214a62f4b1c9218e6aa62b3a4425a82d4a627139c2348e98a623094416f9174a5eb4bd43fa530f8f46230a986c4e509ce39a2985cdf7093e44aa984c94f0a154c1e294852b11a53b5e4628ed7260b127c80a522b9bee127c7cd52ffa5fe253c9155303917239b42329028a60322e429284a921d945fe257917ea45722f431f922aa5ff22f431f854f20a538ae87c8e2b22c949de45e867d24ed4bf618487991189) (ReplayFast.packedGroup 6 0x54be929824b260954b6072828b22594d9645d802526c94b8e176876d25c53d8e74880731ec622fa9bcc40d26f135b617180691ad94386460867321c154ae8c89160aa53304481d8c12a0cb30748328c11182653b45f8871527b6549e8d38b5516d551c6608947118255496a4191fd05f63b52a91c2951ccd547614b951c9b3f367c8395521a84a32b2a8fc2d112660b4aa89d513109d54767a2931105ae01a47355305a60a2312a4ed0c32939546e08191389b2345646c8912eaa33176c2e14f0f8242460a8d3d1a71e1d41fe8d3907e9e23469c78851b3a34e46ca75dd1a71d753afe8d38ebea0f7469c83d50b3a34e42caa8bc0731ada35ac7a25515918e0fcc1949124aa2725bc42c541589ae5052a88c8c51cd63d14122912aaa1f4f8c0d288bea467231c733810324654b8e9718e6aa467231c91990211ed954366fb90eb0bfa22f2975c3c325d5368e6d193510c7e44126d1ce6d26a219048824da59b4a368c887550b99724a44660928323ae32b48d28ca920163342a52c8bd093e5292966c8c104423d92898d12f22620914966550991861e8c820550787e23a1aa82c8c1083a53c2a81c8bf0d3a158c254915caa0322e4039940ea31715748c54d7f85361cb44624d7b9af635fc83954ff880a103c42b528590ca1c9442951bf97e2302c99491b7185a46fc61e91c3189a50bc62f91d1288a4a148d2532998164ca2a7ec547270d53ee149829b1da93d263948f48a9f322ec0159348a9ef1354339866aa5732d6485890bf257153d645c80351d194e3e7b48fd1271d50de2339436a9e74d4445e54f191824ce447c928ca87f1bf4a1f54ef95f217a457d4e2788de1a5471354ed98221c7c60954eb96ae2c7c8ca54e98dfa11b48a74fe58fda26143f750fb8bd6230434790fb12b63f92a73c367197153966668ccf201632a48fa54e39992332c40794b6a9c3464489c54df917252048d65191a32222f2a6ec8bd092e17f487c54db88ce17442e253c9a7922312a6cc89d0bee4daa816c8bb0ba2115c8164da7917e088c8848da720e5535e4638eab075236be6d79124a7934f2479750859182180484254d5a90243e2a69c3af028e4002a68c22320e552ce6ef8de30aea15242ae94b2a99f22e445f806704463f3c6c99108a99b22749d754cb8bf617f473454c98a9a18fc2e69128a98f158488654c5a4fa49caa61d491109d530681583f310ad52fe039831305a152f629985391f91469e5bc948116ed473e8e791a729762bba8d3d1a7160d52ee57c8afb12322b9aa5ccc2729223092a5bccc92742332aa5ac8bd10c643e2a59d2012535404645e85f710ca127c8c8867321f143de87b8985202152c681583d510ad4216460868f0b0e4212a57c8c310321c6c89e54ad8bf222f2a55c191031a2342a54c49521d5529e45e88650be23ab2a52c8bd10ca19f42fd9452a94716642cd90f8a86b3bc4a1a9136a94330f46688c4d1982317ca2293cea93f2b5478588bb16062c149628ae71e193f464608fd11ed14f9e74593e6a8370a5ca0d93e711894a2e94588c0a93b38ac736549b911610143f65499917e22042f8924d24fe45a29eece751bca3bc495993dd117d525ea418f5d0efd525662d8c5d217231148f74f8f8ed23e3a7fcc4711ff222e2a49c02f1d31524614d872911894be645c87a725f152263949488a91f1ccc3cf877ea35b23047ef88fd21dd52264309488a36346c48d68b4b169a2d0c59b891f1669523646388632021522e45e886324bd4cce0d49332a91321444b888589deb108c44e8fde9dff22e452f8e9f1df14d7e7058e0121cd472e8e5935e9d2b3a549af51cd9d2a4732787cf0f1dfd3a867508b06a39f469c584535fa6be473a948d35f19653f167e28c5918d93bf677e92911dea2feaa43cefd17ed4d8677e8bf49f8b3f149b04ee598e23b92a1ec0a12879521674e84d91171520e74e84ed1171520634088bca8ff3a7427588b8a55f358c957533ba676231a913d227117951f671c86dd1f7e259c3fb54578e52515aa04c2a1281151ee2fb9176a42b485445d53539bd64d4a97fd2ff117951e626a86870a523a8a927c7b1249d49661d49258a8ef21843d78850a8eb17dc45e4f159aa23c52a39d02b10e5411e2349046a8e31c5481d871f25c54e861cd93a0a7e34fc44605231867e48c2a37c5ef0922129487552d9860a4b62a36c5f50a8e15f488652178e4e485a770d2531dc151ae92988b30d953c2e7748f0aa8d312542598f62a8cf1e4c26b8784a8cb108c42a54639172019c8664f1b9e3622fa8aed15d117d40d62b28563206a518611188bea1eb21fc42c4fe791723f9c47e90f4a8bf219442a545d867a0cfc733545b8bee2142a2cc68f247a19aaa2bc89d276151567399432a8a7151c87c545189be513e347860124d15136392887f25dd512e45e849f0cfa41baa24c87f1e71511e22d8e6ca88b31bc772544388de1702a20c8c707660dec892543f88da4102a1ec0a31ccd50ee2a5910ca87322fc110811d206950de2e885c69e37088c78d53c18be24f02a1ac3370672399aa05c8bd281643e2a19c0990136399aa18c8b9219a23ac7f3542fa3964732a16d41d283e2342a15cefb1de63fa49628ae6a8531e4c3c2542798b650969b08c6b1f893f0e45c80351f85442e88588bea84714344a3850ea5cb174497254219f6a)) (q (ReplayFast.packedGroup 6 0x487ab1ecf0d1fd158ee03782d0ac7304748635611ac22332a894c55b1002153c31f9128ac6f3fa45955635aa3e36f476fd03105a23af476f54438d2a510ab19cfe923294b8e62a8c5725864b8a7dcc55b101e3f62865d0cb1f7155c6ab891ecac6341f4a3891ecac5f2fcc60352e38ede4b8ab16d1952ac958aea128bf118b6301cb14cc492c4f3064ad68c38ac4b118c2e14e7995f22bec9bd8e792bad41666228b4325722dbc7889361167e2d548dd8c0916d630748d395a717e247046039058ac4732b4b10cc49284d587e5b591a6ac3b3fa45958b3eac3701cc6d3561999a241dc9905617a9963d22b0ac0eb11a1435603990d4a337466c83f56139d223eaab08c399073639aaad7cebd05a1525661d8c49292a56bc62d560f835a4832b06c55b101e1fbab05c3d91e3a366c89c53c380e64f0a6b9c8b91f6a1e748668f251ae6370c16956098ce222f2b03d07d23d958162f685ef1cd141b645e886d20d9580e5a59583169936d67b28db51fbd57fe36c95fea8c3230499385f128c23d9293bc8bd0cfa49dc9138e6cac0315947b954d1a9a222faaf7cc1124ba304a96fc6d325bd576eaed95eea21b1574886559da24a4484815959cabff20343f755fd9182027494755fb8c96234a8aacfeb22a957e6afc88bca8370a84a0d55f990da57de2a8940aa2a320348a855f5a38650baaf9c4df09ae4a2c45c55df92ce577aaf0cae72bc157c63d18786abdf577c98055ed9c061432af5c5f1117957a60c090f29d5f21b475755e78f261422af0cf072bc157962368e98abc7560c73555e19fd24c6c74f55df9bda37c4aea5301a6024c0aaeecded26054eb662a8c5725864eb480455db9bd637bcaea517f892a45faac6c1152b1957664638deb1bde153c99d51578d821b748ab53fd8bb64ff2812c41108124092721ce432b85575e2ed85df1cd9575690f87f71fb21b5c2ad8e6caba72d2c5aa55d1a04e1432ae7cdfd1c121712ae6c55b1fb1572e73c8e6cab93219445e55bfab7e2302ae3c8c1040e086c87755c5900e202c46955c391863c644a59140ab831d6cac055bf840e087487755bd8bb6445aaddc6c127fd56e64068e6cab6f1c5473655b5843a3da2ad9c7210f3a1e1a958c8c1040e4ac2ad8c8bd1822304c9a2925d0c7e21ac8b155af9f9630caa15cfeb22a146fe320863f252a1c4c736549388da524a7f7c67d24d6165c87c54e5997232f4a7251a1a3423ee2aaac3eb07de2342a33c7210f3e519a76ccff91db155feabf9554a97352e47f791beaa173fbca854e9faafe3a7ca1553239fde4c8a941cfef2505420e7f79082a0b352e47f79058a66355fc74f9330a34b3fbc8d251eda97247b2992ce9f2afe4c928e0d4b923813f1ea5c8fc6a0eb3a7c83a507b9d3e55fc83d51979d3e55fc8cb4f079d3e3c1a8cdce9f2afe466a9b1ce9f2afe4d8a779ce9f2afe3bca77dce9f1df53be674f8ef89fd355fc7f45193aafe3a7c8c951abaafe46aa8d4d57f23522c745994f8d9fde3e327dccfef1f7156b6a5c8c2aab5755fc58d55a9aafe2c62ad3d4b918594526235914ea9c33a9ca704e45a5f63cb47368e4522913cbe7158f2eab4b3c5c7ba55a38ab22004a9855a188ce52ba93fc63f24fd567e26f87809c5b040c89b54e1a2ca45bc81594e09c5f38bc81e8e2d1c4a54c2aced19121f1566e08a9136a167156471787f31c5a40f2717ce291c5e1fca75fd57f29723a7c75f91ed2b1242ca990cfef23464c82accd09b2721565e14b94c2a08311bc80b90409d6f3adc8d35595917600ac86e545b90c6516aac9c92b0509437645d8103076e4372895cd7f0e5244aa6e4c855130e530a9b8c8b90f464dc26b9cd951ae63722ac8c4af2aed542680b9508ab1f045cac6c0ff226d562e1db8284a8bf1ca4a2f558997fa3ac45ff4fef9fde34544458d169fdf3fbc45f50b1968a42c2ac3c7e90fbe3ce2ac2d23d0d2a19aa90cc3f3205648644c48854a53338bc94c55838c8a074c45f4f75a1f23dd48b2520d82064832ac0c8c50e421e4c8a2557f961e4c9c5885355917e2cdc5a19354aafb3a8c27c8e98aaf733346248cbd2a43316ca905579a79e3302abbc6fb0dfa39a2aabcdf11bda487c40688c70752555aabac8c1044650cc8785573918e092c755523b829648eaab5d56b117955c683e9565a3d641faab5d56b29961b4cab294ad2036455aab4c8c7049655a2ab7c45d005e22ea8f4c071053247a296cc20d25b137ee3c38dfb0a1155b64608223286649caab5d55904d25572ab4c3f32249559e733901f1e3a4032ab2c73b2ab222f4a6582692ab9558e6fb93e0aac3137437e93eeaabf47bc8f9555d9186207436b86fd08da3c62aadc2d911ea0b6aaacce3f1c9a4edaaabc3f304960cbc89255559d3e434c45d937b266a50aaaa9cb4b039e2d32aa8c1d3163e2d345949404aa9f088c0a3820b011e10741024e4f9c82393c9db554d8446023c997554ba64e25cc460842329e15526460842129e1551e0849110aa8b39a49fc9156aa871024863554184d2230a74ece9f1172297c99f8efa9e073c0c74fca35146e3a7c74e88b8aa7f2cac59f94eaa95b38f472493b6a64f4c9ca5688c0a9a301cca68553da6c23022a9dc07105a13c0e7818ef9267e2982a9cc32f083a49baa9bc4b50ebd54d646190631f2154cea408653235954c63f9897b0fe9) (q (ReplayFast.packedGroup 6 0x1b843d39342ad073adcb419324addb11bc80b56eb8ce63a9ab74c31327695b3e04796ceaa13230c45c86950f465422b73d48718115b961a2901d27ab3c749ea56e383623caab70c36322e94a6e91e929aadbf2184b5f56d1ada239b29dac409276957c626b95f0a56b520ca1994030f0d58e645f8409035a58e2b60d19d2d1d37d691e8e6908da1a3c6fa4e418d824e7a701c86129995b5e3c996d709be406c137889d0f015b6e44e90daadaf406c45d90e12dae0e74b6e56d7adae22f480d90e1073a1e4c24f886d117623040a383af2152534c137827104da3bc4b6d8ed50f0e56cc4238849107e3ed43d188b9235a5204103820d0a1a1424a5a8ea52ade380c9c395a51eea37543629677246e1d5c1e084051c82392cb608f191ec64ad2b6ec8c10416051ca69826f04e209b44618ea91e8e520c047908911721e8c9b884ff0f0d5b6e24f88c1028e520c26b84dd09b63f7c45c948128c23a9490b8e68adb3153c7b856d784d2230ab6ac56325e95b4e7848ef6ad7b158cb5e55dfabbe59d2ab8d2ff26014aae4608f0328224aac5254fe99fd255c28c6c8c10bee19cc8c655d38ab21fbaab8d1952ae159a65f496432b5a3044609966920f9564645c959121d154ee204953aad1750ccb45565facbe574aae7d5cf1cd95b462eb85d911a537466e888d0ad9f082c09e968aad9b3be478656cb98125b2660e95aaad8f01b48935691ad2230e299bc8c1027a4cdab62c5eb29ed5b0eb2195ad29da41f49ed9564a5f322e4237869d25f158b645e8b1f217e58b2870c41d1182505c45e85f721c15b0614b8e8f05ad462e27793c7247a462ab5fc7af29995af644386e11fc9438646084df21c14a0694088c6a383313c62f54eb80e650c2aa8caf903362beab2fcb37117e597caa894eaa79337bc6f493c8ac8b591457c4efd9992200c66555d795f2575c57d5131918a0c1c89854359ab23554a1a54b39bce180ca5951b3a3663bf275dcebb1df946d68d991b49e033aec8da4f8d9f1a3c02784cf8d1e11569ead391c0ad77569c61f55abab4e30f2750cea12b55473e8e795aa9e232dc478855a9960a56a2b5cc88b082222fab42d685251535ce3d18d72a4ef3c5c93b4e459c8a2312ab3d2b32acd50fea1f88c2ac170f8cb0553dd9bc24f728a6d14d118151862fb9460a2af1ec48ab55f3a90657caaa1d543117d553e0d4954ea9d353a446154d989d25362999d33311815ade8c7842307454abe6b092aead6b520410a507fa31e0d22b4ad6951181583e19c960eaa674c9ca9950fba1f62302a3cd47911713f562ff87b30ac23f5276dd1911db55256a4a933cad3f5a7c83f504587260e547925123a246231aae2d5c519953abe75788bcabd322fc45c823100e657a4aa152dd80524b72a98d5310fee22248225363a6c641fab59c395072639aab08d61119915ac64038ccaad5f1a3cb56c5eb0cd5469e5aa8eb6ad1f5a3ca9f54a1a3a230748d295a729414c9699291a6ad5722fc2b085ed22cd5aa626d84dd1cd157ee7968e6d095a1d7a81bcb4b169a40dcafd56a79fd24672b52d1951cf23fa2b51c79d29d15a864608223035249cab4fcb1f26c55a76a659284ad3712c47d55699917e221c25a869d0ac64572772c1ef03e641ca967d2cf1dc95a5e88788e52221527ea4f95a8ab5b306cad6569589aa1a448a6568da4164442940d2812d195a4e45d820b02825652b48cbf12cb15a3eb418b549f034c9c2f892629dff3bfc781931d14954c568ba82db262a3ed47c0568daaaa447aaa8cfe91cfa55449bd562394ee039c53a511fa23e231a9d6cc45275a4d1462f8c19288a56b49e78c392c464a0a88fd125120e447a968d1bd1f8e2cd45a188bf217e2d6465488c719723114594940716e23c449b08c09183a569c61e8c4d239250bc82c8b6b1992332c8d3880f07362fc49d68c0718be3064a2292d0ad1708a4102520d82764832b44ca752c2b03a4b0a5687a44a49347364dfd92a63bba704ce091bfa170a767cecf11715a1646081a92ada0474b405683a17e2cdab33d66720fd41866648ccb1f920e6c1cc90609e8f23049f88f47012a3bc2b40c099013650cc08194349ffb23047fe91ad036250ca9e1d3c3117159fe2b287f4acfb2d2c8258b4cacf72d2c5a695e3839e578ab3cca4b15aa22ec45c8a5f267e3a7ab3bc7ff0dae1fdab07c13b2c1d52e665494b8a3d741fc7b591eaa28f38548a356759be637b46f8934aa5a3542cad692d12849597e59b8b5529d6597c9ed567387324492b38d07f23d658665a58b4d27b6074c0e790b4a107330484191d7195a32a48059618acdf4a44660566d840e0812b35cc110e32304ab34c715051241fc73c9667ac6647aaabfd1ad2902502a891d1211276448ab25ca4b15aa592c7f48e7d2afd59966648ccb101e0e6c9a25663a5524d12adbcc11182653b4adb56618dba4d0ab2fd2bb1fd159762329372acb722f42f784db293a57b6af68508a7073af4a8f53a1901e4e82758d5ad1d624e0ab2ccc072c85595e62a8c572cab0ba417788d09c87393472156539cf639aab28c21f1ead593e5b78f10a29b17ac339914cac9b2c0cad4564b94962b5445d8fe91d3e4aa4833564982823c3ab23c2231ead58ee152963aac8b42dc57d553b854a54eab21cc192b59590643285fd10a158fe01593d89d9f08c47674ec39d86) (ReplayFast.packedGroup 6 0x57aea3487931182051c443926d117a57ac942526da31e3cdc93684dd2b66230aa26d5eb28993c4e44e86011106572442a537589ba4802b78c8bf2de24dd4789889f1ba93c4e9ba96f1117e230444095c928ca17c445e5375ade222fc9ba889d1ba94dd61378ad51e0a2b9c577937514963c0c78695a91e265bc46229329117e57ac9a35329918e32a4a03c8bf166a2b5478291cf165e2d0c95c8b632c9e2fa49b088bb075e1e4c63391a9236246cc460814719b2220465c8d03117a2c7c43290bf0be22ca44299407231e587c800901b17e2230c5fe93291816301caf891b72cd22984ad396bb2c963134b1691c723f641f4a179445279e542c660942523ae52548d291ed2cca33429bad6f1117e4dd444e8dd58c022204ae48854a6eb3c4c66c88bf2de222042b18d0315aa3c145738aef166a473c8d488bb11822d8c0a3820b17d209bc1d7802b18ce445c9ba8dd52dc222fcb7895eb268d5b864639693117a2c7c43290bf0be22cb442991af231e3c048008f2b2036230c5fe80932dc24bcc9c78f0d1bb218fcad4934521c230cc9684f1391763c4c5b183c317fa230c1e083bd127a5bc46818c4515aa3c145738aef166a22fc8e791a919b22fa41d7826f18ce406cb708f0d2b522cbc5a191b125723c04b279361181246dca9f8be916c622fc59a8ad51e0a473c5978b432572593c9b091a923623c045fe8c09236e09b463388bb075e23040a388c31a063114105802b26ea22f458f90bf0be22ca459f940720ca587cad38bf1180e59a4b5d90e1189a30cc8e391fb288a3a549d688bf0be24d1a9d6c8c719525a4c9d6901f0aae18fc440938eaa7f1e4caf88a612c9622f458f8b2b2a7e465443290bf0be2127c59f961f2aca41945f8907d2b4e301cb3496bb189a471c8fd94451d2a4a0c45f88bd0be24d1a941cca920064f3c9418367110232b4890959d10aa50948c886790cfe225cad8562d966a58b445f55b1a92a56c48f650e1917623040a383af04da00ac105937527b20c1c1428d751e8a4384463969325a63cac80f829900be4bcc16280bb1b6e0fdc6e850e1917e22f42f89346a5474a8c8744f138786230c137889d21b53f062548fc09f1b3e3478956d7adae231c87088bb25f20f2409f88c3203609bc13696810f2657c4af988b91daa2274b424f1d88123c741f4568191764be4b6b88c704de43841d5901b0792230c1368271027e22f4b4090e111765b5c46392f904e204fc1e4826f203622f445f826d1d5217acb0688c3113a3a5ab06c8b92c1a47e2b40c49f0f2657c445c9681113a436ab40c8c11ffa3bc4a40928f290a4ad4b408509020605dcab79110ac1b3bc4b67560b9e6e533297cc8bb25f2051c8c688bca5f322ec87096f12dae231c1d5832f203609bc80088c3200e4be445d96d7118e0cbc1d590e12036400446196f10f3a09c445f88c3118e0eac19790a92c163c740819137224215941b286e1110e453cb0695ff08ce57ea97cc8bb2dae231c19783ab21c209bc80d900111865bc497c90078f2657ccad952f991765b5c463832f07564384137901b2002230c45e88bf2de21e74136827121521e4c97c93f7280256cc803948309ba23049588ef1235a49cca40820d21123764b2a88c7065e22f424f8793117e230c3ce83bd080a219494092091d02220c2f88891112e5604ae08f2f22be1d6423394af252959562b18f66ade322ecb6b88c7065e0eacb7882a51e56040c1ed9138ade322ec45e96f1028e4632b78d6f12caa102445d90e12dae231c19783ab2152400480d826f04da230c93288c7065e22ec1d5826f2002230c44e90daa4cb23043c995f32be21e1c3c088b91f6a20fc42396a100e60b44b408ebd24c9483e0d781ad1e555bc645d88bd2de2051c8c656f18786230cb2a88bb21c25b5c46396f1203609bc1368f2b035e483c13783c32db6230a907d56d2b2a22e2b2ac8bb2dae231c19783ab2caa0a94795810307b644e2b2acbe915aa3c148e791a911765b5c463832f07562c7c59691b1117a22fc85f8b3516862d648da90e1188a33645738aef1952595465c920f2dae231c87096dd239222ecb6b88c7117a22fc85493c7028e42129e3c5f7117e47e4b498f2b1ce24f1a8e4c92f1185483e5258793093e3c0c78695a91652501c7889361241e23045b1814729a6587c4618bfd203609bc138826d17e2302463395f11de24ca460391b711722984ad39669235a5aeca408c4d239247eca179445279e33048eb95c90be2502c8628e2b232256dc8488c331e2e419c83d56e19df22984acac7932be1483e463832f075622f424f87930ac642a42fb868f0ce6137ca70959d125e143431f86411186382473686d7101a3e8ab6ec8bb065e406cb6e5085913a421427793c7ab9222749d787bb0f7a37d28fcc8bf0d1e22ecae4889d275e47e43dd87bd1e6e4f1c738920f2b2a3caab2ac8bf11764384b6b88c7065e0eac45e83c3077a0f044328405118659541e188c304de227486d56559182051c80d826f04e209b477883e9202617c41f78793093e57c48a288b9235a5204103959d2caa5b82754c8c111763aa4b49901ea0f732e46228ae72bae41ec8f6949523de509465692e1197a41dc7e98f091dee432c7718ccd29ca52dc96191f2ade7177c2e156f1835a3c3ab71c1b32dc55ba615096e8ad135a2453b56ef9186))))) (q (q (q (ReplayFast.packedGroup 6 0x22f40d4918cabc33c0caf05331a6623a7c45d56a3ad46230a93ecff908de49f4879559fa25e47f4180959ea02741ec8095749a90219cc7ef4ea19d422be48e78f0515aa2b4c48b8afaae8f23141728770ae8b22ec2ea81a0ae8722e429680eea32723143ca830cad075a0c45e53259de64c92b95d72b11813bce7799192a98f377ca6354358ce622f29cfcde5273d380e3948e02ae3b5c744634ea990fe3aa2941c4d52505354e6a99434ad8b1a44b6253c99be24f22ba0c85713022142a09d413117d3ca62c18f28a63f1cf498f4e819d0222eab25d64b293d571e46081a92b8d357e6af8d5b26f535866b28d6126f55cfe844869120e55cf60e7958321695cee39e9274ae7319140e350d5a1aa22e2a75d4eb11714a3646092b325195cdeb5c840928bd5cd6205840129553dfe4408f7eac1b123cb0655a5abda5692889d11311755cce3d790f49b3f36846cf4d85917a1544a65867d296958f62c4858b0a115786af0963ca77322fc11093b89feb3fd4a164d8f9b1e36148834d8b9b2e362c88357318bee218c42b572fa0425672b96c8bd10c64bfa861c8bd0932430ab95c22325663d92b94c4e92e4f1e8c74d572580be4f82b1fc8bb075e58fab91c86310a55c864608ef128664a3ab8fc151068a4252970c89d25c15c762a8886322015c6e45088c0ae33406c13495f11185438687088bc9b8b3ed41898782add322e404e8313054222fc11194bf2dd201cc6b58dc52e2f369c7355715ac9a434ca4f5713828e161c460563d95ce22ec56990d32c794c7e302931eae233ecc734570fa64e06a479c570d9d7a1b8416a570b8be2220479c57099172037418890ccae0f20747f24f298c0e3ca2b82c8c71cd6091c7a857039f6a1e7416b5701918e090475556ff98ba5092b7ed5771d2d5bee45f807322154e762fb939cadf347f476a54d7918e092ca6b53a5a74a22f29e3d3c711795a1639488c504925a1283dd07b11795bdeaf68f70adeb048c11881c6a3e70c4446854e58aa2523277bcda51e893c2679b8e691eba461a970c72921b557066c795c0a26348448984e81827e3a02982c8c50e524c1283dc41d2319431646383ab2a37546c463508590c6480442d53c78bee19c483751c9a3221544887538d90c64e32957d2af03920744468538d8e664e32b6ec6931e81497e92f92991cd95b6ea40820b0a1136566ca8d8705ad4f2e46293cb226557064628d972796570295ccb2926aa2d1495c52658aca158c83954af9ac2356c0348f4505ad5af640e96bcabef22f433e95f69e5f127c3c9850cab83365c6c791329d030eac90a528191721a7426b846f21d15a3e20e9464a3273c0c7748aef2c9a2cac8c9968f117959566689321a0ee4c82b41d1972d054d8e59b9362ab8b571466455fb8f4e12ac3af5697ad2e22eaaffd18f065e214a8fcc327078a0e8a990d1a32642468445096d2ac1b129c87555f9917a125cafc537ba6f6434c45d4da9836e06d48794db39b6636a488350c7917e046486353818c024e02754c8812d7222fc0399030a10f4c9c2fb9086ad0b524416f93baa3ff4c9c96691ff117d5a0616b8fb5229d551e45d8f452422551a6e8c881095218ea8b1c8bd10c6458a6dbc8c104464acc9394e85a1323a12969c83110723f62ad8c8652c155ab627496aca11722fc091908aa5071a5493453ad871a0e4c9b74daf9b5e44e2a63cf37298d5ab634896aca497492c8c056df8e525b7a832cfc7238554fe24a9422a5a304fc9058188a1c3125c8364e418f6239026ecc49f20d95b862fb889d1e9159962fb91ed90ca53b28d2d577282950d60808113286952563d195771d353a1674288d2a8a717d4a2952db82aa4b6a88dc38f223558b645f82312c59475e66c9076a65b4cb4734550b88062342761c7fb0ffa3b0ab16c8bf080e048c8395405a80a587ab25cf0b21a659329cfcf37273d5ac6b588cc8a5b7054473356c1963e2ca4b6088bca9db21544c48850a8c722e406b9462a3732ff446191bd2372304460994ed18121c549b092db2cd32d5478856b394ee29d407393352d665a22876c7f712ce1fcab65d3612d95457e25a915ea15f15848575307a60e43b2b78d6f10e525b5ab78c8bf117a5bc4300888125df2274a2f56f1ade20f149775407a3224d22936cd5d1ab6357c96052efa5de1ca4b6b52ab983a569a977d6f10e5222fc44088bb118204f445e85f110ca4bbc4299465118e406c955879328d209bc93652ab91764b1456a88c1117e220445e85f10e522194a3292ab1e16593497788c7075632a41e48bfd118604f40bf849f280e53541408c10a0b3559485f88bca557230477c92ab0452297ab1fd63f1175501e62288bb117e22f4432826f18ce0eac460813d20362c7c59490bf166a2b5478291cf165e2d0c95c91a923622d8cb2791b31a0632e466c849f0f2657c445c8a61263a292ca6a802917d2501c82c8efb26534cd4b0854d5a48a4e1ca6a56f18e525bc2ae4c08f25e557ae46081b3013249caa26c6d72d0d3c4e8c281b103663caaa84c1b103663caa6ffc8bf0ac637fca4c55918e2246fa81cc8c30d1e22e4274846f20725644a8450099bd2402297cc6d70ff15bc613796f0acb3230c5ff90c12cb154561c19514ade35bc445f888725f23c4c460944d118e57acae494650be222f2af5c8bb203657aa6eac5f12509) (ReplayFast.packedGroup 6 0xc5446186d72972504446388c5113a524414b945b117952e68ba8f451cee53cc45e96eb10c619cc24c94b920a5417646387af117e2274a1488c51b92417444e9429118a22fc03988c71d6a0c5416388c31b4e442436b8f451cee53cc45e96eb10c619cc9164eb5913a50a446288c70f5e22fc0398ebd2a3e1024b9888bca0bb4efc2049731117952e62a7934aa45b12649169052a7274e4ca5c5435a8fe2274a2a9411118e180434787af110250d445e866b273a38ec91e901b1fed3726a4882971b91572ea7795caaa4b0c44bb0509b9176063c014902ea89f51c4b2155dd9bd25772a5cc8bb075e40bc6d280291e8951ee0498f2a9d47409c75156c189264c7ab3cd01b04d24d0ab75c8bd0bee5baaaeecdeb2bb936966d88da522095cfe062951ea8531ca4a145257917e1024a684ea39d464dcc92b4ea391723a8c8738e912e7d4a0e44094d0a8ab09a4461947f103a09bc136901b26863fdc44e94e911725154838537b900215647d1548fad72102442b57418ffe200498053ab918622e46f68465202e44f2853c89d28fe45eaab5d56b1cd9443e014818f222d36c66d68db1221d38067009140acef1ebcb3b534f8ce64d3aa33c89d22f5360645e85f720a55e7662a82f318ad5e5e58f9682a8235044bcb918f28fe5e746c080a11aee026445c889d0e661e7ca338785118a429c9d59740af3b5e5cbce80a321a15e76bcb979d28222274a3f901b291d5e7645c809b21a15046a0885f7117952c6b5c94b0a1af22f4462872910ca435a90ac8bb076e4852b8ad553216a4f6aa08d797231e07dc0fa947f03ce0cbc198832712720ccc65c943d203e50cc52588b914be504499f8ee920ea473cb8a91a9165e46c4bce8b1f25723cac45e96e1118a3f2c61a8673163e22e499f889d14be292c6338d0319b23114a3f8e711b0235dc85393cb24b60b8c16f94e326f64a0c56a96792d823c448d9921515ce5614b41873b28f6521c5f494b8a42b485445d5283913a4a0a74fc8c51e8a4f2abcec32f113a40aca7688bd0e7a1cec3399584af2f2274a3f901b2f2e22e404e93e92f3a231286ed5d30ab25c1c892579daf3a5e5c45c809d25c25e5c45c947f03e222f404c81f503ce4374bcb88b9013209a479588bd2f2e22e40f881ed28fe17dc74f944f213649a2a27d47f289e423274fc1f503ee5e5c45c809d125a5e5480d947f117a17dc739824b0ce607c40f6944f249215dc9f788bf0d2e1a14a4b8f5d1d3e1e6c3c095252432516ca768797250e546c89c885d1bee46446cc905d0ba6173c2fb8f992132224ca76505da2c2417475a8da30e2a1b5cbcc8feca1bb3cac45d83b70bee092c80d8e7321ba38b408180290506369484b8f452f3653b439e873b29263d72bcec2691185524e91e9492af370fcca0d912eaf3316e478c579784d2230c80d82ff113a1e8c9ae8e970e7651fc45e86730bee561290ad21524223d140149244af2b42a41d14f3187e63cc29b6c10126d95d0681583f32e81573e1f9829708120fa289ac8c507ee0bd489a53259e6e43d275bd331163e4654781964b2d8222f475b93252c064f6c73e937aa8a7514c45e559b8202566a9b7c3f32122092c4018360a19343241c3838b26dd389e71395ceaf273a44039979191721a5427492a29c5355dc3ce914e9c4b389471450b795f62be45a58b4d2c06193c85b508fa4a646443e2908f118d59ce46382492ce54f66735920b004e4f62714ce2920a5405e80b8ea31c1639b2898d131222d443693d910caf1f08a40a9808f2f1b083c1025751a0f65d42aa1c8bf023a550a9bbc8c52056218c9bb9286af17494c12588c7243e1ebc8a94f4d8aca04747338e71246a39a479b8f4caf135e04ab2513f84d244fc46157879af24342b61cc072c865b0c60950ad917a227489793cb23fa37dc3c186731d4a55dabc0d6032f0144fe80d826f1d2d595666091d32ca951de39494769ca3453c728913e9e6310147985169a2d2385c856578586f232e2bc1c0712115516e3d7945aaf0342fc9ed88bf1cee554c73555d3901e574abbfc4ad0eca1d7a6c3cd871b26441aae5d2c92b964deabbecef107d15dee39990f4a08b41149b74e87841e3a1abbcce690db65512bbbc8c702060cb48905775917a219424f9164aee70b7c16a5771a1121a3c7b4515d917e5ae42b1915caedf06c4716576d918e09241bf959caed752cc734576989e213bc900918b0e76516a988c405052e4c42bb3c29710a15d9602e8063224d5d8e0188e8ca19f0c6486751f9875647e2bb0c3bf078e23429a7c8bd09324d3abafd751074642a43f65717ad72220475494af2e2d5d7673390d11c595d6e0c5810902e955f6234957caeb3118474c53d386024f4a8f2cd6126893cee37e86e10f3a11b440e8269229d5c8e947932707ce5c8c45e54e5a9ca231a87ac87f21ea25bc42756c3ac865b0c38a8c10a47f4224114923e9b07017c6c183071e7551cea128fcb18b557ee45c95fb0956387c8734ee19dc251cc8f28874aeaf3cdc80d8ff6aeab520c32d8f56aea752f4ae24fe5ad7210147f25751878a0cec1d150d7918a137c3c98673093e569486b4fa790363e9a802c8c7075640127d3c7a91f4d5d3e2498e68ae9b3af4370955aae9755bc28852219eba4882a85c3ff2a155a5e45d810903165a5a875c491094643aa74fd07b27e6)) (q (ReplayFast.packedGroup 6 0x50347874d519aa25b1a886d605221952e66f394b8a75737ac9d55779aaee5de2b41cef32d0550f6a1e92b49bb3376445e5451913a51429bec5770d0a19bc33553a78f7a4e9aa4fc8bf00e63c6a86dc8a121b535fe3998d7e9c77108471d536d866605649b65389a31e4e228a6d14d118143ae27290eaa66f4cdc460537790ca4dda798c2971e61433e11690ceaedf0ce4bb75755a64e5d528aec40922b95c9614c9724ab93572446056fbad725bea8c1c13b23053de66f08f78a2ff1cbc8bf5507860a541a720c7231c81354e0a78d52af3737acbcd57cd97d25f327c1c7af2e155f2e57794ef2c995e968d897a4a91b4644a464fd184163f42b25c2711d7709b495957a5af4a3aeabe6d7cd2c9622ec56a8f05239e5f2c45e8f831e022d845b191b52c962b5478291cf2f9a2c7c59692b9298e527c77c8a6109aa297c34785eb11764df445084212d8a53dc2c293c2af972cdcbe58f01236a2d8c5b088bd2f522b5478291cf163e2cb2bd4d3551686527c5ac8ef9216e298452f964d0d2a5ea426a8aef15ce3b1c32e85850b0609bc3d1901b26ba41c2763c13d0416023c9958ec6a6fb051c047820b21c606940d38f2a9f07592c56a8f05239e46a48d88b1f16594f0e3d193c320e1592eb2591cf1dd23be45308f8326fa592cbe688bd1fee5ecc44f91cf1dd23be453088bd1dfe406c9ae4effa39e3ba477c8a6109ae1e8cab08fb320e14df6b2591cf1dd23be452f8ea115ce08a47828ad3117a4df477f8ef926d6298277fc425113a3bfa9e1cef92d8229827fbd1cf1dd23be4a6c8a60ac975f348d48b1f165a46c478091b5257209bc5b188bd0ce2531c5b0889d0bee592c5b188bd29b22982b25cef91dd2592cbd38ad329b20884015820b027a22e4047945109be55849708b37249223145a185bb060e2d641d795532c063fdc7da8073278653ac9f5817d015205d4a88937723225f4ca7d4ff7a036137c44e88bd0ce21e0c7fb877f0a0641c4a29883728d95f4e28190f8afa33be4774536b8bee137c9b554c7917e2cd485f9434ae2b035c03080baa9df580c6af94ef2e29378e2f58de30afa151ca6357cf8ce217ac26f9246af9b09a446157cba35246c458f8b2caf930edcbad53638f5e523a82cd4ab222d460e08f9182a74b22f424f93a4a32f465c82c53a3918a1d2439f874127453b1640e9436a74f157c7685609ac1246449d38d81117a18248b7552b9bee54aaa6dc81d29b63b147365059a0b24d8abe3d3871b015f162b28e2ca16b4cd4b1190b520cd4f169e288c4af8749fc8b057c1918e5e54be053c585be4f12973d2e707455f063fc87ed2ebf0e0c8925001a0025d7c36e88c2af7f3ca46fac81d1be95d7691d975c9d9f22e401a8eceab1b56347a2543b918e50ec2a587d922013d7e45f82231ebe4422b32d07b11425992bdec67b1cfd4e7e80d826f0f0d380e8c78e029ef3379c7bc939e9c0338048a757bba31e4252758c8bf0bd61a449125659acb23ac4b214d69a0f64fca6cac8b900d23654a184d6f9ade35a2bdcd48309be3d92886ce690a8e4432b83c5632e0d41f683d833b07d156b6b2195ad2b1241f2bdbc367214953de2c194f6af6b220484252a39172139425792a2a2ff18148bf5537910e54da752cdf71af23a94ba488bcaf67473c7508f051dd22b9c77f8ad2aeb31154bac55b18e5256c2977d6e113124bbabd8d02b07e63cdcb854f0fa5663c3c7335309a612143abd7d4db12c650dabd6d4810ce243c2bd5d6d308463e32aadca7714ea4cd429b9470a1ff0ec41d483af118e22ec33e90feaf3737cca79537589b64dd2828c8bd0cfa4142b63d2b32d8d59569e79654a04722fc2039022a02b231480a96d6af535ea456a867d11793e1e7ae8f86a2bf220c8af5015a4a64052bd4c26f2f5209a44614d7f9afe1ca4bcd955aaf53592c7818a4b0a0a406c7dd4fd1828e3f427ddcfbb2be15e9e57390d32ee55e9695c964eaf472c7c95c50db88421ca486d57a19e2e3884972566d843e59b2bcfc3bd07822342801c8c7064e400aa49d01b04de4fa2b8cc26f2e314d763d1935ca1d71cf487555e1abc24652bcdc2df1189362645f806b1b124422887d10f11754a0eb5c9282af331cf4ac255458dbe5512916c8c30dc22074a74539d8f5e4e72a83c20d082e0ee4a8351bb852e399c7789724a36f46dc8dd958918115476202951c9d6b230c237881d0b0648f4a5cc8c30f461b74abb914e9e1b3c0c78654bf854252fa8a6c4df2299417606b806901a9597eb2f961eaca74cd4b11965320cd5986b3088c2aee72bbcb264dc19b825dcaabec8c51d1e4eeaa9fc79309b654fab0dd61b117d491e3479246a62b218c3d7948ea66f06a499b4fab85b60b547d59175262a22e27d5cfb5247222fa70ece171c3a3eaa71dc147013a518445e50f7a1ee231a9c4c34306624e2479c55b38f2656caa1acb4316b1429e34686a511a553262ab94c89b2f22749f44d899b12365c16b545595f22bec2ee85e111a551fe137947f2822515485388c7286a406c45c8695113a3fdc3bf87831c7648f4abe8f5d0a9622f2a1ad47f28aa429c45c8695113a406c7fb877f0f0638ec91e957d1e523d72abed57d1171429e85385f71179429ea0888c70f5e429ca1a88bf00e651fc44e9429118a515475e81f103da4174b5c87e70fc21f946d391092a3e) (ReplayFast.packedGroup 6 0x520c45c90890f464eacb435033917a40ac46186fb2066497c31e8ffb1c0156c645f8de11bce3d74b8387bb20f60cec1e295b1205653344608153212956c645f88c32e0e56c4b8383c50676230c6f08de51bce3c249298f5d20f639d496d83c5067641ec0a99094a5b7230426f889d2c163b543a091fd080a0a5c943907d1af24b6c84a55b1918a485c46383a9117a37846f295b12ea2054c4605707ae0e463445e5707918620746f29707117211bca5c5707ae0e22fc11181a928ce101c9278e371c6a408c41f887f29a201cc9f18379297e50047da963b1e55408eb8388bf044606a4a338407249e38d419d88c3103a1eec36e907b1cea37846f3807324ca41cc88490230ff20de4a198e492fce453c700927d29e65454b839467117e101c11181a9249e230c03991091cea408ca198e350676499483983792fce598436e881d229e3fe47e78dbb24fa37347c88da7299e40ec3dd87f91c923804a79917d24a641ec6f08de70d82231cbaf90cf062655541f593971f2a075cb508d7123b60772a8ac8c52a2a231c3e287c306260a5c9cb95751ef652049ab903d1bee35428edd1db2e895f9e3dd907b1cea3ed43ce82d12a3e58ec1ed88c526ae5f9ab83d24f1c6e38d492994670676230c40e87bb0dba41ec73a88810ac61fe47249707117a17c4a2b907b0f76519c44088bd0be2158c461881d0dba1fe47248e371c6a39d46f08de522ae1ff43e287fb0f86421446296bf112e2244202829720fa459c7fd86890c7a4d0481994812ae9459e45e85f10ac62204461881d1f223804ac8921f24be458ca408e132aea459aa2bc8c72ebe0ea41c1951520560f6c1ea9123118a216c8c888bd0be2158c461881d11021fe4a2b88971122410c45e85f1118620747da879d0f36495c45e822300e655d49bc948106f25ce48b75257a4ae52048d68e9326ae37fc04c9408a4af22f4461916f24be4a542338e571e31410e7c88e012b22127c8215409a1123d5abafc8c707525d7ab83c1b303623caaa8ad25307521f1ca8a57e7a4a61b7436088c707525f02927c8c31bc237946f38f08a8cf519c92797e72e0e5022a33c8c31bc237946f38f08a81339d446186dd0f7620747c588bf035241eca0495752902519c1d494811c6e494c45f81a904461eec36e925700e61024adc8565221223143f68fa3242e1e4c4218831118a22f4bba9227093e560c9d0959ca8cf38dc71a88c30dba1eec40e8f8b117e06a44639157118a01cc92b82970aca22f43f68fa310c6210ca33540991861b743dd940909be230c40e8f8b117e56e444e949311895026a0486731179502671b8e3511861b743dd881d1f1622fc0d4907b118e455c462889d00e6502492b84090aca0fa445e87ed1f4640ac2fb94678f8a1f04a45933b1cee38047da9716a49f463445e4f8b91023e2abf3c8c3103a379445c846f29715c1e6f288c3103a5c1c45c846f29715c1e46186dd065e231cb8388bf068a0f7c1f387bb20f639d4bf38ed1249e137ca33524f918250cc111928b24ca01b49ab57e7865e231c461833b04e20e8436e83451cea0f84bf383e711860cec19788c7242e23141a28f2b00de09bc6f38de11eba493cbf28de507ca0f7c1eb84df113a4e5c89f8ed51f6a47f4b1a928704b235dc45e91df28ea4e748c697b51b4e4a0cb8b88bf1ebe3b740188da8afcf2304a19972b117e5c1e4409706afcb37946f39576afc70c1c9bb577d87e65df2a91c2992a455f868fe83010f0d4ade460808f256d43c68ca9633266a591288dc19522353d5e4608f57122a43c2b89c40b219d55d6460957502b246b2749ce932e2622eaadbd5b72182230abefcf032f4e2b52bd4cae72f515626ae59632ab575b24ad59589180d5f768ca9564afb722e40398d6aae0b399c86890c4aaa33dac46896692aa25a9a7adc1cd072a3d6a8a1ce6d25ca116c97d853d228552eea4086711fbd56a684486951ec956e60d48d68aae746442a888c707e655cabb1c8b901b25d8aae9c7ef2ba656e2781cf032c9a56a4a5d8f0c9fff3ffcb8257d9963e22f4a93961f217e2cdcb1954d591760edca6a5083a6a2192c328871111a55096a129082afaf22e452f933f1e0d4c8eb268eb91df1420e948908326455f5684c8faf10ad4e1645c8231270936aeb1f8dab2751514e86c88c2a9f7482c17382eb295558b645f92132c595f4ea418db6a6d706b481151499bba230cabb91489dff46749aa57b39e1a58ca7fbcfb50f3a5472766c0351d995646ac8927e9d8f1e7439a875ea953136ca544e65a9025dc272fc8bd093e21b4afb4e61a03609a4461879d1c014b461e292d0a80b2fa4b6495ab268a301c6b0955317e258dca024e639132398c7308e5f1cca3ebc9ce53979186227426f93969df33be4b2695a929765b32bd4d7d115de56a4bd38ad52d994f0e785963721a62b52bd2d1ab2f495c8e8c79722ae2f21fcb8b51b79aba3b6c888559fab3e231283ad7d120e956ae60f95aaad77307cb5d55a7983e569aa43d487236d4ad6a438c0aa6c34d848db56c7a6c2302a788cb571e21587e5ab961e9d433a845964f0f9d422cba8e7d1cf165946768e78b2ea353473c8d45331a66246728cad33123293c2e9988b2a9e073c0c7854ee99e063ba277ccef91e153a966bb8ea4af2f355c79553d9827a4f62779cef32f2d53de2fa94f6a81b))) (q (q (ReplayFast.packedGroup 6 0x37acadb53a39be237ccadb4d5d9ab63574a944ee197d24ad29d0c05f225543b64409730a7374e6c7954eab9faa41e2aafc8c5186a3f2caaf4fc18c823f02730c6e11cc151bea3f9206a7f34fe4a374e7f8cda1a0c31e8e7e9cbb19342a6903cab6322747ae8780a50b21fc9424e8d917208a4a088e8c9b2314ac29497d4a8df51bc73456a7ad4e5f62a50ccb92b6e538ca50560bab5a30e2991caef264542ae85483c922814fce45c82312579400659b9000aa63487ca984dbb8b7e19cc26f85f7113a16dc3354e239c4623129c2cfb50f464af2711cf9b1c4644ba83ccf5d10c65afa863c343068a39c41388e669dbf17dc44e938ca42743fc85f9668a1ff58dc87f562dac865aea87fcb37167e43fc78854afa62a0fa29cdc8c5060e017c8ac52c998aa0bdc62b55abaa4e53bcbec52b597e24ad2a02cb37117e2fa4a9e94052b564b24bec8bf0a00358dc80055a5ac6e5a9aba5c02b2e953fc687f91a6a56b4ad4ad550ff963e58ca72dcdf722b15ed67da83132801427e19d909ea1e70b1c16490f2ae0b231c12582712e094f468e896c927a13b8ea9396909b0f55bc8995425a88a5092b98c7af2e61560e45f806b2b06361c8b55387a70e4582865d0cb19b23b8aaa0cfd92a8135de462824b07e644baa01cf5d2435388e6fb902b2432388c87c4ef7a21e3bda711ce231eb94566462824b07e64562933ca611df22c7c5948b3f117a22e475b91a724bf588cb0c51e5a32a55945f4960723ca3afa990c72910b55716b0395532c0654a2a5ed4bd1f9214ecae253d1989a4f449905001967e5f62b2acc4d238a317ca1794452ca94e5646186dd1c0144ce89793bb226637dc97e86730a114146844868f22115a5e45d83ab2d2d4ece7da87a30f3a4ecc818530ba0363ed417e877eaea3406c8fe82f90f014966a638b2125715b1e5f896c6a69f4d3c45e54f5917208a4a7a5013852e404abc6c4172f19550e29b84990a0d5bf6a798eac9b133c34b19956517fa230cb03955b1d7d5ba645f81a911725ba411183131b115c1e1379706a41f430caea516384de5c1eb83907b118639d46f08de51bce3d7437d9163241e23040a981a91f9a520cb7e88c72a8620fc424883511865bf44639217118a379c6f0907b22c65c1c90788c103524ce4a4081531f9a379478487bb0dba102414b92592ea24c2c46197071bce378437d8de51e12458c90796fd118e485c92c88bd1182054cba888c5052e102441f8849106a1afc83d81a9267252047e687bb0dba41bc82885511bee4e54bca90010fee187c92f926728063802985c8bb2a0e081c9858345272a35dc795530b917a0a5c929909507d25e541df83c707da1fdc74797610f8a0c0c98555438efe1e8c45c9433117a550c2f897b4a6174c2c87c53958df6379c6f08f5d1cea0f5c1a2939523fa50f292cc8c32dfa231c44b8891109220d46f38de11bca3c2435f907b22c65c1c90788c103524ce4a40822102a64fc47e694830f760ebc45d83b1118e22f4837905124b2576424c8e5b201e39b422d930921fe1e3c7f856fdae0e458c90788c120f6054c7e6948311865bf483d9707241e23040a98de71bc23d748b18fcd044206a49f888bd26725204a418835109256e44628793093e5692b7ec6fb1bc2379c9f395b911895696ad28f2ea41f458c461920f1bce37847ae84df11861bec44e877f1f6a458cb838de52dfa22e49cd840900e63c2473a92170d7e231414b94af276a0b8445e939d110209c4b1692131dbe5bec86382571e8a41e473b803126a24e146dd81d6a41f231c90784df0df641ec9f98d971189458e6f08de71eba5c1c45f888122c6137c44e86012156582c9ce88bcac17230c6f08de51bce3c2492988bf1eba458cb0584df113a3b543a0902b23fa231414b8d91250e1804ad888810f761b7483d88c7065e37dc3a08e5d2056494c1d48eab2f2a44948c890ed209e202c9d08ee10c8219cc8b050aba15622f28b1d5b1117e22044618de11bca379c7848f5d2e0e1eec36e907b1cea23040a99163242e231c1d4832f2f2a1fb42b293a311861b743dd88bf2b6241ec8b19217118e0cbcb8388c102a6379c6f08f5d1bca0ea4bca8fa921da3c2435e888124a61bec73a87450e961d34847957f11721e8ca5c91731c021e1c84a88491cda145c98c96d6a7474e8c46191631bce37847ae86fb2b294e8e45c82712e423bc49d19137117a464424f957f9182054c1388ef12afd458e8b188c7065e41ecb8395b11182054c4629033117e22044618de11bca379c78492530f761b741d485632f81458ead88de71bc23d744618de51e121afc83d97071182054c4629033117e220492986fb1cea22f42f890851122225c8b190a9102e4254b8f83e707ca45c4b9188b91ffa22e445e85f1118a2204a41943d2fc244bcb9693010f1e0b9434592951f6e3a127fecf6521125a1c97684651e7a135c80b51639bc2379c7ae8de5110222f42f89085112e224443188c30df63c243dd86dd1cea43b43fd87c50ffa458c70087a30f363fec45c929520a6520433b8ffd1175458e3e288bd0be2218c35f927f24be253c8b15723918250ccb91517191821e8c3bb88b9287a5c8a819c8bf1102230c6f08de51bce3c247ae87bb0dba0f741eb83f3117a231c2f886bf210a224484a90a921da1fec3e287fd206652048b891ad21de) (ReplayFast.packedGroup 6 0x561286dce35231a09a480d88c3113a17dc21086731d2e4d7439d95849c6b46344638e35203617dcbd8889d21b62314b9b88b92e26088403994111fb65c2413488c302a64bbc0d4954f21c65e3c45d820904de0ea41388e9b1f6a4e14a758f25077e0604af49555208a071c78e911d0c8a5822792d18d02a6425271ad0db118a41ec71a50dba31a231c7ed90db2f6209bc80d822128222274183824b1e4a518c03082e31f6a44ac3bf4f259e4a0f1c9534f259fb622e486d97b1231a231c74383a923d2088403994112e125d8c44e81531e4a438c10492a7077e5d8474784011eb60fdc735968527595c4e1e39712a54f0ea40a983a29e4b06947954e87874e0fe41858e86a75b4c2c45c88c721aa53ac9d68f251b5e566c95353ad918e09249d69124a55f018417192aea1b7463446397b104d2230c86d84212b723f6c11094112ec622742fb8dcb26b63ecc71b4dcba31a231cbd881f31fb647a445d920d1e554d6e46394ed1daa48641d4824b26b642946d78dca9fb717dc86b8fdb27e60f14acf4fdba7e63f6c8c688b92f620f14b898123081a231cadc85f725de19cc039889d04d2230ca08842103e6106477283a9267a378c71b4fdb918e46340a988bb23f24634bd8822103d207cc7ed52d180624b429f9c26911864fcc6c68fb31c6d36369f9918d1b1a36ecbd885f70ce622ec8f988c711764b6412583c7077e054c13483ab2f2a524480d88b900e65044136827125664834b368f2b1d1e3544bb296811bee1004ace97611b8e0c0c188920b29d65354b0a974aae6b092c45d83ab231a09a42fb81532e6947ce46383ab1b1a46340a983a29b8f0e4c6e3838d23e635fa9f9d18d118e363480d97b111722274a0897b527e6061cacfc8c7231a054c1d483a29b1b463421081f3083610646c68a612fa246a456a8ef9233a46c48c681f3118e5ec445d920d03d23a0421083a918ce106420d8cb92b7217dc9778c351a063f2c3398a4b117201cc1348bfd11860884a088ca902a6311466c901b2b3e52445f4824b213609b47958d512eca2c7c6fb8d6f2a522ca495c959d072646d46e3838d237a35fcb448fc706223bec8e1955128a538de39e889d2aee590a6c6d18d118e0ea4bd895b90bee4bbc339889d04d2230ca08933d113a406c7d99642a67b231cadc8221243253b476a91fd04964d6c84b90a51b5e37dc8c89161267a0a646fb88b926163cacbed94eb023a36347358e7d07260e346d1961508b6144299ec8c7049636bc8978f4526165f6aa29d42f2a7a4f42acfc89d118e48643bf93eb1ffa3d14125959eae6b4854b4094b1225e44cc181956f2e6a445abd8c4df2f6148ae45c88c32456514abd8c89d2f6219c445f85f7248d372e03080b31cd6372c9f2564389be17dc39e873b1eba49542df93ed8afe4fb2b2acbfd195223147e58c45186a4d847e391c3285e231c770965517e231348308c0718be37acb21933ca7a332a446395292c224f42bd8d18d02a6231cbd896971c6e231445d820b24da3d1444e88bf11024a1cb49830704964e8479556c59e56548c02f8f9aa9af22e4766806f1ea55ec6137889d231a22ec46388bf2f62406c93788c329ae5b149ae8eb4a9af5ec446388bb075646340a983a3077e47e49378bfd19b209bc80d88bf11022b547828a4b1e064674a63889d18ce2cd485f91a9235e137c71b88c51f9630d42fb9411195231145f48ffd04da09c48da8b1f16522cfcb3491b92a7a3f1c8e1942f29ae340c71182e30d1e158c93891692941535e45c8229118a231c0a983f32a0e535cbbe901121e65db61818d76a45701bc76657b18ce609bc44e918d1176231c1d58e37118a17dc0a981e903de07cc74097b12306406c7ed8269227e485484d8f2b118652447bb91fd1f3648ac02e976caf63463420c841b03d209bc44e88bb09be231c1d58e37118a22fc2fb815304d2092c90a88c31ffa388c4be86fd2f6248649e9912eaedb5db47354fdb9176231c8c18e810ce622748c683ab0bee50440a988b91e563ff4bb293e11ade37dcbb657b1918a231c12588bb0e7a3d74bd88fdb226644bc88f83972ade0c0c82c4e23918a092c339889d0bee5abc2c185852b6247f471150239de23cc2808cef120225df271ac5f725dd38de80d84df04de365a6b7c8bb1cd6482c6b74dd1a4fe3742a12c8a120f643b2943c8c5060e17dc9ce88c70496488c943826d00be5c1299ed33d2849493e5f492caa8cf3cf440b8ffaab135624ab257299186406cb9451eba83a507c8f552db8c561fc2b7cd67d2ac94d6e815935b2df24dda9d5d55b2d3d3ff6a488299052a4864b825723875e45c69c1968105560ab4be0d2dd1e8940ceb119319a11e5862abfd6072f36554c9a252459d9a22e26b7cd6f2489423e53b853d14e947ee36b8f74a42322ec908910f1dee44647a28dad038d5956a438ee11f8e5952b61cb3717fa230c62290012c662fc4b618c072d7631348fd4fa98682563abeed7812fb94046b36950a9d1b22e401880e71d194b8e53b8a752c4614f497150f391723d1401890f2a3cb2ff48f288c2aa774c2ca9d568191865c34b4053839e7a3c647da9382a9ab4444a6a9011205644ba6b1d2b324c55d9ea489766a39352ac8e4565997e6301cb2c5131918a22ec01591309fd32c7c7f4579b969a5e6c5a54d659aca358ca944deb9bd2)) (q (ReplayFast.packedGroup 6 0x565cb85902b0ce64bbc26f815303d23a0490a824b04e24f2c89791331cce37dc02e92fd2ade57b46b791131cfa4644be156bf9c6a0cbc46383e706860d141f283d720f622ec8c681532d7e407c903820b117e380c1d79130ad7f4634b5f96e9261e38d483d832f231a054c46388bb09be5afcb7488bf075e0884339889d07ce0f941ef83d70bee09a446187a31d9e39c47918071201a04646fb8ea500ba52d4abb9191282a48147358f451b8242748564ecf9c6a0d1479556e9a31a22fc3398e35065e231c1f38343068a0f941ef83d71176137c2fb815311725ba4a1980732c363b3c88588c325c20ebc1388e672dca39c46fb96eb296a464490295e31e8a4ecc6e090acad7f38d419788c710c636ec26f85f7231e2204b5f86911d6209a446193d5269e4bfc3d190e926061b5cba092da9d6338d419788c710c65afc3488881231a36ec1f383e509be17dc8c78eb125da09a446193d50f4643a498186d728fe5d0474887f12eb2449c30e8df72dd55afe71a832f118e218cb5f873d0ce622748c6815320f636ec1f38343068a0f941ef88bb09be17dc8c788b9045250ccb4583af29ae09c44618e672dca5b740378df71d4a5baca5a9577232236543c787970eea4a54a33871b1e794e5671a83451e554c3e134930f28fd3d4e9f58f449d9b0d0c1a288b9286608a4766806f1ea55d661a28f2aa7ab463446187a328fe38d48c7832f118e36ec26f86730d2217ac1a1834504e23bc473393d51ce237dc80d97591d6a19aabacc5eb0ce643e42a58ea71186197444d889528ce57b4bac878f0eee39a494a88172729519e75386430c7a230ca4e959128ce577a6cac8b911765b6c6e2956f1b2a40c4b464f19918644f44be8f189c6b227471a85f709be5b3cbab918d02a636ec7ea88bf04424c549e38493212a0f2480d826d04e24fb4b2192b31bce39cc7a68f20ac8722742fb96cf1c6a39a4b21916322ed3f5671a87af113a218cb678fd5275e406cb2156ad913a19c4b56857f1d555b3e71a918d1176137cbab81532d9e17dc44e826911861e8ca3f96df044251bca2d873d0e7639fc8c681a7034a3caa73fc20529025612b6fd6cf11765d5c80d889d04d2230c3d1918d09be38d443185f70f5e22fcb6f88c502a643b46dd8f3d0d224bb41d79795229e1b5c80b826f0f062204b438e0b1c1a39fc138871b1d6241546e48fa70ce61e5c7db90bb213e415caa08df704da36042b28ef123224f848b8546faeae463413488c30f4651fc71a85f7113a4c541108fa702a60ebcbca87af10c6406c26f8dbb0352453ca3782051d7a1b5c86b9481040e0834a0d94af1d2e38d42fb889d262a1e8cbab918d02a61a44b9693011f564254b8997b09d2f3a5c039961b2e453a5ea3c909f04de3a5c3c188411f6e1fd42b28e251d4545c689b8f2aad9f5d5c45d918d11725b3c8b8808f240e069c0d28f2aa2e346340a9975711765b3c13488c3075e5e5445c971300e638d42fb889d262a1ebc431901b09be19cc8b8918d02a65d5c45d96cf04d20ebcbca88b900e638d42fb889d262a406c26f8dbb0352506cb4083e91bae438c0398229013a079c6cb92111189438e871966d21ae083416e9761212945c6876973128b64bbc43d9491118a49847da8dc528fe1e5c1389171231a0694bcb92b2a2e3498ca68961b2216438c6dd856522e257041069681270659d4a7d8f45209600a4be3526191760ebc45c80730452054c16b92612136079cbed526180e608a47a29717023207946d8cdb1220d5b3e44e85f7117222ecbab8e35231a054c45f90ed2dbe22044628dc9075e5b3c45f9757117609a446196dd231a054c1d79795113a38d42fb96df118a22046e490ed1b76218cb5f88b92036137c33992610f1e1e5c3ba8f3d229e4d3cb968ebd0dae39b47068e0b1c0e1c6c73f8511252a3edc6fb8e8505ca5092930c8bf1c6a22744409757117246340a988bb04d2230c1d7979510c65afc39d873d21da1ebc80d84df24c2026484f8f2b1ce641e49a795d5247a5d62b67c20b2d9e0f748985261aeae406c8c684df113a19cc0a9826911860ebcbca8e352dbe231487695070bee22046e48dbb0f5e09c49a7909f212a57541df83c704da57b49308ef11bee3c64b368ebd1d1e50968ba83d527955d5e8c6841d0bee38d4211945b0e761cf4bab84e90ce65612babce35231a107443185f708465d5c9b181f703e622e476788c3284a3f5ca128e35231a107421197689faf53442b2945b1fae38daa12c8b92eae01cc71a918d083a218c2fb842326c607cc0f488bb075e07bc0a9942525de2314908945b29220b5c18894d1023a442c0fb841908363cac33988630bee46340a9900d1bee5bac30681d523915096a128e34aeaf38d4a1288beae6f5d9473357698ce217dcbb49246a49739bc235924b1ccd436e1d283bf07453c867908f2aaf630efc74753d1834a483271ac4df1c6957d665491b526c254f47e395f527a138d613488c31c6a227480d9415118a5ec4463918d04d2230c71a846f21b6406cb9b93ed0f463cf47d38673113a17dc0a995b90752092cbca914f0dba09bc7bb8e9726ba5d5c3c787971c6e495491a8f3f0a8e1a1c469925d1cb2394c9f2956f0b5550563949414ae6f463446390db203609a44618e350f4611bc339889d0bee054c45d83ab2f2a453c13786dd26ba) (q (ReplayFast.packedGroup 6 0x46be6268c60a35346a48d751aba35646ba8d8d1a92361476668191d8a347340c8d151a19a064682956d2ad27054ef69de9680aa8b551473453d9a7b222ea8fcc13f23f1397672e88bc9f833f0445f573b89b65cea6efcddf2291354604c8d50a9733794a5c4e8788323a1aa54c72b29514dae9b588bea6633c2c99857bb9d265eea875c5fd21d55dbe0a0976e9e173c0c7854ec19f6a3b0283ad0752c995cc67e391c4a89f513c61c4e299c52230a71ac061226955fe5fe88c314c255fc6c454bdaab63beaba9d7530a6a52f27a4cf490ce6137c71a97310bee227490e873d0e7656127a4cf491c6a5cc419f918d067a22e4a198229245617dc8c7889d09be487439e873b1c6e49542dd946c9e9338d4b98833b0bee463c44e8f49118a487439d873d29220c9c463886329fe463426f88b90ce609c493196af1b79498e26f973124c65abe91e96aeae635cc446288650bee38d48c7918d02a61ca49779665299a0f941a2832f06860f9c45f88c70442406480f8205254237dc8069394a03338d42fb9731118a4bbc19788c710ca1ca426f8673260a127c3c98f2f0d8a57b480c8e1f1cda153c3065731ae6253649c088c70bee22746f188bf262a463411097311c6a218c2a888b900e6367cb72918d1bc622fc13488c3117201cc9c088c70bee227498a82212e6215446dd88630ce238d48c78f3928b621ec39e873b1c6e48d4a36943b0aca1f8c3f28813220e3c646c0904920955b9633885f706860f9ca19860d1bee09c4b724de3a702231cb988e35231e218c44e918d1bc65c2c9d796ad1d9a38dc4615381ae62536471a833327020a647955381ae6209a446193811f6638da9c0d18d1c6a4e0444e826f09be17dc197826911860cc4a08918f1daa406c45c807304425ed4a0090d52566535a9c0c8bf2e62378c71a832f231e22749c08e3704d2230ab98c8bb1c6a46340a9973104165afc8f493a91b3a3caab5fd18d11765cc410585f72d7e4bbc44e8e35231e054c45f970b21da220481588c72b2e4f1449c969724da4b047a2931700c24eec1a7934926ca02ac868806522d6191483557318bee5afc44e88bb2e625244a2d8ffd118d5cc6b5f97310ce617dc44e84df21fe231ca2d873d0e76561287fd6bf0bee38d4977918d21fe0d441a68d8703d2406c9c44d87849622ec1d7918d09be054c90a8d87222543fe87f901b2713463445d96bf27125cc426f85f71c6a463c6dd826911861e8c7d394110ce64bbc44e8f770f1e1e5c921827128f24344bea8e71102e52e4ac24f77918609bc7bb50ffa31a22ec26f85f71c6a463cb5f8dbb2e623f2c56a9389117e3c145258f031dfe09a45f488c3075e08848d4919d23624bbc44e8d03258a054c21081e903e610646338da52136336487f8e9d00e609c4868869529ee207473895772e6943fe8da8bfd166e30d465c8c4521fe58dcafa9655167e580c7f85731a31a4e2445f82211b7617dcb5f889d09be38d48c788b900e609a4461973111760ebc8c69389117e09a446188b900e608846dd86730bee5afc977889d09be38d40a9941106620ccc13890d12a464acc738900d1bee3a0410292432cda4c541a88ea52aee3652b36c8b91c6a0ccc45d918d282209c4a918e8104de319c0a98331271222fc959966d25b22cdc56a8a4b1e06434458f8b29167e40346fb97651ce23c148d4919d23623bfc5f483af04d22ff44619713044236ec33985f72d7e4bbc61a918f1e7e227468184df1f9632e462285090a1a57b476a956f1d1a586439d95472cd248f433586970b764a6c46188b900e65c0c7f9885f291d4a6e3c18cd90dfa55dcafa929b031653f2b98c8c710c65cc4a2d93152ece21ec39e8d9f24c23ed4a3f82711b8a1e5c3bc8f3d1b7a5becb0d8dbf118e22ec1d78e35231a054c83f8e67069640347758df71db65bac902973d2095371645c88c31b8a3e74abb4dbd91760ebc45f80730442054c0f292b3213636f48ba8f451dee36c2933d08f24cd490e0a98331117e09c4959966d0666548c13792d921a25d9480688c300e65c4c110918f0f1e1e5ca6b901b1bee092c1d788c3117e01cc921902b298252c4158916510f65becb86864b1ca25f52a6bcfb50eea4facb8b884e9d030e7c71a53898ce617dcb5f8e35231e227426f93810e7a1cecac28e352d7e227487688c7066624e48c694110bee22049c4918f2b2e5c2c42f902b270236ec3398f3f25de22ec26f8153117208a474094d704de092c13892d91186399cb6e806f1af259b49f097651bee5d2cb898ff32036490aba5ce35113a22e48c696bf21da231c1999411045209bca6b974b0bee38d48c7889d1102565c45c918d2d7e43b44638333271250441388e6702a64bbcb85902b1af24f846fb822900de535c461826f12724e0433984df12fa1dd49f585092ade551c711574ba036230c2fb8e35231e22744409597231a5afc87688c706664e2445d82711cce054c977970b205635e49f08df72dba092c49c885f1b7619cc26f87831e7a47f43c7912f25ba551cba58e0b237e1a3c9a052438f063cf48fe9243225e4b7473582e105ba3a3cbb0828f22353fce46188b91f6a25f43ba93eb286214242868ff32ade03ac74188172a8e234420096809af307946bc921527953a068c688b9045238d4b5f889d21da231c1998939282217dc4409389231e) (ReplayFast.packedGroup 6 0x593c5f4953d11765b24a5e9404ad3f2ff4b4f95c51d7d479658f8a4b117e2cd42f890bf2e5a47926dec8650be236f298cc8bf14963ba477f93192c465a02823cf9f208d4c6659b8a4b1dd23bfca1a931920e95326bd794c91cd9374698c9564a20f11649354dad8e5e5902b12ccc91006332ab40d6812fbd3f067e096251cd94e2e98295610d82532a6b3c271028e088c6b392b321de0264a19948128ba04849c591369acf09c46db54b388de52caa8bd517257a359ca914db3917e046c6d98dad220d598e43185f10cfa598c2a884932e761cf430b86211ba152ce3d184d70d3a52ccab08f5d20e24c7c76a56638be23c54bb54d619ac2598a6bdc2711e5635ec946578384e23cac9599782a6eb1e4c3949374a7770f140a9832721294c5e993906c9ac7358c45f52c1913a3c527b3cf3b1ecd4d3624c934ca78b5294b545235a46a3b526cecd9d07823a3aacbd5532a4d36761ba837322e94ea65258f031652297c74e92a0ad7f218c9008f38ace3298498d8ae715aa22ec5259671211e4eba8a5c4a92295535eab08e1b1cd13b36954970aace32b545308a4b15ce4c6c6af9670a8931ebca245033988a3f2c949525f9ff24af2779ca4b1172297c99f9194aabf3114aaf4dd19ba2213a75bceb725763bcab7ac073081a5bd26f6cb3714962b547818b29167e22fc45d95272cbe4e5477d8ded24bd3c465258f0316522cfcb348f1120664652933ca61166e292c7868b1f2c6622fc9339682a0ef336483b4dd1930e21528a8cf3722a1522624f95e69abf298445c8d5f291159165259644a81f22e4111940ead4f126429b850ca56b5b2495a8d65274639e48005645a5425914b534dbb966e292c7818a5f1d3a3c2c6dd54c59182521426b94c4a5e3135c97897b89f07218c7c1565dacba22e26f8cdf10be237428a5c4990a4a452ab56cfb50f0d4ebeab290b72d3d49ce93988c0a5435a9c86990b715aa4a82825d5611cd1483e3d788630be22204907543b917e12b43209412a08f411c734507d87da0ff483e4dfd917e17c44408dfd25d949cea19822924e54b3e6228fcb259d48d69549320ac8b29dc53a93350a6e59126e8c5630d3a37426ddcb3f2cbd5b9680588c69b3f5564a22514d91821a3c8a64f7d89263df2a39d1f128e555667e591c0ab9b2004ae652d1918250cc9454d5b9ab64b428afd15f117d5976293965cae37108cb8d52a39992332c8269611072e038c951576d9d1e5db4a8553959df22ca45258b3f2a4e587cbcd9394a95b419c99851b1a39e46c27f5ca7714ea419c29f8feaa2a345447344e4f9c9e52b4aac52a989ba136c79b51518dbe3e2ab12c5df2c49556636c955922a14a8e07288d0af672b9cbd9531594964c5298dcae7149622ec56a8f0d26355f5e52597d6ad4b3594b525039917240e49518eb4a63758cc98d92a8a62b22e452f933f2bc1378e26f95b2a7032ff4461964f2a7a3b84b6495272f364d12bd9c8bb15a6434cbd95659acb230e29f4c81d0ac63dca91fc46d247d45fe394917f2b294bde40e92f6a01f403c7ec52e394c222e45259293235e312461c965925c6465aa8cc5592a3150a6a428901285225f49f45489ac46465a9baced526ea52228bfd17f2aed43c61b4836b2a3d4aa652592a92c654c7e98f84af09ee148a954d2a9232a43c46f89066a2db21f48b65149995e452270fcc5518ae0bcc17b979ea0ef4a4483b4ebf97d23afa820c8c3208222e2bb5d5612ed54e568339194a0534bdc8144e1b8dba460679b9631903a3e2ab7fd4272dfe4b0cb1891eea1cb158c40e846f0d3a3dca925c883103a1b842b18f370ff1503e0398fdd0622503cbed80df2c213fae2a08feaade7119cb79552198925482857d5611eb95f7e77497dea21b55848864f158e7645da6dec8831b7959de3d79320aafb3c3c9aa539b8fce32e26dec72510a9489606e88b8a64321942f888812641541602f9376ab071d148c3508ba64e17c48454d8ba3425eaa6c7cd8f1b16560aac4d7812b1156d610495b4ad5f23040d292cc9b5b36b47b6577f8e425dfaab8c7a309ae55c2980c7a309ae4c02806c269201a1ca4b5788c3203609bcaca500dad5e53fc4608153083a40349f890892a0a22fc2f8922525da08741158229118a36f44628297083a4e6c1f9824b1d0e0efcabe4dbd918e5c1c44088c3083a36f4b3b892d04da09c420e815321525e54b8f901d203e39c478a90af249559de3d7901b1102230c3d196772baa119479e90e5202e3a44a41930d2302386a806d4ff118206c40d98f2aaeff221cbbf524b8f464c349258e68ab97572cbb952a1a662549a80cc84b108e1ee43db930d0efd3ae675c8f02a5df334484057cb966e3bfcbe59434aa0b23040d49504a5135644944532da61a4cb26dec153213d5abea7f88c1083a22e4a7f88c104525abc9f881b303623caab57d4ff02a62302bbfc6e10f3a5dfa7cdc0a7015a3e6a760c0af1d825002841d0830e264d42931c62322c93ffe46383b71ffd53fe7a4889d09be45eaa36c3a9214941de8ec9076a7375c7c9cd4eb99d725dcab40cef91d7241d2a90d5212d0149568d096d29c6f47549e7922b9f2e32e2b26ccad2d01474e5f49360a0ef3e34668907723413f1662d8fc4a3eb47d46675291a522474a8a4d29119854f3e9e791d2ad034f3c6615383989e31828e3cc4d238d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x520404c809b203a41b41d18d9d2c62483c9df8e772b1936761de8d9cab5f1e8c06295af2cf14be640e856311724a0434e87a30c5a18a4ab8974125f140e634788c3103a40e2b97d01b2b293fde134907b117a463445f88c31fee5e4c5fe972f118a3f2c14b8c3508122cdc56a8a4b1dd22c7c8e797df257246c445e8c45035256e44638ca7201609bc63390b7067632e475b94d10446586c2b291092b82230c40e9443218e3ad2ae0ca611e2246cc8e99065285e474498d8ee120665114abc83d72d7657045f4919f2a52469a75bc8bd1fee19cc26f88c3103a22e423794b9113a17dc80d96d6a16f09bc633972f118a22fcadc88c70f5e402c65381a91176051c4618ff72f2622f433984df103a2ff47e58c3508122cdc1d78ad514963ba458f91cf2fbe4ae457391b1188a17dc1d19707113a406cb6b88b914c25344b0d8f110aca0ddc8d991d32cea32e48328be9285e54f48e890b71002419c9a28eb72d924b2c81996272a3942de3f987f51d7a2104bda951ea34f4b2cb6996272af6432a98dcb37163e298498d8a4b2fbe49e456a88bb15ce22f48d390b724cd5b5e9ae9584ae7f5a7caad96069fef5cbc61a8c45118a3f2c5258ee9163e473cbef92b916c648c483288bf118256e46538ae715aa3c3445d88bd166e49e4b2f964f1dc240cc8e688c7201610741378c67288a4f3c7fb88c1117610741378c6720365cbc46288bf081256e4463900b194e292cbef8ae715aa3c3445e8b1f166e49e45b1965f11864cfc3d1934317d23af4b9f944e9fef22e4b3896a1280a596465c8ff6a89f30d462288c51f96292c7748b1f239e5f7c95c923120ca593c7709033239a51149e78ad511762b9c45e8a5f1de64ebcb2c969f2abe51cc8a491f7289d5cbe1348d692e5d48ee45d923b093e425443290149ad3230c13792e0ae5f22f424f8793117e22ec460841d028e06a4b978d69065e1ca4432901521295cbe45f88c1083a22ec0a395f3117a127c3c988c710da5cbc45c928b0132026c80e8729212a4e7c80a96d71f6a0a5c15793b4ae5f1e4c3949718a29b402c6545323a6463c3aa8ed4451fef3124abc94271fed381670285c29fef4afca27d6bb199a3f4c86596d2a5874a4c8d78c5518ae4b0c624876f289d470e2938510afb35694bec50c1988a3f2c85890c1238540266199008ab27092c1db95929c372c7c8d854efa9de5592b3fca4b2fbe2cdc45f92792a4e587caa990b52bc144f6703913c9c0b3814288536f918206cc04c8f64aedf0edc081976f26de59fa916c8c30f3a48b27d8c4dd220d5236320927f270f1b5cae9510f91760edca71961109321904014818f221e52049c356cb97fa230c5258ee91e06467495c93312c9e556cb654f0b97fa230c5258ee91e0646748e991bd2c9e556c78550b197fa42c45f492caa4b72ff4b1795aca2970a5c26b914b24b60b948fe8d769ba3465c6af8dd0adf3230cb13965918264e8cb7c4e3da83a507c7b59526a2a7059c0af91acae7f5a84039973eadff05740b291aca4d71e4ca62859d24d54eae4618a4b2cb24eacb13553f918a1e4c24f872b228a3c5c33e849f0bde5bdc2a6863f0c2d5bde3c984db2dee54fa804d0091bde5bfab2ccbfd2cb1402661988c5284e4024b7fcbfd2dfe230aae8cf172ba146962ac87f8ad3f2ff44618a4b2d3e3584b03560ba8e659bcb5d919f2f56432c66692bf2026329ab12cccd2195376645e867d1bb140065b19001188a23045fe96c3259651148588e952af24754b1294271892589cb0597899aca4e8cbc44dd99bb2212445e867d0e525294a6e91a49f531ca47d45625a57e475c8cf97ab2196589466655ad97d256b2950cbe9254147167e591c49c87390c82491531c7a570a8c1d183291a3ec2b48cbe92d2137c681994449bd337a46f84de59bc2379470d4eb99dd23ae4bef5323af525f4499151a399a6468a8ebccd323ad420666990809aa333448d14fd399a23f4ab5dccd123ad464e1879192a38f32bc65e51f7995a47da8ecccd923b1467e66c919ea5574aac8e355a7ab4e471a7e3cfc7238d470e95591c2a163569c8e151c5ab4e4712785cf0b216158deb1b90b0ab5b56b4b5d52a1ab5a30ea9e1d3c3254155c6ab888b89d8302947605301a60222e2b28d65111814d369a688bca98b137ca625429ae3650a2be5d7cb117d59260d29648ae7717f4b9d4d579aae35429e1d6812785356e8d991d2a463593cbd291d29f530ad4b6b5311828e46b49888229078a49cc7d49231023e05840c48d5b1ff23fdab28c2072ca13fde2028ff72a3a3d1418a93bf229d505ea0b841d229956ee462886d0e4e56eab22cb1f14962b547818b291176591445e56d98f2622f424f940b1e5e57b4b6c506d91821074af58f2aa71719f4462849f271641b2b11c8c714ee4cd4b1184f32e5d44e6a878e669bf7529446088c32e36231c19383a90e6654bc45f867d0f3a127c3c98dfb10ca225c44891390cfa1e7424f87931bf60adc154948509b64e7aa42c8c1044639a4abb8e752b663544a4293572b8944e689c919121be537481e9327299655dc36d8f9125f6420c0398f1aaef321142fe85fb29961b04bbc4dfb89ba37ea9f0c15b02b209b4a9192b327c24d5aa02c8bf04465012ae2c8c12c963d92a02c07304da543ca194ed38be218fc7694eff94962b4c7818ee91dfe) (ReplayFast.packedGroup 6 0x230c7e683af2f2a1ebc84f931107460efc1e38e8f277e3e2a84fc8c70f5e3fdc45e8f491182054c20e827104da3bc497888c311721e8cb2e909f2bb6577c907549d89ee5272aedc8b90d422214aed55df91721e8c46395df117a520433f90ef21125d0498095712bb6153c894862710f2440472a9306a9bf231c45e8ff71e923f344608153083a2314138826d1de24bc439488bd118a21b424f87931e2e4514b8c94df2db13f3645e8ff71e92230445f841d02a63f34ae388bb04d2583cadc88c3203623143c9872904da50f2ae3c8bb117a3fdc7a488c1083a054c45f95c7044206a41d791b3052e406c134827104da230c40e92ef117250642379645068a40747918071030605e408c93bd05ba0b8c7a2903b005246dc88a811123ba5d0ab22c8bd1fee3d245b18a4b1dd22c7c8e78ad51e064ae4b27826917fa230420e88bb04da4bbc74e8a5f2c8a5b9c46188b90f465e948e9826f18ce406c46388bf236606a44318fcb2016329c99b948102a63f3411095f3258a0ebc62295f1186a4194a178fbb1c3a2fa484f83a32d8632e40c2944523a241ccabc8e911f423a9a977c8c1117e06a4b1c9272abe31e4c39495f09c3b230c6b48849109a1bf4a004ea7918622e43d18c6717fa3a9c7158e1d2b6e2fa496596271892509c95f8ccd25de3f4c86596d2a36722f47fb8f491182107445f81531f9a23143c9901b04de09a413688c30e5257c6a1e95f12c7222e27fbc8bd1fee46cc87d8fe5036606c4795548d8ac65232b88c8c32ac25c427f2cfe5118e3fdc8d9955704d23a2aaabc2691fee3f944639013118a22f443291b32a7e230cab09710a7ff49fc736849922c138ce46287271c664ffa969c8bd118a127c2f8872924ed3a2e20283a9065e22f42b1867d11865584745883b10ca429484b971125a623148c88fe109265cecaab880f1cda4a948b04e8b9186558440e8563117a19f474595732816124cb8852a58c324a92745c8bd0cfa2314a9f849f2816151c7458e6927fe38e436e949a9fcb22f48d98ff70aa219f4431940b092609a446195612e2146ce45e91b3231941aebcd967eaa1355e4b5d523fad7655e4a2292932b2f3b84acb9380a36722fc2048ff7035246cc134923ea367231c8098269118a1e4c45e849f117e06a420488650e523c5c8a2867d118655848d988b900e6088c8848e5d2dee5c428d9c8c50f265c628e1c45b238548fe7fb88bd1186558491f84932e2148fe45e88630aa219f46b490f8ae235c1cb884d69ae0e532a87bd561117a127c90b8d84a4d721b424f87930aa219f4a62926b2bda43dc36294f29fef09a47fb88bd11760ebc4618d69247e46cc26f85eb2a125ae48358fe5118e0cbc1f9824b2122546c8c888c31e5639c4b8397beaa1322f491f95091fee46cc45e8f9d10c61ebca665509918e54248c64fe58d1e19cc40e85631f3a3f9436e86d71bea49fc24984671c1238128d9d23f052e292c7748b1f239e5f7c95c91b1117a3fdc85f8d69166a49e4b3491b323a62ff4a0b8ae715aa3c3445d83af11822d8c0a395072a4e5b9c86092f908064d4cb2d91ad2af6081c463832f04960e8cab496f11ba65db2b2dc1b303623caaabdc8c30ac620747f286d7118222ec5b19353080a5ae40a388bd282e46b4a4083df04de319c45d8fcb052e2cd4461881d0ac622f4a0b8c4510c655ec45d8147103a22f43c9849f2cb65ee4af6920eaaf730d477090332af6329c3d78fd92ede1f247959563281555eea22900b1972230c40e88bd217e2c7ca1791d12af2483cb5d92bb233e58ccb69956521965964abd5353ad72230c45e88b909ae1a743d193530be25134b3c52f991824be40d981b11e554be645e8ff7282e48fc46088bb028e54246538a4b1dd22c7c8e797df257246c485f8d69166a49e4b3491b323a62d8ca938bfd2dce43044618297118e4be41378c67285e402ca83881d15ce2b5478691ad10c652041038d9d231e0d0c1a2833b286632e4aef8f6523a24224b2d8c351dc240cca2285f12e5a58c49078f8520ce3af495d8e912c660b44ab280c72cb229848f2960a9b3b402c7e582971186207445e90bf282e22ec1d78b1f188a0e8c1f485f10f5e5cb46ce8fa9269a56dc65c95df186a5b248e895d7206658ccb12565b917a1e4c24f92172cb6502c2a596a91cd237e4af35625a88a5594abc96592d7631248cf94272da64afcb1252f99172135c34e87a326a6158c45e94990dae59e2a84d5092025435e460814704da3674a1992b0a47f22f47fb923f0bd6435a91fcff7118248fc45d88c1028e22f4462849f0f26230ca0b83af25f25cbc45d88c1028e22f4a0b91ad2902231424f8793103a0ebcadd886d2816152cb5496db2bda40548c78343068a0ceca1995df1eca52746fc9604ae5f231c197886520294be6462879311721ca4b8c503f880a5ae445e88c5093e1e4cadd886d1fca502c36b854b2d525b6481f87bf0f8a3f6291fc1b303623caa6fccdf9247d405646283a30e5240526b4c8c3117a3fdc45d8d6925f2463445e95b9118e3e7443187af299935a64628d69118a1e4c45e941711762304b9796a10132026c80e872904da48eab97c8c5118622e413787292e5d53364619707299a41b639e8df4a5f30a5c204881d117a505c1d788c1028e06a4adc95072b8e57cc46388630f5e4be48d696a10446)) (q (ReplayFast.packedGroup 6 0x4bec99388452996531436e94232bda42cc7b852fb917a19f440e8793093e49dc7f792fb08ce1df43bd913aab7f3fdc13792e116c6292c7748b1f239e2b5478192b92c9e48c459b927918664054b8d96c71c7632e4394879318ce22fc45e8c4515ce3c34b2f8ee11f8e5c64b388be9270549ae45e849f242e3612946c8c1028e0ebc1389415074609b40c2928d25660264bae541591820ccc1989433251948d64639217117a127c91a826f25c25b1c5b187290f2622f458f94151bda5c6453054159fee09bc9708b6314963ba458f91cf15aa3c0c95c964f246250547e588bf2d8e2304935971304e2231c8058ca7202a5c6c71d8cb9028e319c5fe8073188a5b9c860942f23a24764b6991a12d7655e4a22929304da4a34a1992b3277256fc99c8401041a50b4927962ca82b231c90b88bd093e48d47fb826f0e52231c45e8be90f2630cc8058ca7202a5c6cb6392e11c7632e45b18c6714963ba458f91cf188a2b5478192b92462593cad38ded2e322982935c26f118e485c8058ca71fee4054b8d96c725c238ec65c8b6318ce2ff459b88bd093e292c7748b1f239e311457397df257249e4918964f24d65b9ca0a8fcb218250bc8e891d92da64684b5d9579288a4a4c91a8bfd14963ba458f91cf2fbe4ae4b2796e715ce22f456a8f0d17d24b2cb618d612c5948d6ab08d84a82b231c8058ca71fee31146198be92b4d38ee45f88c1044601cca8782712c2f09b498bd2b32ad949ae46388bf093e292cb2f95271e1a2d2c5a68ad524d619f498b56c791721e4c39497189fdf22f424f8feea787292c7748b1f239e297c45c933f2d024ae4b2797a526c222f4beb93c32d8e43047e58bfd25963fdc62293af24b65a7c81992a1288a31248e5942723a259bc8405383986659646249383288a472c80492c3acde47548ec96d3229b4684b5d91d7229a4afaad3cbfd2a7a4b2c77095a7285e47448ec96d323425aecabc92c32889574645e8865093e17f439784d11c56574280ac8bd1fee219480a96171e92230471d87930e52505476a94ed246a136c26e9483264e17ec45f8f35250655dc03997b503064a5ab0bc8bd231a207480a88bd1fee219424f81471c761e4c39494151daa53b491a84db09ba520c95493270bf622fcb0b8f3528c24a0c784957700e6088c90b86dd25be5ae420c92532f6a35ac86692bd2eaa369c884927d1b2639ac7548ed929020ebc45e956f02c6141caa1853d1cda42cc1b890929db309a41388f191db240ec7c99199054e373c8c95509aa12468271dce3b0e5253b280ac8bd1fee505445c5009986659646249008a82b2194394941529da47d637e86fb299542068ec9255ad7649528d1d1c723465b4c8d09081199a45348fa4ff7917a3fdc7a488c1083a054c80a822926de38740d88f2a9c3b3fdc45e8f49118240541148153083a4dbc70e832f04d2230c1d497951f9a19f497895fd2c724f9cab982971e6248242f896b9274a3cac6a98e9f241e55a482788471072212c87c97511cb54f9e0a9841d25e2406c45e867d118a1e4c24f91072bda3cac73993e7106a4b4ab1cc8bd1fee3d2480a88c1083a054c114936f2c723caa827c8bd209e3ee49ff4e9f87e60a5c73b845b1d3e3d146fb93cd1aed405645e8ff71e92230480a81b303623caa80acff7117a3d244608e1d04d2230c45c87a309ae10740a9832f07525e547e6867d202a427cab982972b723cc49049569117e17c4b5c8dfd2d8259749d2914b1cda1b5c8278ddf1e6d427e13488c3203622e4462879304de3eea80ac8b90f46135c45e867d083a405445e88630aa2376280ac8c52b723cc445f965d241d387613488bd118e38744318fcd202a57dc24988c32e0e5daa80acff7117a3d24460822902a610749b790149c3b09a445e88c710c63f3445c85510cfa230c3d1826f1c3a43e42499710a02b3fdcb1c8f2a9f9b3fdc45e8f491182054c20e88bb075e3f34b5c8405202a0cbcbca909f07e6092ca8382292bd63cacbb787af2a35541e45d88c12a0e1074197901b04d2230c49a840302a622e4137827104da3bc4adf8fbb0f2647f46bb90db1d1d427e45e8ff71e92230420e815311760ebc80a88c50f26127c84f822904e257ac1368f2b1de25d7408192f1235a5b6cab7911102ee5c7a84fc269118a1e4c80d88c3117209bc7dd5015917a3fdc7a48b6314963ba458f91cf15aa3c0cbd292b92c9e3f3420488bf217e2cd493c9527290e24d420183ff11760ebc4608153083a231c80a9507213e09c4b90901b04d22ff4bca96e7218209b477883a3077e5d84b448a611df655eabb0c3bf1182054cadf928f2ec23a3c06180c5017e0c0c16c912d1d7a0a34ae1509f84d222f47fb8f491f9a102445f88c711760ebc4608153083a0f7c4319795213d40564638fcd081222fc45d83af1fee22f47a488c102a61074462849f10da405411482712e4257ac13488c32f2a09b47958ef1235a5204a05903f23221594917501584d222e446287931186406c1378fbaae430d141a188c1083a09c4b904fcd84d222f47fb88bb075e3d244608153083a3f34197827104da3bc480988c50f26127c43290149f9b22f47fb8f4911863f3445d88c1083a231c138826d1de2218ca6f834524e6207484f54df918e22f47fb8f4911821074a6f829704e209b477888631176054cadf901b2a0e) (ReplayFast.packedGroup 6 0x217471891e123c61aaca35974722f23c9ca6d87030e0250aa70bd2192e0935666ac8f2aafc3558445e8fb31eba406ca0097e1298a5aa40d281a71cea09c473357e1aac222f47d98f5d0cfa207480d824b028e0ebcbf082711c2e39d43dd86dd230e36dc9599141013250cc8a9975d2dfe4344acd958b0aca425c8318fbf0fda20f494c4e17917a19f47d9928d028e0ebc73494cb1ce249d424990d11e560694acd81031c5a454c84b85652b1643e471591650b1a54d470b8ec51f7941c661a8c45118a3f2c5258ee9163e473cbef92b924624194b278b37117e22f47fb931b2ce23b84b2c903318924b3c949d4271d2a4b0abc4d015186a31144628fcb14963ba458f91cf2fae22fc7fb88bd231a554c94697df25722d8c91890652c9e2cdc93c8e3b19722b9c5f4826f18ce2ff440e824b075e1e8c2378e892972406ca0c93431f761b5c3cb91fd2cfa4b74a938ee1259640cca228e952586509c62496272d4a37ac786906115aa4744ba791d9195244fea8496d2ab0b5aec8d057d7903a22e423794b909ae22f4beb889d0ce617dcac2873d227d5f5e5f48ff7103a22e47448a4b1dd22c7c8e78a5f267e5a0495c8bfd117a4634aa98b37202a23147e58c35188a2d8cbeb97892462593c96293bb2ac21bf4832953d19722b5474e8ef31b7609bcb6192cb18ce3eeca2287971d2a5be2bc4d7d7103a22e423794b9117a4634aa988bf04de319cbc48ad504e23ecc7348e7121a24f4479556f9a5865be4b104e8990f63a22bc4d7d7258a2fa45fe8a4b1dd22c7c8e78a5f11724cfcb4092b916c6593ca9e9015186a31144628fcb2462419459b88bd231a554c74e8ef31b765b0c96594451d2a5e2494957d797d22ff45258ee9163e473c52f88b9267e5a0495c8b632c9e54f480a8c35188a23147e5923120ca2cdc93c8ff7117a4634aa988bf15ce4c54beb961f256a4b2c8199071112e2244b7c8c49259e3a54949956115aa4ebc137969f18ce557ca39914924564b0a838d015118a2d8c5f48bfd14963ba458f91cf14be22e499f96812572593ca9e8c3515ce5f5c95a9033166e49e498a961f188a3f2c91890650f46135c40e8ff7117a4634aa9824b117e0ebc83895610dfa2b54a0c93af2cb25a7c62492cf23de3a547e2826f18ce417caaf87970f1e47f48a492dd2d8e332466596b120c2202c85395dca0e340544628be917fa292c7748b1f239e297c45c933f2d024ae4b27953d186a2b9cbeb92b520662cdc93c93152c3e31147e5923120ca1e8c26b8ff7117a4634aa988bf04de319ca228e9520364d0c9ae90711f662b549d796592d3e557ca399149289e207445c846f29723fdc45e94cb163e2cdc98a8ae7117e4054462900b2d7e4e6c9e1544f9952513c71b91a2a45748acb635293903a11bca5c87a31fee46340a388c51f960ebca65826f18ce509c9618cb920360c9c9a183a30fba1f9c1b390a51e71468e91591a2a47f3cfc853506ba84e5e2662496592f12589aaa9c269103a22f47fb88c710c61ebc8058ca7166e22fc80a88c51f9630d45258ee9163e46c48e78c4517fa09bc633955300e641ac44e8f490bee4b047ce945b2fbe4d8cbb397992e9e1cf47ae92b914c22b5498d95771cde11b47888ee117d24ef46ad8fc720664b2c171942f288a4f3c8ec96d323425aecb26942704da312495996271b4e54a2835d55304de319c5fe881d028e3fdc46387af2016329c59b88bf202a23147e58c3514963ba458f91b1239e22f46228b631c7632e48358c67103a231c8058ca7166e22fc4628fcb186a292c7748b1f239e3fdc622846f17d252e4ba78ad51e064ae493c92312c9e4194a1791d123b25b4c91f91a0a0d7298483592c504e25c4c98c964f1ab64194a1791d123b25b4c8d096bb2af251149498ee11bda3eccab0974f1eba39d437d86dd246e2fa49bd9067256654f4b4091ad2d9249e41068e3ca0d7231c8058ca7166e23147e58c3514963ba48e78ff7188a5f7c95c92792462593c832942f23a24764b6991a12d7655e4a2292931dc241aca934efb9df65a96b2c96272d4a5592aa9c26f18ce20740a388c72016329c59b88bf202a23147e58c3514963ba458f91cf117a3fdc62288b914be4cfc237968117d252e495c92792f322d8c918964f20ca5d3c56a8dbb1de6513caa98221197209b42068123214235eaba7c8bd1f665584ba78d84aaa72ff461a88c52c3e3b8481991cd23a24764b6991a12d7655e496796592aca5e6caa993452d215e6626b889d0ce617dcbcc945aad8f4a448405015875e22f47fb849f10ca4054b8d96c7246a22042f895bf118e1e4c394889d2e163b34a9795ff11823fbc0a396b72f2a406c138826d2de2359c959972b287a46b4081948122424594af6948cab7f3fdc7c188bca46b09a445f96c7202a5c6c45e826f25c2225c4488e3b246a56fcba6971b0f26207446081471122225c45e8865093e1ebc80788c106660cc4ab682712565403e138826d256653148d6956d290238b4af68f2f0aca59d4807883d1ee95d3640e87292a5e23040a3879300e6127c1d7827104da4acca6291ad2ada4e7ca4083330206546c7168fb50f3657b47978f6d05520acc2b282d72e9a3e8cb5c95d3100e202c29988d2ab7f09bc3c988bd093e1ca443291451e2e48d480a971b2d8e4b8471d88bf103a4a34adf867d2ac2))) (q (q (ReplayFast.packedGroup 6 0x3ba48e792b917d2565c8198c451f9648c48328c67288a3a5498a80731d12106420d8bfd229a509c624965f1e1a2b9c1388efb2cfa46347fb941d283e35746f5906123a247647c691a12d7655e4654901b0f46051c462824b26863eeca008ebd23fa52447a188d12956081c88c921506a644bab3ed6272596549c5a58b4d2c06193ca7191d123b23e348d096bb2af232a4b3e8ff710c61ebc5a58b4d0c9e5e6c40e846f29721e8c26b86fd2996486c9b197670ef23d742af967526965e0481382df26125c3489e567da8324d0c7dd86d70f2e59f27b5c2711df5597e58f8b3724f22ff445f88bd2cbe4b2c7b55315afae22f4b8d918d0842207445c84d708de52e498a8b630ce617dc80d96d6a62b3fdc45e9015118a5f5cb8d9799231a108445c87a320ee2b5458f8b371496297c99f968124f23ba48e792b917d2319c20c841b117e3f2c61a8c452462565c8329033288a3a5498a82212f0622e499f8a5f17fa2cdc45f8b1f117a292c8ca8dbb23d55e0e6249427229a32e413696492f054c5680a88c5186a22fc58f8b371496297c45c933f2d0249e477491cf25722fa4acb9033188a3f2c91890652fae22f47fb971b231a108463394451d2a5e6457393152c3e4ebc45c97d7117a5c6c8c684210f463eccab08f5d203650029d7cad5275e471cb2c969f1972557ca398f972291471e58f8a4b2d0249e4b0f88c5186a3ba48e792b92b2e40cc6228fcb24624194a228e95117a3fdc9d796592d3e557ca3991c72cde475c8ea91a1211d41de7d995611eba406ca0051eba59647aa8a6d66f23aa47648a68f8ca3d7589c8f59658a293452483b508fa33e3e32bccc8bd231a09a4bcc533ba3a255e48ec933aaf33207445e8ff7118e218c3d797d72e3622fc80a88c5028e106c20c9799117201cc111908f16c617dc0f48f9d2582516c0f993632ece5d3c39e8f5d1b4e55dc23693932779423e45f97991172088c03997d708423fdc46387af2e3622f48478271258a3eccab0974f1eba39d437d93dd2a265004b5c928327723a72962d7d70842319c6539015186a31144628fcb17d2292c7748b1f23623c04bcc88b9117a29848e7908f258a4c64b27936120ca50bc20c841b17fa231c8058ff72e362b546f68ee1259640ccaad944518924f3ca138faea7274e4c7a24e9d830650cc9c24fafa3b2593499dd5851f19423ebcc8a612fae1084633841908362fa445e8ff7118e218c3d7900b194e5c6c80a88c51f9630d45258ee9163e473c6228ae72fbe4ae4918964f20ca50bc71d8f0d1e0e2b5453b8a75211e3eccab085510a6e14fc2a08f5d2676544c40888131f5d5e66beb842118ce106420d8be9103a231c8058ca71fee5c6c59b88bf202a23147e58c3514963ba458f91cf117a311499f846f29725e64ba78b6315aa3c0c95c92792462593c832942f1d3a38ec7868ae704e2565c8199445279e554a74ecca7188a3f2c5258ee9163e473c78192b924624194a178bfd2c9e54f4463900b166e22f47fb8e9d1de636ec95a92cb206651149e791d91f1a4684b5d906b2c99554e8ec8f8d23425aecaa99578ab2f593cacb4e3b97fa54f458f8b3724f222fc7e588bd188a4ad4b2f9033259651149e791d91f1a4684b5d964d284e31247b5d627283a507c9d18f6b2d49554e65c8efb84da358aaadcb37117e292cb13941d283e4e8caad8f6b1df55cfe5738a6115aa2ff459b88bf163e22f4b38973eafaf09a445f8ff7117a4634beb8223202a23141378073103a554c71d889d1e9217dca0884df20e23ecc93485772ac23d7434b8ed529da1e5c3c7885d2fc23e641388e750f761bec95992212f6a49947be50719fee22f480a88c5231a554cbeb826f1c765e245308be914963ba458f91b1239e3d24bef92b9236a2b9c8388cb918ce2ff459b88bf1f9630d46228ad526363c44770948725963f1c819967b25253df693e85c6afc3558445e8fb31eba5d3c7348e711ab2385a949d44518924a4a838c8bf044601cc0a383af04da0c9c13883a323374acc8be567b966e22fc58f88bd14965964b138d651aba4e8caad8e792cf6466abc4c4df0bee19cc44e881d08de52e480d96d69c7722f48c688bf1c7653140d281a71e5538ee80a88c5117e22f48c695532fae09bc71d8c6716c64a3465c978920e25f8440e81471efa39d43dd86dd22a65bfc993883d2ada1fb419997c4adff405446288bf117a4634aa997d704de38ec6338b63251a32e4bc490712fc23df45308be904e255847fb88bd1f663d743dd91871cea19f480a8c35188a23147e58a4b1dd22c7c8e797d7117e4634aa9928d2fbe4ae45b1923120ca2cdc93c8e3b197209bc6338bfd103a051c1d7972b25660264a19975d2dfe4344acd8565212e4e047df903325325114b3f93451d2a58ac9615153a02a3fdc45e918d118a5f5c1378c6716c622fcaa9928d1c7632e4bc490712ac23ecc7ae97e11efa1eec8c38e750f423ed45308c35188a3f2c5258ee9163e473cbef92b92462419459b927917d2088c0398bfd103a092c76a95130f2e5ae4138951f2566454c9328da727ca3efc7d293811b861f1cbc090332ca632a4a9394452bc250bc96596f89efb1e843cd9561117a3ecc7ae867d231a554c80a88c52e9e39a4a658e7124ea124c6ac8e1711221ddc7be850d0b2e163c2ca8e15228e43e48b084bb23ce) (ReplayFast.packedGroup 6 0x544c39e873b221a2b54781927923724194a1790bf2cd25c2c463905f14c220745fe83af28b22d8ca938ee1259640cca2296a4a4ab4b0cabc942723aa31248ec8ee324a95f06463824b075e3fdcbdb836729da5ddca4890d6ad4b5edc65c96d5258652f6a138c492c4e52f4b5257b7864e5edc1d14ffb8f3617c47fd92950d124d02b0bc8bd231a585ca6281a5034e3caab0bd68700e64054beb88bd0be25e64462918d028e231c125881d075e585c8c787bb0f7a406c138826d1c764acc6ee846d28b236dcab680992b3638b4a8d8e17037252449de92ad05565f02b0bc8bd202a2314beb9799118e5a1c7fb88810be24634a8994c10e7a1cecb0b94598ce65162b0bc8c5118e092c1d78271262e546cb0b531786660cc498b505f84de20747fb85f111021a748b687a32d82417c7fb96c10f46135c34e846f231a09bc91c97891e7e1ef49cc827104da52446db92b3013256bc0dc975c9e7f1a742b1846f103a4a342e187a322da37a42f8970b1e7e217c80d967928323eec36b8e0d0f1e5b4282fd34120be217c80d9056a0bf3ce43de8f372aee417c3cb9056ad0f5a1cb8d8a4b1dd22c7c8e78a5f11724cfcb4092b92fae1a742379799195220745f48bfd202a23147e58c35188a135c3d194b926e2260c44e88912bba2d8c918906504de319ca179753117a17c44199679273e1b5c27e949caea7292c7748b1f239e297c45c933f2d024ae4b27953d2fae1a7426b93712f323fdc40e8e892ea614a445e96c1195217c480a88c51f9630d46228f3f221a57bc56a96c9275240cc96594452c4e3124a139695ac9a5b1ab43d7d711721a742378563103a22f42f8888109ae1e8cb6095dd2d0e5f5c45c869d202a22f42f897992d2a1e8c26b95dd26e22074b608be914963ba458f91b1239e297c99f9681257246d46548bfd118a3f2c61a8c45227e106c210841918ce41dc56a933123724194a1792810f7a3cdc9cc905f29d220dc27e84f723f54a0645e97d7217e292c7748b1f239e297c45c933f2d024ae456a93312cd254f47fb8de90d3a1e8c26b95dd1f924dc4295852925023a448b69695202a2314bcc88c7049632a42f888811f9630d41d78c452e163cfca61885f21325154af78e832d9240cca2293cf23b23e348d096bb2af2593465c9427081a0c9c8018c49214a589c1b592cb05aa5a0c7a28e8f15ce081c84d513fafae3fdc45e88b91bd21a7480a85f12f321e8c26b95dd1f924dc48b68a4b1dd22c7c8e78a5f267e5a0495c8ca9118e158c5f488c51f9630d4622826f18ce5e245b1913f0f4611bc40e91f92036170ca0c93431f7639643ee87971b2144fe83b923119722b548329331285e565c89f5687ad0e1b5ca748f191e6e39343fc513fa3a240cc8ec9445227d5e66beb8ff71f0622f2bebc2692fad37465308b1f117a292c6e853b99fee1ebc45f80731e922304110921b28025ed4a89932729965ae49dc8e752a4650cc9f597169dc73324665839b101a203c1cc93452f023b8abebd7d7117a40544628ff72e36463420c841b028e5e6445f83af262a088c7808b6327be17dc0f481f31b4a5f5c45e9015118a3fdcb8d918d03e6137c2fb8f49117e088c0398421103a5e647d995611e2a5b5c93485772b623d7434b87970f1e53b4bda885d24fa38ec7cc85c70f7648849324da59b4a3bec65c840d064e42341bc836d214a53b4a48939322e93bee5f48a4b1dd22c7c8d891cf117a3c045b18f492fbe4ae48da8ae71df6298498a97d7202a23147fb971b231a10846338bfd166e22fc7e58c35188a2b5498d8f11290e4b2c77090652cf64b3a780cefb117e22f480a88c52fae5c6c8c69315044601cc5f4842118ce5e6412583af1e0232e4a028f972c923dac6f68fb32ac23c54b6b8f5d20065ed4a8b4ded918a30d445f8a4b1dd22c7c8e797df25722cdc93c9597206631147e5923120ca511474a8a61117a3fdc6f696712e7e5964aaf947322913c0677d8a61117e22f480a88c51fee5f5cb8d918d262a088c0398be90842319c20c841b2f3230d45258ee9163e473c78090d31f66558498c8f5d1e2a32a4b2f82712dae500471d8e750f764f74a899283023a3a72b2fcc451f96292c7748b1f2362593c6ad9065285e2cdc45f8ff715ce5f7c93c9597206651148a69579284e475462491d92cbe3e3478391a114ea4cd495196ba9e032fa45258ee9163e46c47808efb14c24c54beb88bd202a23147fb971b231a1084633841908362ff459b88bf1f9630d48e78c4515aa37b47818f0b25964ae493c90652ab6565c9674e3b9eba2314a658e691ce209b470b56d792fa41da78ac8bd1fee3eccab08f5d231a20743d7974f0df61b748c38f152a265ed43e393272d72547c941926506f21fca967cc492ab24b3ca138e9522993beebeb88bd2e364634210881d09ae11bca5c8efb16c619cc2fb901b2dad3bee45e9015118a22fcbeb9799262a2c7c59b8a4b1fee5c6c8c684210f4641dc56a8f0324f23ba48e792b917d2319c20c841b1f9630d4622964f2462565c8329033288a3a5477d8cb91f2e38ec45f840d103a1e8c039918d04960ebc3d78863203650649a18fbb28023af43f391fd292245d4b8792dd1b4e3d1271dcca91c763c347b58ae69df740544628c35117e2c7c59b8a4b1fee22f4beb971b2f32463421087a3103a41dc56a8f0324f2)) (q (ReplayFast.packedGroup 6 0x5114b4a50679972569c9c18cc91996203c1cc90672fb95bde45e8865093e19f43dd8f37299638acb7b55d1918a1e4c40e846f2ba252e473457d784d25f5a75ccc35188a23147e58ee9239e3ae495c923120ca50bcb278a611e1a5f647709033288a55e48a691d5284e47646248f8d2cb246846af919726525aeabebcbe9117a5f5c2f890bf202a23147e58c35075e292c7748b1f2362473c6229799118e32a4125968729865c6c44e88c116c6260c0a3826f25b2319cbdb918f10665adc13890d71182051c1368271202a2314954918f04de319c5b197991952231cbeb8563103a22f42f890bf11023f2c61a83af14963ba458f91cf188a4a346db92b315ce5f7c04c9433235a4ae4918940d02065204b27906519723db4861942f24aa498c79b956115aa3c34ad292bb270e575a86bcb35298e593c6ad9065285e435c65c925524f23c0cbef8ad521b60f1c33e95611e6e3f8c2498a612b3a5accb4057b7ad0e40544628ff729862274460826f18ce051cb8d8b632f3232a446397d717d222f485f8fcb186a0ebc5258ee9163e46c48e78c452e1640acbdb8cb91bca5c1446388c10496546c1389316ae0b2cd4a63964f1ab64194a17925524f23c0c56a910d1ce23564b8250d7918e230496c824b075e0d9cbbb952321ad498e45e92750926498a92acbfd1f963fdc62295271dc240cca229254aa3723041d7951b04da48340d3956ca41b546c79554c3ad0e5e6465488c7103a2fa45fe88bd2fae17c485f9015118a3f2c61a8a4b1dd22c7c8d891cf188a09bc63394c30f764aa43de920d29861ef480a88bd2f3223148c692a90f76463cb43826f118e092c1d7807304463d0481588371b5e546c76a91fd04e238eca918ddd225e4e647a2826d28664faa7a0cff729861ef480a97d7117a17c4bcc88c5231a4aa43dd918f1e82585c20c841b2d0e09bc63388c7049632a440e8be91f9630d41d78a4b1dd22c7c8e78c4529da524439e8f5d28b255dc737956108da2d8c56a8f03257248c4832942f2c9232e4ac296cb14c237a43d18fbb268650643cb91fd0dae415c96e95d72b4a3c34573826d2779483659a94c7241a3cdca2c956116c62b54b278f031ab649e48329527285e3b849659033288a3b8c65c826d29d2524414c8e16a9d33fdc463824b19523f2c1d78c451f2e400c3ee93cf29d247647da8f8d1ada54848d04ee39952231c4628fcb186a3fdc6228ee2aa4354a4b5d96272a4148364638ddd1c754ef611188bd0be24acc9de8f57290248348b28e671bee355ab65cc35188a23147e58a4b1dd2473c78192b924624194a178ff72d964cc48198a75266a5114951933aab0b32a44638bfd118a3f2c61a8ff7188a565cac253bd813201cc0a394332eba566c0dc8f45277959263de8f5d08da1cf4abb9491044601cc463824b103a0ebc136840d2c92400c3ee93bd28663d4ca7454c3917a4054462918d2c2e106420d968704de319c7fb97d7110217c4bcc8ca9118e20745f48bfd217e3f2c61a8a4b1dd22c7c8d891cf188a5c2ca8994c329821cf439d910d15aa3c0c95c91b51cf232e4b6a910f09ae137c5308b631e16593c832942f297a3fdc45e97d72c2e405444085f12f3223148c6970b2a261cf439d910f2d0e09bc6338ca9186a31147e58be914963ba458f91b1239e443456a8f03257246d426f8b6309ae29847859065285e2ff420d84192986231ca608e79073e3ee2a5ecb35272a3b849659033288a52f48a64f418d3e3d02887c8bd202a2314bcc9687231a585c20d84191fee5f5c44085f12e16530c46394c12a261cf439d910d1cf232e45258ee9163e473c56a8f03257209bc6338ca917d22ff485f8fcb186a3114a2c8b632c9e48c4832942f221e5a1c80a88c5117a46341378c672f3232a461a8c451f96292c7748b1f239e3fdcbeb88810be2544c39e873b221a2b5478192b928b22d8c9189065285e2fa45fe88c72982530cb8596170832106cb9b8147118e092c1d7826d081a0c9cb249441286642941b5917504e23a3c9599650ae6f0e7c7dc510f966a49e4a938ee1206651147714e79918e092c1d7832720065104852836906d60df48ba82dd1e8a3a3c01493d7040e40baac2d033288a3b8eabc914d23aa509c8ec8c491f1a3b8cac24fb9afae3fdc2b188811fb22074b6a8cb914963ba458f91cf15aa3c0c95c964f2a7a5e6446388bd0be2405446294c1298646341378c67028e092c6548fcb186a0ebc62290a51b5e546cb39826d1f7239e4a1993452d9240cca229579229a4754a1391d918923e34b1391a125965aecbec8f0d15ce09c488792b32e6d585eb439015118a22f48c6826f18ce3fdcbeb85f12f32051c65488c717d22ff485f8fcb186a0ebc5258ee9163e46c48e78c4525b2585c59a94c7236a417c8c787bb25521ef41d197e115aa38ec7818ddd24f25164b3491b916c64194a93942f1dc240cca2297c11972495282fcbe914963ba458f91b1117a473cb0b94c7236a2cd480a88c52fae5e6446396871fee22048c6814720be29841378c67195220745fe90bf1f9630d41d78c452e16544c39e873b221a2b5478192792cd246e4832942f2f12137c5b195271dc24b2c81994452d495e26b439015118a22f48c6826f18ce5e646548c35188a3f2c5f48a4b1dd22c7c8d891cf2c2e531c8da97d7166a3fdc44085f1028e) (q (ReplayFast.packedGroup 6 0x4e8cac45291a5223546b5d8d511b155b1e96196c719723e5cb72526b917e4514beb8ad3117a49ac61a91c3117229841378c671cea5c6c20d841924d2470c45c826d22ee09c46b15177917e10347fb8e752e3649ac61a8c45228a3f2c5258ee9163e46c48e797d715a63c0c95c91c314c222f459b88b91e22356c832826f18ce088c03988bb1f6655847ae90d317fa2b9cbd98f0d24ce5b9c7709033288a3a548bb83a91e2a3e5c1938ca9279e4764bd591a12d765934a138c492cb237445b185f71dca3dbca765177917e103403988bd1fee5f5c45d8fb32ac23d748698fcb14962b4c7818b1f118e329cba7917728b62fa437d932720025ed484697852a3d49a665c92691e922d8cbd288b904de22f4beb88bb1f6655847ae88bf2e9e1becbda90d527715e965f48ca9186a31144628fcb14963c0c7748b1f239e5e947859065285e4ae446388bd2d965612934cc451f96292c7748b1f2362473cbeb8ad31e064ae445f8a61117a2cdc45c8f111ab641946338ff711763eccab08f5d21a62ff457397b324ce3b8481994451d2a4534a138c492cb237449348b62a1ab026c86a4f6f86da429273ad145238622e41378c67117e088c530926b186a22f4beb88bb1f6655847ae881d1cea3dbc7a493bb16c632e4af78499092655dc79b8e691e121b7477f88bb0cfa154491b87cb26f6511a77fcca91dfd57be65c88bd1e922d8c45f88b900e6298477f8ca90f5e57ba7b7d26b186a31148a28fcb14963ba458f91b1239e5f5c5698f03257222fc8e18a61117a2cdc45c8f111ab641941378c671fee22ec7d995611eba434c5fe8ae72f66499c7709033288a3a547b788bf238622e41118073228a543c6d98df71e560a646ab4db3917e103473a91c31172088c03991451b661ebc45e97d711763eccab08f5d103a19f4ba78f1520de1b748c3883d264e1f1c93287f89b67451445f91c3117a5f5c45c88bb21a609bc6338e7519521034193807304460ea46d9950f280a3eccab08f5d17d255fc5b1889d09be4c2ca8b4f6f99724b0ca138c492cb237445b1889d24d1511ea238f6e9dff31147e58a4b1dd22c7c8d891cf2fae2b4c78192b9117e22f459b8f111ab64194a17927917fa3fdc5f48eff24aa40cc5a58b4d2f36580ca22864f2af252dc71b9080abdf22f4beb88bb1f6655847ae867d2e9e3c5483786dd230e20f43e393b6a4d317dc26f926929da4df434b885f10ba57bcb484e75a4d630d462291451f96292c7748b1f2362473cbeb8ad31e064ae445f91c314c222f459b88b91e22356c832826f18ce088c7fb88bb1f6655847ae90d324f22ff44638ca720161ebcba7942f17d239d437d9237278e37dc9f08ae71e922d8c77f9033288a4f3c8ec96d323425aecabc8cb904e2358a9f0c8b904de319c6228fcb14963ba458f91b1239e3c0c95c88bf14c222f459b8f111ab64194a17900b17fa3fdc93392cb1dc240cca2293cf23b25b4c8d096bb2af2593465c9427280a4f84624946127564b045b153c797d231147e58a4b1dd22c7c8d891cf2fae2b4c78192b9117e22f459b8f111ab64194a17900b00e649e45fe88bb0cfa3fdc9e3906f16c63bfc9ca9033259651149e791d92da64684b5d95792c9a32e4a13908b18922b9c9d551c3a4d630d445e8ff72fae22ec7d995611eba207458f8a4b15a63c0c59b9279117e45147e58ee9239e4ae433e8c4509ae1e8ca6c846f16c652e4918974f1cd2532c8328ca91ce243ac2498be92386565c7e49033239a09bc6339445279e4764b7b971b20365002b7bc8c704960ea46548ff72da64684b5d9579197209b41939357212a0d9cace526b917a3fdcbeb88bb1f6655847ae881d117e4514432926b118e0ea4b7b88b900e6088c966971b285253b499385fd299655dc7848f352f6a5ae494197db2a02547cb0d910924ca5c5c6c983791cd63efc154839f2ce54b36beb88bb228a22f433e956124d6231c13796f725c22d8c6338ca921a622fc966918f0f763cdca658e7121be2fa4915957ea59b22fcbeb88bb117a4514ab0926b118e09bcb7b92e116c6319c6548fb31eba434c5f4957f02a64b349dd8153117e22e40398793117a219424f867d2906026c04c95ed282a356484a8f2b273e4acc0c3818523123ed4a1c8fe72506437c72e96a72ad54b36b5792cd034e3caa915d1891e5555fe5258ee9163e473cbeb8ad31e064ae4b278bfd2a7a48c459b88bf1f9622f47fb8c4515ce5ecc7868dd124ce5b0cb17957f218251148e692a11892509c961964d24555bdeab08793117a3ecc7ae9718a20f1e4c45e92a9220e5bda8a2c8bd1fee2314432849f2fae22ec3c987292ac2451478b96f72e163fdc45e97d7117619f446294a52ac2574445c88bf044601cc3c98865093e1ca478b96e12e36108420c891528524d9c6d688591daa4c9cabb96b92eaa586c88497b51b725ad472e97db24fa540410c82172286364c8ee8ee70a6e38840768ddb03ad5b867fb97d71176231445e849f0f2621943948f170cfa5294ab095d1117222fc6228a4b1dd22c7c8d891cf15a63c0c95c8a61166e3c446ad8c3317d249e4b708b632b2e3f1c9ca926b1952231c869826f18ce419c6228a4b1dd22c7c8d891cf15a63c0c95c88bf14c222f445c8b371e22356c61992792b2e3f1ca1788c517fa3fdc9dd8f9715ce5ecc6e892e32012) (ReplayFast.packedGroup 6 0x1ebc45e886311865f5c43f836f06e23ceca24970f29961bec83996ef117141ce45f822300e641caa79c8bf118e53cc7bcd74f118622f443197d728923ceca6586fb1ef21ebc39992370bf621fcb87879d1ad21b8440e95a31da24edcb778e291c0215943e287c1117216cc2d68e6d04463acc24c8da3028e54cc81e54f3ae9e231c3d788c32fae22fc39988bd10c6512479d94cb0df648dc43f970f0f3a1b8440e96ef1c0222e4111807322fa3c6c84a94f3028e22ec33e8551207a126490f91a51cd935a62fe873910a55d3e134974f2fae22f49fb8d692efe5f5c91688c30dc209c4136902323015d3e6b4977f2b7222fa6b4c2691ad25d3c4634d699ad222fcbeb88c3118e48a419d96bca45322ec0a388c3075e5e54beb88bd1ad222fc9fb88870f3a1b84463922d0ac648a480d87f91c02487c2f8943aa98b2ff4ad592cb1b1535a66b4974f118d35a6461881d11865f5c7308d69035222eca62814706861e7437088c7117a59e491688b904463b7a6b4cd69118e5d3e46197072e9d35a645d88c32fae0ebc0a397951cc209b40d494c50f3a1b8446388bd2cf248b445c82231dbf5f5c46186e11dbe1ebcb838d690e664b440398e731cd24fdcb06973b26d654c28a2c8bd2fae451420e84230e5243d4954917aa28b5dfc45e97d70f261c848a28e4125c222ec7d88dd5117e088c80d826f04d209c4136971911864acc370879d2e2201ccad98f611bc6520c9548dfb103a3b448a79265059e497a6ead7d710fe37549fb8f36a5c32194beb87210f2609bc80d826911861e7497095b32fa63b3445f4e419c82051cbbf88bd117619f4b54832f0752437cbbf95b92d51437e45f8e5f0be2437c8484e41ad520cbcbeb977f075222f424f901b04de09a4138826d1c82230c7789091200e56cc8c888bf29065d24432940aad5309a446396a9028e22ec87b88c2ad53231c720c8bd093e5f5c80d826f04d209c41368e4111863bc480395b3117e1374a4196a92c0a5d2475751ada90219cc8d65145afae1c843c9971911715dfe134977eaa1350bca84577fafae2314bbf8725117a219443f9145093e230c37094651b7a19f43c98fb10f3a560478b93c92a7e441c45f970f2d3a01cc37d881d1f22391472e8f1b1c5d5196beb887f2e361084a3291f51d9536f645d8147075e5f5c462872510fe09bc97087930f3a3b5cbe988bf2de236f4b5b8dd4afa709c413697d3273d5c46beb8f3b0e4a2194b99977928915dfe13488bd118a5dfc45d879311865f5c3ce8721273e136cb88577f84d25f5c46287210f26051c20e88bd093e230c370881d0f3a5dfcbeb879d118a1c843c9841d035253149cf577f917e158cbbf901b04e209b4730939f22823bc4a4197b92e9242247228df32931451613497d71172406cb774d51aaf24f3c6a856e59f963114b169033288a3a54b1396e4afaf5f5c13488c29e1b2ff4b7390b0a95b1e4c3948ed49fef2274a2d530ba85e57b2a84d1d12a1154fe46288652e1654fc79b57d784d25f5ab63d64d2d8d5f5e45e918d2fae22ecab0930b0832106c7fb971b295a1ef43dd918f1e1a32e48a294d7117209bc633926b117a3e0c65493a5186a31147e58a4b1dd22c7c8e797d715a63c0c95c94511e922d8c9189065285e593c463824b075229842f8888117fa22ec33e8f5d1cd2488c2498daf17d242f49a2953d2d965b246f88ee2a61752b4beb88bb261652b4a2881531fee09b4138918f1e1a32e48a294d7117209bc633926b117a3e0c65493a5186a31147e58a4b1dd22c7c8e797d715a63c0c95c8f4916c648c4832942f2c9e231c53085f1217e22ec33e8e7109263cac5f490bd24aa49e49988b35291242d2985d5611e6d5226959959aa95b3c3493588bd1fee5f5c44088bb295a5c6ca89873d291152b67868cb9228a535c1378c6724d622f47fb8f8319524e9461a8c451f96292c7748b1f239e5f5c5698f03257251447a48b6324624194a17964f118e29842f890bf110222ec33e881d2daa52242498be9217a52b492a4f0da28a535c45c926b117a3fdc7c197d728a2231c45d93bb2e363c343de92a92ac23fdcb8d8f83118e0c9c1d485f111023d747c3968f2616124c7b190f121493c3645e8ff711025f5c45d95130e7a1cec8865451a28a49ac45e8ff729ae09bc7c188c7049632a463393a5186a42fc7e58a4b1dd22c7c8e797d715a63c0c95c88bb188a2b9c8698fb32ac251447868f5d16c65694b2792312fb24194770942f2066511475c8ca9188a292c7748b1f239e2b4c78192b924624194a178ae71e1a22ec86997d9118e0ea453088b91fee22f42f890bf110219f47cb8327279e4764bd591a12d765934a138c492cb2357c8cb9565266a588cbd98f51166a40ac93192e89d7332e475c971b17d24952a6bd26b2fae22ec45e8ff721ca3e0cb6088c729ae4eecb8d8f2f2ac23cdaa6bc8bd2fae22ec7d994d6abdb47448199509a3b25114a8497aaa91337948864f2f917a3fdc44097d71176544c39d910ca74b3fdc45e85f111025f5c45d867d093e219472f94a7274a231c31e83a92e163b343c987291f62517c8c78f2f291257b4b1e968f1e6e225c4488f750b2239c4a54861d0c3209b4795939f1d924d5c850879b2f2a3fb2b72cc49284e5b92a77c8bd29de37427d8c7931f615b96961971b2299362eb2c96271aca))))) (q (q (q (ReplayFast.packedGroup 6 0x9b41428e672b3640ea75dcebb265d3e060a98f8104da4acc7338d631eb25bd48c494810c8a46448b090531bee4dda826d04d255e58427bfd1e9011e054cb578f2aa52b230c463900d1f6622fc94a918f064e5c2c6f28f7f117e40348c7970b0452054ca7f842327e20c1c138978726ed3dfe7bf8e6f21a2017cbf15295a01a22fc2f890bf11022cd45fe8ca9118e3f2c6228fb323fe30d4047822902a653fc5b192952f9a0c1c13783a90496319c58f95ed118e092c1d48271060e4a5445f85f11102230c40e808f045209b480d8fe30416401401582852e2a40eca0c97631ffe48cc7a293a124453f8e46393bb1f2e22fc85f8b3523fe2c7c8d5826f18ce4a5480685f111022ff44618ca91f9631147d98c35011e53fc5b18ad31e0a473ca63964f1ab64194a178be91fc649e4a9392cb1bd6106c4638f9704de319c12583071d0e32a47e58c45186a08240f197251e564db49c09033288a4f3c8ec97ab23425aecb269427189250b4b134deb9dc240cca2293cf23b25eac8d096bb2c9a509c62496271bd64e8ca79927f1cf60e04a0995b728da384c75655ed997244aca7195ed041600acbad9529237a4194a178d51288a40ccb648be92b1654f480d903b2c9e45b48e79434abdb2cd44618fcb188a2b4c7f18f05233a496491892792c9e4194a93942f1dc257b2895c30700c20b8c9bb912b10a950b6a168e352a513f8e56988bf1df22984ab08fe31f0d538eb0894e31bd25d8a94ac8bf217e2cd45fe88c3118e3a1c6548fcb188a47fc61a808f0452054ca7f8b63201a108c95b931d21b6082458f8ad323563c148e794c72c9e356c832830704de4eec125909518ce32e41e38187285e3a3c5f4953d252a018482e91352a494a561378c67118e0ea465492951fba0c447ee952d2c214a566a8944520665b24a388def118e092c9a2942d07ee36babb5c8632bee124cbb5516d91865f44530867d1f761a748b694190f2e13fc3c78503103216c494a97bd217553ce1838c112a520a04b8a51ff84d24034394886523fe108ca7685fd29e622ec7d988c32aee17c445f807302a6023c9958421286302bcaca97b5286152569869494a3ff53cc45d900d1f662194394808f02a653fc8ff92b729021e4ca2580af118e5d3c43f92852bfe1eec954901b208e3d547e182772d595d3ea7988bb02a6023ca7f822923fe4adc0578ad32e9e3be45308da1006a0c5406a8e9100e63e226d0cfb329fe230c40e956108de52e47348e711fc65abc7954f55a0363ecc43288c3245a1b843ce881d1cd2453c73894dd0b7e16f48c88f4f23123caaba7d4ff02a608a480693f110ca5d3c7aa918f1b425c2c45f91e921b13d561e4815321295d3e806886529fe054c11493f12e9e463c6d0970b117e47a4795574fa9fe054c047974f2d5e47a4795574fa9e622ec806974f197253fc5b18ad31e0a054c0478229163e473cbd1923117fa3f2c622964f256e0824107886523fe22fc59a90bf1f064a7496b92792a4e231c65495b707523c34b7383a3078e061c1378c67285e2fa4965962d206651146a894e31fba0c4482e574f82a60f1484a54f3a01a2194a7f931d011e054c105932b0e52108ca764d698bfa4c92bebd7d7117a35a420e84232ef64aa48bd4d6984d235a26cfd1c51b3d35a66b494f30752230cba788bd2fae158c40e8f5527ee3cec7b38f3724965c2c1c190a49ad353cc1d497d711861b8443f88bd117e35a4a77879d00e63de40a9901b04de09c41368ecb2566227444b8891251e46b4a0a94332f2a4624a1c8e61229e45048c89083262e21144199052a62f16f43f64f79a9de22fca7988c32fae406c13782711d96319c44e8f79231e4c5c7cf4f7991865f5c137901b1d96224444b826d117e09c495986e10f3a3e4440e8e611ad23de4a77873300e63cecbbf94f304960ea443f88bd1da24aa479b8845106639c4249960d26ae46b4ace91652ba6420c81a4ed191865f5c137901b1d96227413688bf04e24acc63394ef1ad253cc7688f9f0aca051c716956c9b3f50bcb138d9f1aa13e7e5fe8b371f3e298445e8b1f117e53bc5258ee9239e5f7c95c8ad31e222b9c45d90d324ce5b9c8a28c351dc246c46ad97b31ad23de46548cb929e65f5c46186e12e9e21fcbbf977b1da24edc44e8897112215645b18feb1ba25964b1795092ab247146649445239a393c1cc92c32f023afca394f9fafae35a445e8f9f233553be6b488bd2fae22e47cf919b91865f5c9d395772ddd35a645f977f29e6092c1d488bd2fae0c9c9168d691172088c039919b117619f4a7787af0f763cdca658e71092656741b395a3212953be5fe8b37117a5d3ca79832727765dfc1d48d6914c22c7c45f88b914963ba48e797df2572088c46197d700e6466c5698f1115ce22ec86992672dce451461a8ee12362356c7d9867d2f661e74916881d0dc221fcbbd889d112e22445b194ef2cb258bcaac91c51d2622fcbeb887f06ce45f4852970e9d274254749815b02b2406c137826d1cc23cac7c8914f18ce4acc73894451e36551474a9083169a2fa46c494732d8e32a43e385510f9643f43fc55a384da4d5a87ec5ad21f9466e19388bf0752051c1d1827104da466a6b4d7d711861e743709678a9e75d3c45e88c71f06231c45f94f31ef154265fe96592c5e55648e29508a9e753cc45f974f118e) (ReplayFast.packedGroup 6 0x230aaa5d18f2e154fbe79d8f36a4b309bc58f925927de231caa591e91bc2399c806929511724f443d7932504d2230c8b98c352016329c6338a5f2fa2386c59b94ff16c6473c9aa929529fe49648ce94f111724f449f7826911861e8c01583070442054c997948328f6047489b535595aa3be49aa92792c9e356c9854de1834a3caa89bce731186231c3d7886320360e7ca4b91371bc211a407f8f3d2bca1674aec94e520c6494c8cc54f1844253c497981a528f5399e65c8271252a22e40a99259264a4fbc463919d04d2230c110846f04da048c3d183af005647a43d78863060e53fca2e8e672566406cac7913727c64cbc8518f3d23223a44a41904920764d7c8738da323325e2c92982451c32460c9ec859b207946769e8925927de231caa5900b201a1ebc6538c672f9a2fa49928b37252a297cbe888b929fe2d8c5698ef9233a4d54b27936104d2230c8b98c35259e496480693ef118e1ebc65c826d252a22e413488c308de4c949e887a3117615448f4881d1f6652e4986915b1cde500a8adc8bb0442399c95993e31d2248e487385af0b6a19f427d915aa59f4c2c58f9278a7a349648f494ff084653c40d28f2aa6173f2c6228be926154fbe92c91e927de4f447955403a996500aaf2d35d1cd249ecaf255979f96311493c9597298a4b3a9f7d01b252a22e492c8269118653fca89842311761e8c9ae96611f6639a498693eea2e71ca47a5964122e5544ea7881a5034e3caa9e8c33327a14c9692c929511724034a7f888123d209a446187a304de4c942118f2b1ce6544c39e873b1eba55dc986846b0f0613fc9b95513aa261eec986901b0efd4c96a7881a51e55496680688bf0be24a5445c92590e6612d4183826911863cec9929295117249643cf88bf201a1ccc0a98f83118e09a446186e12a6e220425a8f3b075217c46fe84231122225c9dd82712a0a425480d97952156494473090571c96457cb558e6d0d16145c87593f91f1e3c2472b947ca64b53b4992937709ca543292cc8bf201a3e0c46388810be24a5452f88b902a653fc5b192590842108c63391ed186a0c1c125912b163e09a446187a317d246a4105802b2f92562c81d901b08de3cf28d4cca91f96311459a97d1117e42fc8d491cf298e593c6ad9065285e2ff44638dfd15a63be493c95271dc24b2c8199445229a509c62496271bd256da92cc26f252a22e445f900d1f06231c0a9826911861e8c12583071bfa4964105802b2f92562c80d906308de3cf292ccc67252a22e445f900d1f06231c0a9826911861e8c9dd8cb9075222042f888bb17d209c492c872910ca517ca828f391122225c80d97950f761ef482b930d294e1d1c9cf5259a9fe2d8c94a8a5f2fa22b4c77c919d24b2593c5fe953d166a22fc85f91a91ab63f2c622900d110222e46fe8c3520ca2c7c93c95272596540cadb96e4aa97403443187332892552cb995505860e4344a8295fea29b4534b268cb91f2e4a428f6c72923d93fd659b8bfd18ce2c7c7e58c4520ca50bc6a8944520662fa4a9e96c91fea35928b9d5770e5252548b987bb2b0554ae9bb952b212d56266648ccb07322034ac44d6595a63c1445d8ee12d92549c6b293a32b9649e294ac08f29fe08a494a88bb265e47fc0d281a71e5547fe94a88bb041647fc0a9900d117e3e0c463926d2d2e3d1413883072d265b1294ad29504d2230c370879d103a48b4a7f9699201a1ccc43f808f02a647a4bbd94ff0846054c0479712aef75dec992918f0f5e17f446394ed24460c1c13883a904964ddc7c08daf21ba406c1369535256646640588f58a893218ca245699a52a403445f85630e6647fcb4c8269118648b440e879d0dc24c947a785bf2036453ab4cd00d117e3e0c46385f12d32054ca7f84231122225c95b9245118620743ce86e12036453c7c88e010b7e56449a05245811e08a492294f505960b347cd5295a01a53fc94a8f83117e486c1cf827123d208a40a98eed27e1486ea7f900d23fe4a547c188bf2436329c138830717d209bc6338269163e47a459b900b1f96311461a808f04522d8c7c08cb9262653fc8068fb3252a218c7c188bf04d24e6446194ed2ac23d72989d327265e2b4c78291cf2626230c7d985fd2aee1e8cb30956129954c4e5308ef926254e668f4808f02a6108cb578f2aa437403494a8f83117e09bc13488c329fe47a43d78fb3011e08a40a997130846486ca7f8153011e403494a8f83117e47a413890d12e26108c12583a9060e09bc13488c3103a218c7d991ff0f4611bca5c930d2732230ca7695611eb9486eab08f5d2a26486cb5c93270bfa4cac839957703063b02b89d6af1e554a5613488c7252a47a4b89827121a15c4ea7f9295163e47a40399713118e3a1c6548fcb188a47fc61a808f045240345b18f7f0842108c633830704e23e0465c8be91d762b4c78294010452023c463900d0be2092ca7f91ff186a4a547bf8423110244aca718be923d20c1c1388f81197210846338b1f17fa230c6548fcb188a3ecc5b18f05239e51c42f88fb32ac25b047c3547194c23be495c92312c9e4194a9e942f1aa2511481996c928e255847f08f86a803473c59b940114c25d8cb848ef9209a4c4e95c923124f24c2e83295972615500646187a31f6655847ae901b28014e6699385fd299655dc93d939928324c4ca48802d258e)) (q (ReplayFast.packedGroup 6 0x406c1368f3d256643bc8449519202d590639487af2c823d2ca4a4fbd81263caaa56c26929594bde4618f3d25ee405a996c8c30f464cb4b30927aa95b52b480d88c3118a1ca4aca564bac964fc2996c8c30f4611bc7d9881d20b655dca5c914f265a3ef2a9cc08f10ca4e14b8d8fd12a7222faa56c26929593cee4618fb32e0e3cec73454ad9172023c46294ad2642230c9c59332a64322ec7e8971b27094cce46383a92666403445c94ad00e6088c990840d1186023c462872910ca529446188c50e5221942f893050cfa1e4c24f97752f42189430f86230c363ce4b9d8ec91c7249eaa52d4a50cfa55843c9849f1dae49dc99385fd29963d5ca4f8da72aee38cc05c80b71cba46646b99534a4ef3b5c462849f0cfa231c19388652eea49dcace8e7720420db46c75333917252b40478223083a4a2c9998f3302b609b405a9566a95b231445c808f295a22ec78988bf0be21ca49a388b9295a22ec99088c5118e54bcb8d9384aa5f0c9c45d81470e524254a9796f0a95b52b44628e5f117d52b6a569321201a22fc2f888c510ca4b5c461872911025c2cb4787d7103a231c1d483270be2231439488650cfa1e4c24f952f1e2e5674a6483672f7552b645f85f1118a2194806970711861ca4a5688470cfa1e4cbba93c5221a4b4c9529274a95b5c1c46194ad11894c8646188b9011e23149908eef22a22d8c8068ae714c24c8cbd488b9118a023c46193211dde2c7c95c964f24623cec85c8cb91866319c86993591ad25c6c44888971fa22b4cb6697d91dc25cc48e08ae72d9a230c3708f3b274e1e7440e88c510ca4c1424f95811c8e1d84a348b372c6655949ed95a1206d47068e0977928914706654942f118e2ff4461965923825114ada92c31992332ca13880f073647c49a28be92c0d454645d93852e363f42a34d46922a14d66461807304461b8479d887f274e2074432841d25165c1c0d49359299639a4bd68e71092e4384a6e93571c56231c8c882412e020ea489183d524ca3b1479695d3094e3b1a777c6e11e7621fc9d3881d117e17c48a884b31d8e3bbc7308f2ca643230c45c808f26425c6cb6a8fd111764e2c7668b37118a22e446193212daa4bd4622900d14c25ea4573932316c62c7c95c92311866593cb8d808f1fa22b4cb6688bb21a65f647708fc71972319c4638ca917d2569cac493829d9b231445c88c326425b5497a971b011e3f4445d872910ca17c4b858ecd0cfa55849318f36a5eb5c6c0478fd1117601cc111900d103a219494581a90812211c41f884926b25eb493292f51fb23b1494c8e6d25561274b7e9108adab4c8444b88912e364034461881d1172023c462872910ca22fc2f885631bca2204b6a93472e16231c3de83a9271e231445f85f10e525b549a388c707522194b85918f201a158c461881d260a54bc769867d2ac2127c7d28f371fc25cec736846729c218649f4538f91765a4c105802b028e3cac9c79771222e39c4b798e6929325644aae56d59172023c78988bb201a230c40e88bf11024c8442396d51bca17c4b8d88b9011e231439488652d365754463832f075254bc769867d221a127ca708e6d254a5ceaaeac81d2baa5ebc233935924f64fa473295f8a643230c45c808f118a1ca49c288bb1f664c841118e9b117223149c288bb11865c1ca564e9ba3da4c9c2fe8f572aee540645c808f2f6a02bca8054ada78a52b2990c8c5118622fc99092a929594e1604793850be23c4c8f65385917e553c11191ed264e4cba7fcc5c90b8e195c7fc93851d354dc645c869509d221b4461921726e25e44b768e270cb2195491e8e0f0c19534e45c869509d21074a6988c3230a11bc9fe5729a9a65ca2ad5cb37117e2b9c45d8ad32c3a5b34ad54fe7966e2c7c93c52259ff211bc9128fe6a30b230c45c846f0f46406cb3c94190dae405a789c41d1e2553e68c894f8adc71074b719184ac9b30d47e58c452596589c62494272c9a5aec8cf8f8d219633348fb8fe92abd46be9ab8fdead374b5c45f56ed91721e8cb764ec39d865a6a955c5f110ca4b5ab16cc452c5a4aacada9445206646bc6199628aa7354e4aa5926eac4331147e59620af3b0c9cbce92c91c3e4b9a91fd4cb247d46ee0ad815923755876bd48ae711762b4c86996cd2c39403680684212c7e22fca7f8153012e5abcaa481a724055c9e80d827104da5c9c959932ea92b485ca4a500da01a496446287292c7e22fc0a982691186544c21191ed0bf617f4abb9727265650c48f685fd118617ecabb87a32cc25252a18c8b900e650c2a89d63f117e53fca894d698e5247b479d8d68ab6b50bc6a8563fac7e40347c1563f84de40342f89259118a58fc21191ecae4f023ca419727117158fe0a988c7201a496446288652a9653fc84a826d2c7e403492c88c504d256d4047917f117156d68069259118a21942f892d7118e47b444b889102a6552c84a90a9203609a44618ca9163e53fcada8ad3263a22e43d1905720d156d6a7f81532b6a42fc8069259118a2194aa59513166a46ac84a83c7277632e486d826917fa319c2f88c3316c63c148e794c72c9e356c8bf88b914c208a495b8ef92ec6083c94e92792cae56dca938ee12e6250bcb088d51288a4704b138be9259558fe0a988bb2c7e5a4c105817b203e3da2b08c8b92c223f74188937ea2ff2194b8587bd22fe) (q (ReplayFast.packedGroup 6 0x22e47b2946126ae4094b2396631185591e8f488bea8c354e47b2886316c640345738ad314c25b3445c826d04e252b4a30964728c23d94a9c88bb2cc6230ab23c8bf2b56591ca4090c10e665cca860cb1f17fa403445d90d315ce2b4c78297731e1e58dcb2796e7117e088c138826d25662cdcbe691d31186319c86091e900e63caca878cb928ee30d45f49596a04b52b413691baa8ef20743d788bf11761544431872928ee409490b94dd24ca4424a65927b2cea11b4816905b26a24fd47365461aa7222ec7b2855110c6298445c826d04e2230ca568b63201a1074778928b28c23f7c9f894bb117e522ca5a929d211256dc92d87332d7a1e748bd93c1243a38443db9095240249eca1f525ba01a2b9c56996cd1176434c7829773163e5f645fe8f0f2c6e593cb738b352c6622fc85f956524b65f348e9962f238a107413682711de252ec2a89461296a37dc1838c6720660a5ca228efd23964564b3b88bea2b3456465393cf17d25932a1fd0a9287d3d965b19539117209b4a568f6526ae3b84b2c805f060e17c4a93873311064ddc42a5527a3d2549ab2cd1e9117d3d96be68b63201a54e445d90d315ce2b4c78297731e1e2984b6696372c9e474c45c826d04e2406c46194ad1eca596420d8ff52cb23d94a568b632a72406c461966703c63b2c45d901b1186549c9b48f2b1ce642bca8056679eca52b45b19539117209b4138901b1186591c76595269feb22fcb238ecb04122b4c78297731e1e2984b6696372c9e22e445f822304e209b495988c71d0e32a480d936900e6503c795950f19723fd461a87292a013b8613691baaa4f403445d90d315ce2b4c78297731e1e2984b6696372c9e42fc59a961d2a4e17c4be691d3188a3f2c7868ee10be247b2770cc351dc22c7cb33914cac8f4accb2356599eca52b4be68b63201a54e445d90d315ce2b4c78297731e1e2984b6696372c9e474c45c826d04e2406c5fe88c328c25cac45f8b35217e5874a9396e7163e58ccab2925b2c5e4714765914d9952319ca1788c7206651148a696212cb247b461a4f65a95a231ca9c88bb117209b4138892d118610741978ef11eca5cac84a95691b6a422445f8dd320273bc4743900d20264574a8593e91d220c44912553984d254e4ac98c35295a2d8c801808f0126520c0f593231186023c45c87a32e365584a3d8e732036525a991c3af005640345738a5f26465ea446188b90f4641ecb8d901b1e561e0cb498b1f118e329c95c923110c657347dd84ff2c26543aae6d17b1172319c65c95cd201622fc59b9279261555367d98f5d29d9400ea9c907b200652b48068f83117e47a4461881d028e0ebc015820b203609c41368f2b256639ccaa6932f1172422423787a32cf25064a5c86d7261a405c97b9519222d400e46190030f46403423788c7028e0ebc015820b295a2074138826d2cf21b5c92692b323d24cbc795975d21125804b49524d903a22fc2f8869d2499400ea5688c32a72106420d971b2b2622e480188b904e209b49118b63201a2b9c53093232f5252b4a9c839f163e4ae4b27923104e2230c183820b005622e4b8a88c717fa41ecb8d9593186a051c1d78c67117e2cd485f85f11bca220493c95272dce3b84a5b9089265e412c6d591172d263caca91805f1afa35c4a885003875e231c1259003064e0c1c105802b2e2a051c80d827104da502c7398d55218a5ddcb49810324660fdc86481751aea4f5c05d956105623d74bda912ca81709c418397151e56017c05d80d92a465442911d2b32a99412e463824b1f66412c79590c5244655847ae504b9ce2412aa9cc269028e0ebc015820b201a230ca9c808f0126520c04a88b908de1e8ca05901b28ba425485492eb248238fcade8f4b117d502e4619539011e22e43d1900d012a520c0a3802b0416502ca9c808f1172520cae697a2a8173d2c45f55bd91721a7480b85571ee656f42e14f4b918622e4237901b04da59e495986d721de3d2c84492f7205d54e6a9c97a29f773eec2828503281657dca0357a384d2231c0a383af0056082c80688c3103a5e8c23787a3203650648a78e3f1fa2023ca418fbd2d26040c0ba8271118611bc8728f4b117d3f46461900d2f4611bc40e87a30056406c8a794191c7e051c1d7820b1fa24bcc8439089249b22fc4408563249a43947e09116af475f345b18147201a2b9c530932311725ea4bd1964f23a6023c7e888bf217e2cd4ae4822d2112421c78992b1295a0c1c105802b2e2a231c461881d17fa3a1c1258ca92b2630d41d78c67163e49e4a9396e71dc252dc1938f9720065e7484a94f32e6250bc5f492cb1b3e589ca73955928da5ddca228f2b2d8e39c4b10970b11861f743eb96a3249552de45f8bfd1952231c65c88810ac649348b494b72b6e367c5f492caab2709a446195930e52406caca55cd918620743d7869d110257348c255399e263f447c188beab27230c45c95932e36023c78995392e4e4dd445f55939172023c78995391fa23e0c45f572784465c9aa9cc02b295a0c1c46395392b261ca4461901b2b2954e645c95392e364e12a9cc8c7117254e446194ad011e127cb71900d049621940a3881d2b923f448439089117e552c84a901b2de24feca518ead25ae4e144488897117e190c31e88c327d2119c73695910dae45043cd8ffb1f3245527a5c8c3103a) (ReplayFast.packedGroup 6 0x2d8c45f8fe7035255f446194b3011e22e4237881d29723c3c45f81a90126025480e841d0f46520ca9c88bb295a1ccc43f922d0dc257eca6595cf28ba4e9c463557d852e1024abe83e919720fc4136938d1e8e4254844821b044a0ef41ba92391d1e0b52787c8c32966023c45c900d2a7222ec87297cd16c64034a9c88bb21a62b9c5698f052ee63c3ca59808f14be5b34b1b964f23a6230c45c87a308de520c5fe94ad18ce22fc7f395ab2dce5bbcacd88c7194e2074a5c900b0f5e2fa4965964111864034a59808f117211bc40e94b916c652b4a9c88bb15ce2b4c78290d32ee6297cb668fe72dde566cb8d88c710c622fc47c8095290609b49c692b321de561c46188b90f464c9c2fd85fd21de49ecabb90892081561e84495871ee5590665c96412c5a22446088c13274659ac38e9561247e40a2b8dc8bf2f9a40348698ae71e1e58dcb2791d3011e22e4461971b1f662074b20935d1971566e45f94b3011e403404995391176566c7d988b9203609b4b3093572112592aacdc8bf2966023c45c9539117652b4b8d89152b355176049809528ba023c45c9483118609b49c6901f25664fc484a8e73211242a487484b10eba38a2b77d4b3011e5bbc45c557d917e56e4463900b2f9a40345738ad31e0a22ec86997732afa593c8e98ca71f9631145fe8c6714be56acb7390b117d250bc8e8900d15ce297cb6688b9117e56e44638863194e2cdcab988c31e0a434cbb98c67163e5b0ca2295792d76467cbd590cb199a4afcb1094c51bb230d2b20c8c72016329c4618c672c824c2a9aec8c308de231c431935d29721bf4a65954cae1301ccb8453a7ae0e4e9a9c6d1e904da4d5a8ddc26d23754e9e45c88c30f3a4e9c3d7938d10fe1b8440e8e891e764c344488ec3276d52cea9c8ad3117652b45b1827104da52ccb8d8def11722984ad48ef5268246bc77a88c72b5237bc45c94b32e3609b4138892d118654e445d94ad04125f64778832f2ad23b8484a8dd327e2422480957d99dea32a463394ad26823f2c5b1900d2a7222ec8698ae715a63c14bb98f0f1bde2984b6696372c9e5f348e98c45163e5f64786942f17fa5b9cad485f1217e22e4a5989832e3609b4138901b11865c9495981df166a58ccab2962f2b5a40cca2288812d8e58846c58c3510ca214cab080af2552127c3c98f370f0e3d8ca1057259dea32a463394ad26823f2c5b1900d2a7222ec8698ae715a63c14bb98f0f1bde2984b6696372c9e5f348e98c452fb23c34a178bfd2dce56a42f890bf117252ccb8d826d04e25c949ab972b27e22cd484496332aca58bcad69033288a22042b192ed2d8e45a4adb962125422fa4b0351afa35e4acc7788c67201a2b9cb6690d31e0a5dcc58f97d917fa42fc59a96332aca58bc78796372c9e5b9cad69033288a32a47e597cd23a63114786942f0be25b1cb108d8b254230d443292d71da656dc5f49606a35f5c948d75341ab5217c4a59898304da09c446194ad11064d04778977126ae39c46c193ef10a55dc65b194ad29665c6c4c18def201a2b9ca9c8ad314c25b3445d90d31e0a5dcc78796372c9e56a477a934104e209b458f97d9217e4acc59a96332aca5dc45fe962f2dce5f348e988c32b5a4714138826d1de2220c2f8943b1ce2360c9f78852a87707846548c67285e17c4441827104da4acca1d8ef1125a2ff44618f2b1dda366c84a8f6d212e42a4a73929d2b6e2fa4b0392a12ab251146a88e611f915dc646185f111063bc444b88912ee24a247388d8327de214a944c27104da4acc80d88c31dda42548548e6125114d06ad48ef51bde22e4a59889711225c6c9a08def117252ccb8d826d04e252b4b9591e926ad4d06a569725118e09b4138901b11864d5c86893f1212a42248548e61251317c494493409deb56a413682711dea3bc47c14ef5a95a54e445d88632b5217c48068def117252cc4c1971b04da406c461972526ae3bd49f8929f21123e0c423927f08ce4fa293fd27f246e5daa944c8c3251249faad4cdef117252ccb8d826d04e252b445f972b23d24d5a6f7d5391bde09b4ad49357295a47a445f55a991864034a9c88bb21ca52ccb8d826d04e2406c8069539117652b445f92b32e5656a48f48f2b1ce6598646187a308de59849a186d725ed5bbe80d96eea96709b4a5694b3117e3b2c8f493569d97230c80d8ecb1e79566e138826d256640348f4959a9e7b5f345b1900d15ce54e45698f051176434cbb994b32afa593c8e9827104da22fc9598fe71e7a406c7b294ad23d23cac73990192b36329c996935d91864d743d1846f0f5e2074b3093430fd61f6c98695e524f6171c2c9971ca65b230c6338cb92c82402c985cc352615566e7958e7304e2406c183824b21a2566c9965019a95a52cc45f91e91e5639cc8069539117609c479e855110c6230c80d8f650f46107480c8fad28c24a2c80e90952152390c46187a308de5c1c97bd30d25ed52ce79e88c31eca54e4a5988ba9e7b3d941369539295a3cf49ab8def23d222fa79ecf651e7a230c7b2900d2a72439445d4def9186403487288baaa1f22fc11191e900e6543c7954f3da01a54e445d827104da22fc95994ad118e092c80d830723d23cac8688e732b364cb6461935d0f4611bc9968f3d2cc237bc831930d2bca00b48cc546191864394adc88be9ecb09b4a9c88bb295a)))) (q (q (ReplayFast.packedGroup 4 0x4d4480d8ff925aa4b92adcc8c52b7222fc8f48f2911863eccab08f5c9e535a4c79554f9aa723ecca7c8f28ab7322fc46291e92b720ea4a9c85f7113a53b484b91e904e2434284bd09722f6040c795517ba2f623147e58c35188a5f3480688bb15a63c14bd38ae7163e3a84be5953929b22984b6690d3166e587490991d320ca22fc45c82230ce20c1c44e95b90bee53b49bb806128b632a490c91e91d0e092ca068cb9075250445fe8c67212e36bca95952917d209c4a9e826d1e565b249598d99206641cc88294450816072ca0795b4a81b45eca9c88bf0bee2274193940d0e5247b4b3284df2e5222fc0d4840d0bee2274a6c9249117256649c883792a763caaa06c8bf118a5034a9c94d92a1e22e2a06d40d11755ca645d954f2e5222e28bdd539113a137c8bd540d918a47a41368271281944e645f979323d209b489c4f31883a06a47989539117655cc33885f7113a218c6c09709248e18948c584f109de1cec8425709aa7222ecab988630ce25364b844f319e62231ab84c8b9044606a419d841d011e0a5cb8491bb293e41f46c090952f1a072cbcf518b8ce217dc44e918b248d54e613495391176403446194b3011e22e487294b301260254787901d083a230c04788b90f46403423788f929062b9ca9c8ad31e0a22ec8699773295a) (ReplayFast.packedGroup 3 0x56e446385510ce215dc43185f7113a4d8c3d788c32f262074a2d81a91e62499488494372cea4d446c053b1918a1ca48f693b11cc6137c76a88770f1a1e449a488c70ce215449be91030e8618329a4c8bb041600ac1d7954f205e4d24a6991911e3e4dc2876c88111862274876939d2e0e41b26d5d539113a5f3c45d802b118a023c10581471b565a4ca0555b9917e54e42fb889d2b721ca48f69665065e5ca4adc87292a72227446185f709be3b543c8878d117e47b420481a9281a5e4c40e924926fa422434b92651fda230ca9c9411201a2074a9c85770bee22748f681a908125e4c43284df24924224932943720a2)) (q (ReplayFast.packedGroup 2 0x4d8c7ce87af11865e4c40e91e928b6137ca6c82232a9e3fdc960873d1eba48f4abb8e6f08da3a6495691390a02381c6f09265221259d49a896eaa9b354e426f802b04164034461881d11721a54a6c846f205e54648c2545bab72231ca9c8f9d118622eca2d95611eb9516e45f900d2a7222eca6c88b90446) (q (ReplayFast.packedGroup 1 0x22ec1d794f921da231cb498dab23da5c1c7958e711be956e680688c3103a54e42fb889d117e56e446388630f5e4ec4adc88c710c654e42fb88bf113a) (ReplayFast.packedGroup 0 0x22f4a9c97d7231954e68c6826f04d254e42fb889d201a230cadc97cf2072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8048008001000000080002000000000000800008028000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8048008001000000080002000000000000800008028000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8048008001000000080002000000000000800008028000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 75, 77, 87, 107, 157, 175, 204, 219, 231, 234, 243] 0x8048008001000000080002000000000000800008028000010000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
