import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xee1a433863) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf05d9256)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xb6565234)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x122e3e272)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e61dc39863) (leaf 0x2bf))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x10a60d264)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd5da4346)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1418d2)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x19222424809)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x152874))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xfedf625e)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc6d8623e)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x132e5e27c)) (leaf 0x1ba36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x17e2ec4f89b)) (leaf 0xee19c2b837)) (.fork (.fork (leaf 0xd216424809) (leaf 0x114621440)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xe35bf24e)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x149e8c288)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 1 6 (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 32 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 25 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 10 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 6 4 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 37 3 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 59 [51, 43, 27] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 28 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 14 5 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 43 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x72064)) (.fork (leaf 0xe21a433865) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xf85e925a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xbf57723a)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12a64d276)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xea1cc2a853)) (leaf 0xf21d42a835)) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1348b8)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xdcdb2362)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x142e7e4fa)) (leaf 0x1e23b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x14227c1081f)) (.fork (leaf 0xe21bc35867) (leaf 0x185703604))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x103e00260)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xce595242)) (leaf 0x13e26c4781f)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x137e6827e)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c668cb)) (leaf 0x13224444809)) (.fork (.fork (leaf 0xda1442680d) (leaf 0x11ae2e26e)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x1298a2)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1488e0)) (leaf 0x1f23dc798b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(inc h 20 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 4 3 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 34 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,(up h 58 [60, 42, 26] (by decide))⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 12 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 23 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 8 5 (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 30 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x85)) (.fork (leaf 0xee1bc33827) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xf45e1258)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xba56d236)) (leaf 0x13625449883)) (.fork (.fork (leaf 0xb615429813) (leaf 0x126645274)) (leaf 0x1e635469853)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xee19c2b847)) (leaf 0x3c83d0760e81cc31052)) (.fork (.fork (leaf 0xaa13422843) (leaf 0x10ce12422)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xd9dac248)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x140e7a284)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xba1540e815)) (.fork (leaf 0xe21b43582d) (leaf 0x154878))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1308b0)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xca58d240)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x134e624c2)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1021fc2f83f)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11762726c)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xe65c5250)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xd619431843) (leaf 0x15069928c)) (leaf 0x1fa3d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 19 4 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 2 7 (by decide))⟩,(up h 73 [74, 77, 65] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 33 6 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,(low h 57 [58, 59, 61, 49, 41, 121] (by decide))⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 26 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 11 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 41 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 7 4 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 37 7 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 63 [64, 47, 31] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 29 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 15 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 45 6 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xf21a433829) (leaf 0x150870))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xfbdf025c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xc357f23c)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x13d84a)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023e440879)) (leaf 0xf21dc33857)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x111e1c268)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xe05b924c)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x146685286)) (leaf 0x1fe3bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x620bc1682b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x106e06262)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xd259d338)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x13a66d4d8)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xb255d2b8)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11ee36270)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xecdd2254)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x15b6af292)) (leaf 0x2023e47a8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 5 4 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 59 [60, 51, 43] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 27 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 13 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 24 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 9 6 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 0 5 (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 31 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 48 7 (by decide))⟩,(up h 124 [122, 128, 92] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023f478881)) (.fork (leaf 0xde1a433827) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xf25dd256)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb8569236)) (leaf 0x19e2bc4780f)) (.fork (.fork (leaf 0xae15429813) (leaf 0x124e42274)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xda19426845)) (leaf 0x3c83d0760e618829032)) (.fork (.fork (leaf 0xc614c21803) (leaf 0x133836)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xd7da8248)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13e675282)) (leaf 0x1ca38c62865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x153876))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xffdf825e)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xc8589310)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x133e604be)) (leaf 0x1be36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1622bc568ab)) (leaf 0x1021e42c839)) (.fork (.fork (leaf 0xd613425843) (leaf 0x115623444)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xe45c1380)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x14d693524)) (leaf 0x1f23d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 18 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 2 3 (by decide))⟩,(up h 71 [87, 103, 7] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 33 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,(low h 57 [59, 61, 49, 41, 25, 121] (by decide))⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 11 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 40 5 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 22 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 6 7 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 37 5 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 60 [64, 44, 28] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 28 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 14 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x610a212422843084)) (.fork (leaf 0x1d21a433865) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x12e8ac)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xc157b2f4)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x12c651278)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xda1ac32863)) (leaf 0xea1942a835)) (.fork (.fork (leaf 0xce13c23843) (leaf 0x110e1a268)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xdf5b724c)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x145683286)) (leaf 0x1da3946686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xea1941a825)) (.fork (leaf 0xde1ac3384f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x105603262)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x122894)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x140850)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea3cc728e3)) (leaf 0x13623445883)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x138840)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xeadce252)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x149862)) (leaf 0x3ec3f87c0f71cc3585b076))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 4 7 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 35 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,(up h 58 [50, 42, 26] (by decide))⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 27 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 13 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 24 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 69 [70, 65, 77] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 16 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x5702e)) (.fork (leaf 0x398370680ce18823026) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x12d82a)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xbd5732e4)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x128649276)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xde1ac2784b)) (leaf 0xea1cc32835)) (.fork (.fork (leaf 0xca15424845) (leaf 0x10de14426)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xdbdb035e)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x141e7c4f6)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1da1b435865) (leaf 0x15587a))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x102dfe260)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x121812)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x136e6627e)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba354668c5)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x118e2a26c)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xe75c738c)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x15369f28e)) (leaf 0x1ea3cc72875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 3 6 (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 34 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 58 [57, 50, 26] (by decide))⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 26 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 41 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 23 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 29 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x18620c21803)) (.fork (leaf 0x1d21a432829) (leaf 0x151872))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xfcdf23e2)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xc4d82302)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x13065927a)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3345688d)) (leaf 0xee1cc33837)) (.fork (.fork (leaf 0xa212422809) (leaf 0x11361f26a)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x12789e)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x148689288)) (leaf 0x1e634c59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1622b41882d)) (.fork (leaf 0x1de1bc3384f) (leaf 0x2b7))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x10960b264)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd45a1246)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x13b66f4dc)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xb4561234)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xe214427849) (leaf 0x1398c2)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xee5d53a8)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x15e6b5294)) (leaf 0x1fe3ec798db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 21 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 5 7 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 59 [57, 51, 27] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 28 3 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 43 4 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 10 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(inc h 1 2 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 49 6 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2023fc78881)) (.fork (leaf 0xee1bc34867) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf15db256)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x11b806)) (leaf 0x19e2bc4788b)) (.fork (.fork (leaf 0xae15429843) (leaf 0x13a844)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x20230440841)) (leaf 0x1e61dc39833)) (.fork (.fork (leaf 0xa611421803) (leaf 0x10ae0e264)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x124818)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x13de74282)) (leaf 0x1d2394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0xba1340e80d)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xff5f725e)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xc758730c)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13365f4bc)) (leaf 0x1ba36c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da394568a5)) (leaf 0x1ee1dc33837)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x114e22442)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xe3dc037e)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x14c691520)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 18 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 71 [69, 87, 103] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,(up h 57 [59, 25, 121] (by decide))⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 25 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 40 4 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 37 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 59 [51, 27, 123] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 28 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 44 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x79072)) (.fork (leaf 0xd219c32849) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xf95eb25a)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xc05792f0)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13c8c8)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x20238440861)) (leaf 0xfa1d432835)) (.fork (.fork (leaf 0xce15c24847) (leaf 0x110619268)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x12689c)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x144e82286)) (leaf 0x1fa3b4728ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xda19416825)) (.fork (leaf 0xe21bc3582f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x131832)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xcf597242)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x13866927e)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee3cc6b8d3)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11be3026e)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0xe9dcc252)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1576a7290)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 20 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(prev h 4 5 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 58 [62, 50, 26] (by decide))⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 27 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 8 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 30 6 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(inc h 16 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 47 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x87)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xf55e3258)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xbc5712e0)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0xe615429843) (leaf 0x13b846)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xda1ac2684b)) (leaf 0xf21d439835)) (.fork (.fork (leaf 0xaa13424845) (leaf 0x10d613424)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xdb5af24a)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x14167b4f4)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xea1541a815)) (.fork (leaf 0xda1ac3284d) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1025fd260)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xcb58f240)) (leaf 0x3343684f09c1362484501a)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x13f8ce)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ee3cc5b8b3)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x117e2826c)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xe6dc6250)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x14785e)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 19 6 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(prev h 3 4 (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,(up h 58 [57, 60, 26] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 26 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 12 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 41 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 23 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 7 6 (by decide))⟩,(low h 77 [78, 79, 73, 69, 109, 13] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 29 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 15 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x12620c09803)) (.fork (leaf 0x1d21a433829) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xfc5f13e0)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xc3d802fe)) (leaf 0x111197)) (.fork (.fork (leaf 0xb215422815) (leaf 0x12f65727a)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023fc4087f)) (leaf 0xfe1dc39867)) (.fork (.fork (leaf 0xb212423809) (leaf 0x13583a)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xe0dba24c)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x144858)) (leaf 0x1ee3cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x7e0ec1782b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x2b3))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1328b4)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x123816)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x13ae6e4da)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xb355f2bc)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11fe38270)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xeddd4254)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14a8e4)) (leaf 0x1fa3ec798bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 10 1 2 (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 36 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 59 [57, 63, 51] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 13 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(prev h 0 7 (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 31 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023c460881)) (.fork (leaf 0xd219c23827) (leaf 0x14c868))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x12c8a8)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xb956b236)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0xb615429843) (leaf 0x125643484)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xbe15c27847)) (leaf 0x3c83d0760e81cc29032)) (.fork (.fork (leaf 0xaa12422843) (leaf 0x10c611266)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0xd8daa248)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13f677282)) (leaf 0x1ea39462865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xde13c1780f)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1005f93f0)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x120890)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1346614c0)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x17e2ec578ab)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1368bc)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1288a0)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xce19431823) (leaf 0x1468dc)) (leaf 0x1f23d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 2 5 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 33 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,(low h 57 [58, 59, 61, 41, 25, 121] (by decide))⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 26 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(inc h 11 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 40 7 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 22 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 37 6 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x640a813024043084)) (.fork (leaf 0xe21a433829) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xfb5ef25c)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x11e88c)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12d653278)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xee1cc33863)) (leaf 0x1ea1d432835)) (.fork (.fork (leaf 0xce15c27847) (leaf 0x11161b268)) (leaf 0x3883906a0c818a30842044))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xdfdb824c)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x145e84286)) (leaf 0x1da3345686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xde19c17827)) (.fork (leaf 0x1de1bc35867) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x105e04406)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xd159b244)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x139e6c280)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xb155b2b4)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11de34270)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x12a824)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x15a6ad292)) (leaf 0x1161f7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 35 6 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 58 [50, 26, 122] (by decide))⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 27 6 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 13 5 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 24 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 9 4 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 39 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 0 3 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 31 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 48 5 (by decide))⟩,(bitC h 58 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x5d03a)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xf75e725a)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11d80a)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12964b276)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xb215c2a853)) (leaf 0x1ea1d439835)) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x10e615428)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xdc5b1360)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x14267d4f8)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0xee15c1b817)) (.fork (leaf 0xda1ac2682d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1035ff260)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xcd593242)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13766727e)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be35c678c7)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1378be)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xe7dc838e)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1546a128e)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 20 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 34 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 58 [57, 26, 122] (by decide))⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 26 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 23 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 8 3 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1322240c809)) (.fork (leaf 0xda1ac3184b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x12f8ae)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x11f88e)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xba15422815) (leaf 0x13165b27a)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee35c5b897)) (leaf 0xfe1dc33857)) (.fork (.fork (leaf 0xd212422809) (leaf 0x113e2043e)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xe2dbe24e)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x14968b288)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x720dc1a833)) (.fork (leaf 0x1e61dc3a873) (leaf 0x2bb))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x109e0c264)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xd55a3246)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x13be704de)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xb5563234)) (leaf 0x19a2b44680d)) (.fork (.fork (leaf 0xc214427811) (leaf 0x121e3c272)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12b826)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x15eeb6294)) (leaf 0x110a1f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 36 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 59 [63, 51, 43] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 28 4 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 14 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 43 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 10 5 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 39 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 1 4 (by decide))⟩,(up h 70 [86, 102, 6] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 32 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 49 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xd219c31847) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf0dda256)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb6d66234)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x12363f272)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e61dc39853) (leaf 0x63e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x10a60d418)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xd65a5348)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13d673282)) (leaf 0x1e639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xfedf63ea)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xc758723e)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13365f27c)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f636c5d89b)) (leaf 0x1ee1dc33857)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x114e2226a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xe35bf37c)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x149e8c516)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 1 7 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(finish h)⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 25 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 10 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 40 3 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 22 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 6 5 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 37 4 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 59 [51, 43, 123] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 28 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 14 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 43 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x7506a)) (.fork (leaf 0xf21a433865) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xf8dea25a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xbfd782ee)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x13c848)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xbe16c2b853)) (leaf 0xfa1d432855)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10fe18268)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xdd5b324a)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1438d6)) (leaf 0x1fa3b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x7a0d416825)) (.fork (leaf 0xe21bc3584f) (leaf 0x15687c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x103e003fe)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xced96242)) (leaf 0x17e27c4d81f)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x137e684ce)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc6a8d3)) (leaf 0x19224444809)) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x11b62f26e)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xe95cb252)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x156ea6290)) (leaf 0x1fe3dc798b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(inc h 20 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 4 4 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,(up h 58 [62, 50, 42] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 27 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 12 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 23 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 8 6 (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 30 5 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(inc h 16 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 47 5 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x7)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xf4de2258)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xbbd702de)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x126e46274)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xba16c2684b)) (leaf 0x1e83b0740e618829032)) (.fork (.fork (leaf 0xca15422843) (leaf 0x10d613266)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x12581a)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x14167b284)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x13a2540e815)) (.fork (leaf 0xfa1b435865) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x101dfc260)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xcad8e240)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x13f84e)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x17e2ec5b8b3)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11762744c)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xe65c5388)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xd619431823) (leaf 0x150e9a28c)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 19 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 3 3 (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 33 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,(low h 57 [58, 59, 61, 49, 41, 25] (by decide))⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 26 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 41 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 23 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 7 5 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 29 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 15 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 45 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x11620c05803)) (.fork (leaf 0x1d21a433849) (leaf 0x1508f0))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xfbdf03de)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xc357f2fc)) (leaf 0x32c3584f09812e24843016)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x13d8ca)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023f44087d)) (leaf 0xf21dc33837)) (.fork (.fork (leaf 0xa212423809) (leaf 0x111e1c436)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xe05b9370)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x146685508)) (leaf 0x1de33c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0xda1ac1682b)) (.fork (leaf 0xde1ac2782f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x107607262)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xd2d9e33a)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x13ae6e280)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xb2d5e2ba)) (leaf 0x19a2344580d)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11f637270)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xed5d3254)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14a864)) (leaf 0x1fa3ec798db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 5 4 (by decide))⟩,(low h 75 [76, 73, 79, 67, 107, 11] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 59 [60, 51, 27] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 27 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 13 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 24 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(prev h 9 7 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 0 6 (by decide))⟩,(up h 70 [69, 102, 6] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 31 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023e478881)) (.fork (leaf 0xee1a433827) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x12c828)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xb8d6a236)) (leaf 0x16224446889)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x125643274)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xea1942a845)) (leaf 0x3c83d0740e618829032)) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1338b6)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xd85a9248)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13ee76282)) (leaf 0x1ea3b4728a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1538f6))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xffdf83ee)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x120810)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13466127c)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x17a2ec568ab)) (leaf 0x102a03)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x13683c)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x128820)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xce19431843) (leaf 0x14685c)) (leaf 0x1f23d4798d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 33 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,(low h 57 [58, 61, 49, 41, 25, 121] (by decide))⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(inc h 11 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 40 6 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 37 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(conC h 0 (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x2402803004003004)) (.fork (leaf 0xe21a433849) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xfadee25c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x11e80c)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xba15429845) (leaf 0x12ce52278)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xde1ac33863)) (leaf 0x1ea1d432855)) (.fork (.fork (leaf 0xce15c23843) (leaf 0x110e1a432)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xdf5b736c)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x145683504)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x7e0dc17827)) (.fork (leaf 0xde1ac3382f) (leaf 0x15787e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x105e04262)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xd0d9a244)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1408d0)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xb0d5a2b2)) (leaf 0x15623445883)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1388c0)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xeb5cf252)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1498e2)) (leaf 0x112a23))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 35 5 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,(up h 58 [50, 42, 122] (by decide))⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 27 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 13 4 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 24 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 9 3 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 0 2 (by decide))⟩,(up h 69 [70, 65, 85] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 16 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 48 1 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x5b036)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x12d8aa)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xbdd742e6)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x128e4a276)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233c2884f)) (leaf 0xea1cc2a835)) (.fork (.fork (leaf 0xca15426845) (leaf 0x10e615266)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xdc5b124a)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x14267d284)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x13e25c0f817)) (.fork (leaf 0xfa1b43582d) (leaf 0x1558fa))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x102dfe3fa)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x121892)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x136e664ca)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da394668c5)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0xd616c25843) (leaf 0x13783e)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xe7dc8250)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x153ea028e)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 3 7 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 34 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 58 [57, 42, 26] (by decide))⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 26 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 23 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x12222408809)) (.fork (leaf 0xde1b43584b) (leaf 0x1518f2))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x12f82e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x11f80e)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xea1742a845) (leaf 0x130e5a27a)) (leaf 0x1be3746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1de33c5788f)) (leaf 0xee1cc2b837)) (.fork (.fork (leaf 0xb212422809) (leaf 0x113e2026a)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xe25bd24e)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x148e8a288)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x2b9))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x10960b414)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd4da2246)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x13be70280)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb4d62234)) (leaf 0x19a2744680d)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12163b272)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xeedd63aa)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x15e6b5568)) (leaf 0x1f63cc6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 36 6 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 59 [57, 43, 27] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 28 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 14 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 43 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 25 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 10 4 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 39 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 1 3 (by decide))⟩,(up h 70 [78, 102, 6] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 32 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 49 6 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x2023fc60881)) (.fork (leaf 0xde1a433847) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xf1ddc256)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xb7d68236)) (leaf 0x19e2bc4f88f)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x13a8c4)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xba15426845)) (leaf 0x1e61cc31833)) (.fork (.fork (leaf 0xc611421803) (leaf 0x10ae0e41a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x124898)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x13de744e6)) (leaf 0x1da39471865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x13a2340e80d)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xff5f73ec)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xc7d8830e)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x133e6027c)) (leaf 0x1be36c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x17e2dc578a7)) (leaf 0x1ee1dc2b837)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11562326a)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xe45c124e)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x14ce92522)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 18 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 2 2 (by decide))⟩,(up h 71 [79, 87, 103] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,(up h 57 [49, 25, 121] (by decide))⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 25 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 40 4 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 22 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 6 6 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 37 5 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 59 [43, 27, 123] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 28 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 14 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 44 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2102202402803004)) (.fork (leaf 0xd219c32829) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x12e82c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xc0d7a2f2)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12be50278)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xd219c32863)) (leaf 0xfa1d42a835)) (.fork (.fork (leaf 0xae13c23843) (leaf 0x110619430)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xdedb624c)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x144e82502)) (leaf 0x1da394668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x15a29416825)) (.fork (leaf 0xfe1bc35867) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1318b2)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x122814)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1386694d0)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f63cc6d8d3)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x11c63126e)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xea5cd252)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x157ea8290)) (leaf 0x1ee3cc6b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 4 6 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 35 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 58 [62, 42, 26] (by decide))⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 27 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 13 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 30 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 16 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 47 7 (by decide))⟩,(up h 123 [121, 107, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x5602c)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xf5de4258)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xbcd722e2)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xe615429813) (leaf 0x13b8c6)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xbe16c2784b)) (leaf 0xea1cc32855)) (.fork (.fork (leaf 0xca13424845) (leaf 0x10de14266)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xdbdb024a)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x141e7c284)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x7e0dc0f817)) (.fork (leaf 0xda1ac3282d) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1025fd3f8)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xcbd9031e)) (leaf 0x11219b)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x13666527e)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f63cc5d8b3)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x11862926c)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xe75c7250)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1478de)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 19 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 3 5 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,(up h 58 [57, 50, 42] (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 26 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 41 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 23 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 7 7 (by decide))⟩,(bitC h 12 1 2 (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 38 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 29 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x14620c11803)) (.fork (leaf 0x1d21a432849) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xfcdf225c)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xc4581300)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x12fe5827a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba3344e88d)) (leaf 0xee1cc33857)) (.fork (.fork (leaf 0xd212423809) (leaf 0x1358ba)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xe0dba372)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1448d8)) (leaf 0x1f63cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xde1ac1782b)) (.fork (leaf 0xde19c2782f) (leaf 0x2b5))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x108e0a264)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x123896)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x13b66f280)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x11a804)) (leaf 0x19a2b44888d)) (.fork (.fork (leaf 0xc214427849) (leaf 0x139842)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xee5d5254)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x15deb4294)) (leaf 0x1fa3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 21 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 5 6 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 59 [57, 51, 43] (by decide))⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 13 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 70 [72, 86, 102] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 49 5 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x5)) (.fork (leaf 0xee19c31827) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xf3de0258)) (leaf 0x17a2d44a835))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xb9d6c236)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x125e44274)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xde19c27847)) (leaf 0x3c83d0760e81cc31032)) (.fork (.fork (leaf 0xca12422843) (leaf 0x10ce12266)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0xd95ab248)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1428d4)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x7a0d40e815)) (.fork (leaf 0xe21b435865) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x130830)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xc9d8c240)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x134e6227c)) (leaf 0x1b634c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x17a2ec5a8b3)) (leaf 0x1021fc3b85f)) (.fork (.fork (leaf 0xb613c25843) (leaf 0x116e2626c)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xe5dc4250)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x14fe9828c)) (leaf 0x1fa3d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 19 3 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 2 6 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 33 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,(low h 57 [58, 59, 61, 49, 25, 121] (by decide))⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 26 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(inc h 11 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 7 3 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 37 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 63 [64, 59, 47] (by decide))⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 29 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 15 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 45 5 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xf21a433849) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xfb5ef3dc)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xc2d7e23c)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x12de54278)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x2023c440871)) (leaf 0xf21dc39867)) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x11161b434)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xdfdb836e)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x145e84506)) (leaf 0x1e23bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xee19c1b827)) (.fork (leaf 0xfe1bc3584f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x106605262)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xd1d9c244)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13a66d280)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xb1d5c2b6)) (leaf 0x19a2744688b)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11e635270)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12a8a4)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xda19422825) (leaf 0x15aeae292)) (leaf 0x2023e47b8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 5 3 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 35 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 59 [60, 57, 51] (by decide))⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 27 6 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 13 5 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 24 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 9 5 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 0 4 (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 31 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 48 6 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x6704e)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xf7de825a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x11d88a)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x129e4c276)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xba16c2a853)) (leaf 0xf21d432855)) (.fork (.fork (leaf 0xae12423843) (leaf 0x134838)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xdcdb224a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x142e7e284)) (leaf 0x1e23b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1422741081d)) (.fork (leaf 0xfa1b43282d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1035ff3fc)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xcdd94242)) (leaf 0x13e26c4b81f)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1376674cc)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1a233c668cb)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0xda1742884d) (leaf 0x11a62d26e)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x129822)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x148860)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 20 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 34 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,(up h 58 [60, 50, 42] (by decide))⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 12 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 23 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 8 4 (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 30 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x15222414809)) (.fork (leaf 0xde1ac2582b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xfe5f525e)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xc658523e)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xea15422815) (leaf 0x13e84c)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x17a2ec4e89b)) (leaf 0xfe1dc33837)) (.fork (.fork (leaf 0xd214424809) (leaf 0x11462126a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xe2dbe37a)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x14968b514)) (leaf 0x3d87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1e61d439863) (leaf 0x2bd))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x109e0c416)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd5da4246)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x141852)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xb5d64234)) (leaf 0x19e2bc4888f)) (.fork (.fork (leaf 0xe214427811) (leaf 0x12263d272)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x12b8a6)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x15eeb656a)) (leaf 0x2023f47a8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 22 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 6 3 (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 59 [63, 51, 27] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 28 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 14 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 43 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 25 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 10 6 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 1 5 (by decide))⟩,(up h 71 [72, 87, 103] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 32 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 49 7 (by decide))⟩,(up h 126 [128, 122, 94] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ba2711c7a70f5a388c4104e3b9a76383271cc303070938de35487d50f2138d6119881c9c6708bc40e4e318e42182429f85169c5f1064448841a9c5b1a043284e2b8e3e3592714c6031049389e088858710413896363869f0db1388e1e384469c4320841fa83fd19ba10946b34e1f9032048c2358da89c0b0b347024e1d88d611b42e74e1b8246104a70cc7db0f79385e1b583671acd38560ca88189c271fcc3e987ab1001384641287c311ce1efa707c087048202fa706c6fb0dea35a2705c3c90925382625c84889c0f0c941938d629c0b0b246b14e0381ca039c6b34e01891237fe19183211ac537f61ea8783104137ee377881e9bf30c441868d629b730b2c6dc4df7862e0c546b14df585e20bcc6b34df398e6320a6d5cdab160537c66d58b009bdf36ac57f4ded9b562bf26f5cdab15f534866908a169bd3348450a4de79a42284a6f2cd211421378e6908a0e9b27364c5044de19b26281a6efcd93140937766c98a029bb7364c5004d979b2e27aa6eccd9713d1375e6cb89e69bab365c4f24dd39b2e278a6e8cda513b536566ca898e9b9f36544c64dcd9b2a262a6e5cd95131136866d0896e9b37366c4af4dc99b3625726cecd9d12a136466ce894e9b1b25046c68d911265371e6c6892e9b8b205435c4dc390221ab26e0c81300b936fe40780409b7b02741dc80d89b771c2438883af06f936e61c6837e9b6f20642ea88bb0ba536d62a787fb0cb136ce18e8d629b63207c23482ad05c936be2b78571106136b66b685230e16145a6d5caf71ae22be26d4c1911031361e06c8ca701bd362603e80749b2f277c6b789e09b2727f44ff8d8f9b1e163c093881a9b1f049440c4d8b93da219c4f74d999432286c6cfc14f02ba205c2ce88189a43282c6bb8a0c9b4f27344e5885f134936964c98da51b4636544e38da712fe263c4cf8da51b2a36844e38da7139226c44d989a513362634690897c9b4f26e44ba885b12ed36966d28da71b2a26446d189831b3e25cc6cd89651b32362c6c78d931b2e36246c38c8118fe23d26c3cd87120536266c489109b2f365c48d4d939b2624a26c7cd8f1271362e6c589489b3336644ab4da79326268a6d2cd951b4636844da89b7134a264c4cf898f130234864b7896710a625a26c6cd8d123a35ac48f4d8d9b1a24826cac9851aea261a6d1cda11b3e25c26d0cda11b4636546c88d8d1286251449e8931126624b44908d21123d368e6ce89529b43366c4b04d9f9b3e36746cc89549b3f366c4b14d9d929635cc4a64d9b92b235b44ad4d999b1636544a34d8b9b1e362c49b4d8f9b26363c4934d939b2e364c48c4d979b2e366463f8c7d11e536666c389009b2f36244874d959b16364449a4d8b9b1e362c4924d8f9b26363c48b4d939b26365463e8c7b11e136566c388fe9b2736244864d919b1636344914d8b9b1e362c48a4d8f9b1e364463d8c7911dd36466c388fc9b1f36244854d8d9b16244c6c68d8f18ee31d44754d8f9b0e23e26c6cd89120d362e6c58d8d18f231dc4764d8d9b0e23ea6c5c9091b13204c4824d87901e23da6c2c009116a002a6c1c0091166002a6c0c0091162002a6bfc009115e002a6bec009114a002a6bdc009110a002a6bcc0051082001a6bbc005107e001a6bac005107a001a6b9c0051076001a6b8c0011072000a6b7c001106e000a6b6c001106a000a6b5c0011066000a6b4c815102220b26b3c813101e20aa6b2c811102a20a26b1c80f1026209a6b0c00b101a00226afc00b101600226aec00b101200226adc00b100e00226acc00b100a00226abc7ff001535563f8800a9aa71fbc0054d518d8a001a6a7c6c3000d353636080069a971afc0034d498d36000a6a3c6990005351634b80029a871a540014d418d22002a69fc68f001534f62ca80069a77164c0034d398b22001a69bc577000534d62ba80029a6715cc0014d318a6e001a697c515000534b628980029a5714440014d298a1a001a693c50b000d349627580029a4713a40014d2189ce000a68fc00709ca001268ec00709c6001268dc00709c2001268cc00309be000268bc00309ba000268ac00309b60002689c00309b20002688c00309ae0002687c00309aa0002686c4d10011342e26780089a1313240044d0787860022682c3c10011340e16080049a030afc0024cff857a001267ec2bb000933ee15c800499f30adc0024cf7856a001267ac2b3000933ce158800499e30a240004cef850e0002676c285000133ae141800099d30a040004ce784fa0022672c27b0011338e09d800499c304e40024cdf826e001266ec1350009336e099800499b304c40024cd7825e001266ac12d0009334e095800499a304a40024ccf81f20002666c0f70001332e0598004999302c40024cc7815e0012662c0ad0009330e0558004998302a40024cbf814e001265ec0a5000932ee0518004997302840024cb780e6000265ac071000932ce0378004996301b40024caf80d60012656c069000932ae0338004995301940024ca780c60012652c0610009328e0158000994300a40004c9f804e000264ec0250001326e0028023000d32660028021000d325e002801f000d3256002801d000d324e002801b000d32460028019000d323e00080170005323600080150005322e00080130005322600080110005321e000800f00053216000800d0005) (q (ReplayFast.packedGroup 6 0x3ed46cd89931eae26ac4ca8dcb1e7a36646e48d911ea6371c495884712593ed66cd89a51352264c7ab4fb383723ec613382389f5f207432788cd0ca53eb640e86671d953eae0bc88169f530b4416c8d629f4f13040918f169f4b0e5c3ad83809f4709cc02880d89f43293c2ef8a509f3f0c0c70b834c9c6f38dc4104f9d903e1ddc36486f09f370f4c6b14f999b0a134a7cbcd6b0d9614142764f958892208a7a9cf53127d398e7318c469f27398c6224d9b9b36270a6cccd9912d53cf679e89789f23206c04e82731e853e3e0e28f889f1b07bc43481f29f172da417a8b6a9f1335b41888f3a9f0f2a7c3178aa09b87208c22b846d078e11226a1c821053a350c6a58dc29f0b2ed439c8bb69f071b8436f87a7007e205a7c0cd871acd3dfe2f181b51ad235e46b34f7d95ba3d6c56d4f7b955a2abc54f8aa11526220c5454f7996d21bf45b54f77813e026c7bac61f10353dce340864c9ee3153c3264f6f8cc2193a7b6c82307b63dae2358f5e9ed3106c44884189e5f38347978d689ecf066440c4f658242047c40d867b10313d8e18183829ec30e0c449837c9ebf112444a84409c1338244124f5d8186211405f4f5b9eb609e434288189eb709c440e4f59903a09147524d8d83b607646b14e759cea20926d2c14d1d49374640b8e27049a05e26e7c2eb103d3c5e23b8f169b2b35ac2764e27821e389c40b4d978e161c1c6b24d9381ba21640714d2186d20d944174d8b96d20c045b54f559eaa362c6908d931bb227ec6cb8d951326373c4cd8dd11b4e26b26cacdd11b4e36544d889c51b4a27726c5cf4714493d5651c8a371eaa289c6c58a289eab37644fb8de11bd236767a38a229bb337646ce8d9b138a3d546ca89b29b3b27646cd89c11372275c4e688611395366e7aa89af13263d5e6e689969eab37346e7899c9b9b37347aa8f571b3636747a98d8c9eaf36644b64f559e7a25ea7a9c93b1d9e24f27a8cae91af62baa7a7cb231af22c927a6cb311e9a2cc416b8b329e9b207c3668b329e972f5c1de8bd49b4336844108c230f5230826d0cc211db6308a731ce6318863c3c6204e639cc620827a4cc631b0631926d1cc6b1b0a31b26cacdcf1342365479e8da312fd373e6e78f491b3236827a4cf3d12f936664b3808912d13d1e50c8f471432366440e85a314353d1e40b8a1b02a6208a7a2cb17055e2c527a1c1fb10353d0641083c71c413cfe40c81a10096385279ec975013e25da79dc07f00e93ce6182829106953cde368876109de1b6279ac8250f861f1438f8e529e6720640c88cd303293cc615382d105153cbe35286e09e5b1b6c37084f71a9635a2795c62d0c563832794c77b0d793c9e0db882e9a73206476b8d390ba13c9640c86890b1a3b5a772c81b1dca02546b34f23836a05da790c8250f76238c3e14db3863236ca78fc20510353c7678788209e3712344124f1986ae33dc1ae4f17855a104a78ac5b7102d3c4e40f83b91e23014c1724d9f9b3e168c40e4f0f8fb212744124f0d837606f46b14f0b9c0600e405e4f098cd6094440b4f0790aa07c2782c817028a3c0e40b8107033e05fa780c20b020e07ca77fc0bf018a199c01e88169dfb128410781ee9df706f403a4ef9841606ec07f81f29d9f3b3c02c88189def208422b83d107e93bd621284271acd3bce1f283e31ac53bc6228845b105d3bbe40f82eb10960bb2776c6ff0e0235a2775ccd519c61062774c497079e124a773c79110413b960fd820119aa3b8e1068d669dc3199c335839b1dbf021c05d4edd83da213c0f84edb88b2208a76cc1091c813b5e2e788189dab208c224889908853b4e1528425083a21b420b4ed18ede1dd44184ecf80b6142440f4e5d897639726fecdfd08853b362f385eb106138ae3908e2a9d9720742cf860b0c9d3b263678d649d8320743338ec09d6f11a475b4ec7903a19f430186529d8b11a42234ec38cce193a760c81d0b3214e43408e569d7f18e44184ebd94aa29aa75dca9f04222a8275cc7770ead3ade15682ee9d6b14a43124eb3903a166432b4ce799ca339c0f44eb190460f5c2348e9a9d5f208c1eb8ead88d63a6a755ce9d10413aa62c6861e9d4f14647184ea584622072751c8191c9a21b470a4ea18b3e3a7e2bf85789d3b208c22088a9088939be41184691cdd3a6e22088229aff30c46bf8c329c7f38fc4114e99976a0db45db4e978d121a2c06e4e958fc21f8c7244e9390ae0372748c7bf11ae1f12747c381113e0df2746cb8d173d3a2e6a28d649d132f7c6be8be09cf3313473c4e878d522082742c31b06f93a0e450848e9d0318a440d4e7f903a15143fd86529cfb207c23982e89cf71c5438e837c9b03360462b4e799b02315273bc7f9100539d62488881091139ce6a78d510dad39c640e823310fe38ca736c29d1cd939be1e384409cdb1aac4104e6b89361232734c34711160d22733c5d90bba20c2732cc0d0852303a731cc410956310a730c7b30881397e37988bb0de139760df84929cb71b6446f86d69b0331446c08c529cb318343058d649c9f1c6c7274e578ca2235c32b4e558df21e8436d4e538c12181c6b24e5191460dfa727c7191ac939360cd88189c97206c31488d50c41392637b86f91061391e35286d69c8b205c2da88c90b65390e35986e89c830fe444583fa9c7f1eb471188ab088538f640f86eb11be) (ReplayFast.packedGroup 6 0x430e26081210825430604180bea17f42145d550bd97262eaa85dcb93174942e65b78b84a16f2d0c5ac4f4f96862d7a7a8cf511e9d36265528aba9ea72a9456050839b8e2a3a6f5ca79151d379e53c8a949ba7374c5354f479e8e291a6f6ca2d148d3d167a38a40a10f28b45205089a10a42245d35085a10a421c5ca50859efa42145c34f7d9e9a3df45b84f4d9e9a3d145ad4f4d9e9a37b46f38deb16193d367a68b449bdb42046f6908315a5420683f9081157941fe83e907f154d41f66e3907d1521371e6e38f5314f5371e6e98dc714d9374e6ed8dd314ad376e7a38ddb148537de6b68c8b1bee36227a3cde31e8e28ba7b7c15b103a05140b08f6f102d3c2e64a8c931e15388e7118822a16b35b403e81d100e93dfe2f081b11efd398e40e85a70d02152c3264ea79ada149c7534ea19ade1e043058ea09e931fac29a4da18ffa1aea6e6c4cb0085375e6eb8dcc9e7b375c4de8f3d1b42274a6f1cdd71bc63d244df4d7f9afe398a7a5cf4b1cc542ce6058c16a163302460b50af98163052856cc09182942ae5f88bfea1532fc45fe50a797622f0a852cbb31781428e5d88bc0a1432e345d0509f96ca2dea84ecb6716f5426e5b38b7ca13337545a74dab958e36aa84bcac91b55425654e8ab0a1272a6c5585091953a2aca847ca7315093d567aa8a629bb33d545304dcd937a378a6ebcdd71b9a26626ebc995135537ce62d8df29bc331646f94de998b2317a846d08d149536768468a489eab42347aa8a4c9bcb3794518508da11a36746f48de11bae37644fc508d9bca28d2845cde5146537ce62e8df29b03313c6c04e63987e398a7c9cc3d1f2535fe60f8d7e9e9730746bf4d91983636426e4cbd31b9136665e88d989d132f3c7448f4b17b13a267448be2a1132e44843cb83210b2db47becb571e8b3d345a04dd5962637526eecb111bb9377e5878dde9e9f2c2c6f34f4d9bd63d347a78b091e8a2c627a7cf4f164d3d367a68b349b572b646d54df195ae37c26f7cad51bdd3d465688dec9bd7420c6f58f51159e3df456f4f519ea22bb2841cab921032a8c83fca8d20fb29dc7a9ca691b8f294c6e9ca3f1bb73d1c5154de393a23cf27a3cda11e8e378c6ed89f1139e374a7a3cf47143936864dd8f49932a269a6e5c92d1b95368e4958dca9be737cc6d18f4918d1368e6d18c709be737cc6d08f4918cd36866d18c6e9aff35fc6178da1184d35fe6bf8c369b2336446168da1184936466bf8c349b9337247a58bdc9b933a245f34d999b323d2c5ed4d999d122f926eacdd51b323d145904d999e9e2cba6eacf4d167937766ee8dd51e8a2c7a6eacf4f165937767a68b3a9bbf377c6ee8f45163937767a78b2a9bbf3d3459c4de79bce377c7a28b1a9bbf3d3c5944de79e9a2cda6d5cdab1bce3df45734de79ea22bd26f8cdf11bce3df45724de79ea22bca6f7cdef1bce3df45714de79ea22bc26f6cded1bce3df45704de79ea22bba6f2cde51bce375c4fa8dde9bcb3d1c5104f3d9e7a37946ee8dd513e53cf67a38a1e9b97372c79e8d991b9236446e38f52a0f730a42368c2aa0f31e042c085fb1ff9380641284bb1c013bee6b680971df541de6b78157023a03ea83ac81d029a3d62839cd6d0a3a145a838cd6d00f601d2837c81d0d023dc2798cd711e6141b66b6809700e941ae40e87fb1ee13c1e10581071e0e3c02834c1cf04ce058c11c4e9f9ade3a7a833cd6d1df53b6641084271db139ce6b6807d061201d273bcd6f02aa047c07d4e1b8fca1f9c70d881a9c6335b47184d859b0a39da7abc8250fae1dfc3de4d4f9a9e35447ab8e729ebf3d7c411506586ba22441af4f3b9ada026418481c51e7536b62a885f71b59418e2378d850762134a830ccbb19920d6a82fc36110b20d6a82ec81d1d4a21d411a505b902e05ec431817ca0b31a346c287b10ef2200a82bc49110493a4e74980e09c8339044104e5f9cbe207a72bce57103941566ba80b4a0a7175440c5051891e2092827c489104941362488824a097189c40d50498c46206a823c625103535ee6bd8692a08b174c40c50438b7a205a820cd710d3940fe3c98820a07b1ba440f503b9b06133281cc653103940de327881ca06b35c41455033813e205429950319ae6143a6becd7d0ef940be379881ea05b1bb440f502b87ea2082814cd6f01f5409e6be83c4a04b35b403a50239ad600b2810c1971031407e6bc82c2a03b0ff4410501b87e6208280cc3f91041405e1fb8820a02b0fec41050139aee04f2808c1931031403e0c08816a01b05ec40b500b82ee205a804c17d102d401e0bf8816a00b112441150038886208a800c44710453ffe22288229ffb35bc2bc4ffb83fe206a7fcc20110353fde0fe881a9feb35ec13f4ff38406206a7f8c2e7103d3fbe22588229fdb1e544104feb8f2e20827f4c5b9102d3f9e2d988169fcb16ec40b4fe38b6a205a7f0c79910413f7e6c188009fbb0bb440f4fdb85ca207a7ecc7bf10493f5e3e188249fab36144014fd38f7620927e8c65510393f3e3c788209f9b1f144124fcb8f8220927e4c7bd10493f1e24588249f8b08d440e4fc3846e20727e0cd6d0a2d3efe32b881c9f7b194440e4fbb8c9a20727dccd8509a53ede215842f105d392e40d862b1c953d5e47086dc9b3720843d38f0f1dcd3ed601f84fd102d375e6eb8fb513aa273407689ca9f6b))) (q (ReplayFast.packedGroup 6 0x27342b489caa4cf206c26081231fed4996713858503e5498e40e8603103a3b1c33e88cb0c993f0e40e815b04ca3f0a930cc131802300a92fc81d04ce3f1292ecda32486376c75e8dd31f4228f292dc45d029a496680188ab1ffd495e12680baa4ab1dc43ab5253817a213c0605251810208340f951bb895246ea7c5cf8b16ba2cfc5a34e39872238e2927cd811f2639e46f9524d8d8e1b2c6b2524b848241727aac2cb24830e4c728ce51070149261de87711d1d37669218dd9249228ec92392411ea949266ce8f54a48f4724513524590462fa41ee8beaa48727b471389eea0f741ec4114df398c237ca920cde5211948fe2a4852d1f8148f665d8cb9017d48ee0a6923988d2113291bc54d0a0244aa91acfa1145148ce156923188d2104a917c8170062115c916c10d1f5548ae024802f204548a63ce879b1ad1489e1cc839d105d48961d08386a447449c8d45221a396452c6b3521f9a72383290ec2a506ce417a90dc9cd01da272a6a8c8210d4e1b846a88fcea4330e441c34d238d423b9a695cd2b1a46359290bc5490a9a35928b8d171103548560299210a4270cfc19d80bea42300c48115175903614a48ba520f805e011c811520d88d61132905c6df0dc213ec76d8faaa41320740ad826b1ce13b6e3d48eda9c8b205c3d385851c893b6e76d88209a9b1b6c6a686d8a4030aa481a5203806a408a8f4c823103a47a4901920102c6435c04c9070a40f3bd47175205811e4652901c81d23d209047525201875e0df28ffc56d0ad620c28fec81d048a053471a51fb9046053422b9002a3f30b4c8fbc3ab06f947a6411881d23d20b6c16e91a8a3eb13fc1358818a3e720642eb858b20a5462670691891ad147c6209841b054a47be6708d66a3db20642eb858b1b6d468670691a0a3d738346b486a70dc147a61d7837ca33f467c37051e788da40b28f2c2fb1acd478e259882ea3c3025c85a51df811a46528eec44f105d464640e82652321476e2eb8d68a377021c8dd51d9949e06ac52851d78232109c71751d5953e18dc55051d39f4228f48434f3d894640ea6d3cba917753ad640d8e0d1e563ad26ebcdd71b4e3cf26e5cfb509f202ea6d1cda31f6a372a8e8cb4716b932b652785e514a1418605f80bb20c232b46b351cf981a1e7460751cd817e32b405d51cb81060dac73451c9949e068c52851c7882e223c20d51c597ee300a8e1c0811de9470653a8a7ca37f206440d858b208a34ec7404e4b9c96206a8dec8191036162c8258d3b208946ee08681eaa373126424951b784d638d28daca9f0c762a828d9c10d202946c615584129c97162c72551af88f620628d6c25f04de46128d5c1cf03a2358a8d4c1c3038a358a8d3c81f205a23746fd51a5960a39b458351a397960e7c5e65185884646128d0cd691e5e1a948cfc8b90dbd467601b8d66a3373ff46b251999b3e205a8cbcbad1779465603b9024a327208c169915aa323056c719518f88d23fba8c6c05521ed40be40f8e0d1ad21ac4817518b87220dfa8c4c6a70db9349e7f18d271fc9461e7a58d911b023e4c6f48e791bc14616210882ea3073ed472d51818c5a35a28bfc26d105d45f61c1889706fd45ee53e8a92a1fb43f441151798db6236436e5177904611ac8ae51758c5a411a8b9c4f11ac945c6316852b208d45be6b88d64a2db147c7e0516b87220e0a8b4c81b0b1618ac8254d298d521b6469486e0a2cf208c0a691659046115c76a5163904a071c8b0c49b1f8d456e8ad8822a2bf13e43d386d8a2bb208c0ad8e9aa2b7056c2398e9aa2b3199c8a74f1d895a3c727c8c81b0982048c7c84eb38cc23aca8abcffb10d63fe28aacd65226e36528a9c4b709863f4a8a8c661229f166432c514d902e4034432900ea2970a641b3834aa293051475651478c1a44b48958e58a28b058c0b28db2a1a3383431a90d0a28716a40a68fbaa2833eec4659038a27f07340e590d6a27b14a42b38564a27713bc6ca51399036082c08b9104a26f169c2d28d64a26b43f440c85a9200544ce0a58d62a2630ebc1c3512f84ca08e2896c5a10b3e3592895c4f11b2944a61e683cb1ac5449e0188edea24b0404891c11f2051419e18e9066a243040409f9028a23f206c10680951ff544763509040a237056c0a288170cc2367c7df511988aa43f2787cf0f092e3f2a88bc253105d44566578cb30181444e25d84c71fa5444612081b90471443e1ee83c707ae20843eb8fc8a21b07140e190d6a20311fc880510b9eb6099481c5109902e068401d905aa20f21541a4510590363fcc42e8f1ea207126c880cf0f1f9143fe16590dca1fb400c43b8fee9f370f447cd4edf849a3b7a87dd0ed21ca020c73450f9852240d287bc0310286408a87ac2ab206943ce41284bb209e075c0ea8d62a1e3093403d80baa1df0a4c81a50ed833e068470b50eb848a096481c50e987c20f7c6b150e7a01621c47d550e5833e06846b350e3810e0d0a870c3af070d419e04d807b20cd3c3e78784ab1041437e40b824d02023eaa86ec03302be408a86dc6b508d60f6c86150d98a8e3f0286bc2db05ba358a86ac8b71f6a1d8c04380baa1a71dfc3c08d64a1a339243188e0ca19f1dfc3599040a19b3a645de50cb903a16643308fd0a19320742d385531f75431e10f81e89c27108c258841c9b071d7c6c186711c25431606188510179) (q (ReplayFast.packedGroup 6 0x468c5dc8bc49bbb37748d28dd516a14e066ee8b4ca53337745a551a3a3464a626cccbc71b3146be23c881f0f6646ba886c241221a07aa993c3e707d64c9a9bfc0e701813a2668b8e88a6fb207412091a91f894dee120815b225d438e25490e2a5a309ac96852c781fa4b1a944c7e51036131494452378b3648da64ecc9d019a43129bcc8230f660f1c7f7525789de13c42799257102d496e92d8822a4f7055c93d5149a292208a89ad1351045433e38c90cea1b317dc29190d8a6ef04fc89250dd859a4372877c3cb055643ba88cc823059644629bac3911c1d37de6428df6a69f01449a750f985920f6487c52db8e3e4b6a7cbc4f11f2d448e1ed9122a023404440c53738be2146c2938fc0a283450440e53718bea15f42cf8ffc9bdb422c6f64e318a4214bc718536f877a1dc41c1536d8fb63f2a9b5c7e51f954da61ec936787b6358a9b2c5f91f914d8e35487df0e5d4d868698fd8a6bf151433d860322b14d7622a9002a6b713147e65359848608ec41753578b1a16047fe535587660e1a9a9c6a922bd4d4606f884901c14d3e0a19210a69b376c6e98ebd239228ea65cccb9197a07ba7aec0811eb94d0e3339342a69749847dd5349949e06b45285157a2ae206a665ccc5199607ba660ccc1198e07ba8edc5db23b54d1e33e8658a68b331c70752618c0217fc6b24d3d9a7a35a26f9cbf317ee301c8598f4b1b0237cc73c8f9324c236429a1cfbd11a640da9a0cf79103d4cfe5b4889b16d54cf61dc805701c14cee40e85990cf63f427fcc81d1f7a40dc7ad88d31ff13b263688ec8a673207c3bb850720594cde40e86750cbe40e299ac7770eba1d5a999c81d1f7622fc7e85331903614ac31d9049a08e231c824532f8be214bc8b6532d84ce037a995c2d70d9a207a994d18501e203d477a53279dea330e0f58cc303e14c9640d8a891f0e2a4c554532388d610644489304a64312a404381f4a5532694954531f806e06840c14ee384163b8a98ec30f2637126c2494cf9882633e420d51278722449a98cc7130e2e359298bc81d0ff6359472c85511f753d0641084a905323d027dbc0e901d63edc70151dd88a647727bdcaaf1ef62a24549531587b243d28ead1d5236a35a27cbc59b1f2d4c4e12a82411c5b38b440e500d902e0914806531181324092987c04f1acd4c3694b8bf8a61719943d18fdea613221c1a3530788d6104a982c46b08354c0e2a985511ac94c0614c92f6a247055c89152ff8ec61d6c1a352fd903a154c9774fcf9c4e3f3a97dc6030fca1f1a97cc35d111a0d6a97bc34b10a20d1297ac2991acd3b0e40e912d1d854bbe6898d0f25de20727f0cfe110414bce0268e929f57205c22e8faaa5e348a46b98d66a5934b2440e52ef8cc244b481b4fe1a07e23147f04fab807a3eaa976c0ff04163b72975c11f08254ba60258d66a5cf04140f552e5a052102480a52e388e6207a96dc77f25b53fce40d8ff310ae3fea970c819204221247b352df82024b7612681eaa5b71b3c88e52d98d6e104a96bcd9f20014b5640e85f90cc23eba969c25503d54b367ad867b259a206a968c81d1eb609cc93691409a4720846b290d31a454b3e3b1875b06854b2e965881ca59b02747a152c98cf64322784c8171e124b22965c67b21954b260808cae9c2b39fc6f28f5b1c294b1e08a814b20514b16084842707fd4b0e06e8cbb01b14b062a98e2aa57f039404980dea57b02ec66080bca5773b6c7ff52b986060eac90c4f39949e29440d881b51acd441e1828291220e3ce295bcfab19b2403295ac0cf018e4192959c1eb19b607ba958c0e901d620ba957c0ff022a40a287cc305055643e2956cd031acd4aae3409150a553486c6f152a79bf2462a952c54b0b42140c89552a390421a846cd52a1a5420d02938c08724e212a4950c89d06854a7e24d8342a53b3a4c1b892529c5b153c716507f903204640cf90209d13434c88e51879cda49348204de5903a15143fd8faea487490c51e8819102e28a48e48de5148a296283dd07b230d468e8d18e88a117490c8454f51a34a3d426efd1a51bbd368e9218da320fe2b026eed1a51bb942668d290989b3b490c6ce529ba48637927a3cda324863d1a846d243211942166d191a5248642145d24f4da48646946d18f4ca107490c6d19082a0fb490c6d1907ca113368c8d2924321113df66d19243234a3df45c24f459b46490c7a25081a486368c84050ab9b46490c83f8aba9ba7490c6d18dd29bb7490c6d18dda9bc7490c6d18de29baf490c6d18dd69b8f490c6d18dc71529423e6ec908ea17f490c8d28da3217d3d2e83d8f4a9aff41ec6bf4d91a0f63642922d245215542a692290a89b33468c6cc4dc9a3462f246e45299a48a2fb294bd24517dd4a5629e85411ac94a4e25f8467076a09d47dc529181ce00dc061528f824240a2946c8211ace3bd414c9016995f3eac6579006a51705540ac8d629ee73dcc40e528982463fca943c16302ca358a942cebb15594a0e1d5837ca503205c122814d1f5549fe0608843017d49f6386870f1ac949ee235811f1b5149e667e8d669e2b205c82188c51e29404680888771c9939a61818e171cd149de411847302be3a6a93ac393006602ea939ca9f043e2a82938c08709520d02937c8250c061f947e9526d8c06206a7b1c3911ec5417640e824120b949ae1c88e68a4d3) (ReplayFast.packedGroup 6 0x3cc27c9cf931cf14d3678e87d5205537067678dc0a8af515c4c9934ca8bf517c6f9525da8ae264c92e507ba8be41ea9ded3bd2171368e4c994571b4542869de90a09d1b4ef47464f4793263d1a846d3bd1326515c8469084a107264ca2b9082a0fb264ca2b907ca1134ef4a2b8993211a42227a2c9931e8942064c99457210142ae4c994572155374e4c994571ba5376e4c98dda9baf264c6eb4ebda8ae3af26e3d4571326371a847d457211d3766a2b8dd914e62a1a85fd3bd28ae264c84690be9b03517c6c04e79a8be39e2a46d3bd1711522ea2b8a70a913515c5375487a77a2e2aa42c08f00f24092997d295265d520e0229022a30318ac8c04f7d821a12648154f4da8ae4ef44c98f4d21724cfc7be524fa8be35fc92754819d762a22914d3e11aea48a2a3fcf1d010e4a827b2cf65259951f60da900ea8f72aac53a8deaa8f333ec6b35477994a0bba9e7c4c1279d3d4e7a98deea8eb0fb41f88340a8e720943eb9364a8e304149f1546f86161c241a4546d9f9623a49e2546b994e32cc75151059036048c882546987da0fc41a1546799c233748075465822a03f48145463904a1c249b65461821a4f8a936c4b7098249b4412533f96a64cfc5aa545f9892130c6254f7b95323deaa2ecef525860e941da9184a8b70ecc7475459843e086c6b3545794ca5154533528590362a2c54b9284a8ab072440e86050382206a80cd01d10d24062a29cee31f1951466598d66a89f12ec8dc544da61a3012899c1512265512e6c48f50a16b026c18490b4a8930d7c42e8360a88f099c0a6824504715116086824d24a150b61cd942ca8870ecc1c25441932626e490d8ddaa87f3b6c7ff52a9820a41da78fcee31e3d378e4c98de3255144d653f8a93226950f694c8b60a367208422b91b2a8770e441c154399ac6026c1ab51b9879e0c6c8dc54378bea17dc6b25269821607b26f1cde31bae49a44dc52378da248daa1ac45d1ffd50ce0ad912e9c67394c72c8e33103550c60ab815f1c0d50be1d1838b0701369640e823f103a071c6d2542d853649c2a15cfb5007a1b7aa14c267281d509e4108d670532388280fc0e727f14bd697a8e17203e359aa12c36b01264192a11c81d0cc63eba80fcef5203d508604e9416a83f37bc5548abea83b0c146b1541b860e5052a0bd41706ad506676c9414a82f22741ac5409a8123f4aa0ace17243a0d740498d66a82732d40705411820640aa6f7d08d1bdd3d468468f509be342346f85097a11a425a6d5d08d1b553d368468f4c9efb42347be540f875e0c0c04e90651b0e385a80dc8210952043480d88a720555036410849707924072a05c2ad1cbd50264688fcca66b14ec99a54079ace385c14a8348a80b14ec3b08756a80720846b18103104244a477a8e40a3cf11a48f35401860a4ffe14f9034a7fb334c66890069c6720741328e32a7f70144811532d813a4cb29fcc037218941e62c69078a7ef20742d2906ea7eb208c1e3900188ae4002983cd8f0b1a4c1c40c4cbf86c232fc1ab53f3896e130c7eb53f185a611cc74e4e19904a1c2470c53ef904a1fec38a8fd2a7db0734191809920e14fae410810b084e40529f4cf85174547065568f7b1f0e47029f3c0571b254f967068f2f09ee45e29f1c4a903d54f8621984351acd4f7e1ee8822a3cb140489d4fe5904611740a69002a37f206c8df88bd237934f652785e914a144d675d8aa8a7a7208c2cc93d322694bc621a92f09a4f349c69e8fe49d6717b440e867b2596230c7594d8b96d22dac6c591e4a08b208c8c788731d61414e82990451d9e11b47ed5043a08622e47f253dd8cba19a441853db9af235a2955c7fb0bf24aaa978c43325e14f66918846927af335c20e53d59a2234542cb857f0b1a466a9e9c45d102d4f463c08e9ea79f048c98353cd841e08244174ff39036082c08d8ff2a797207c7ee884b1b9d4f262fd85fd1ac94f1e40f847700ae3f6a7aec0e51eb94f1618f8fd2a7872064132815b1c3d4f0604e83af06ad4236566825515954916922908d277e2912846d08d14b94efe5278a51147a21ec51d53bd97020c7c5bf513b8a8244ea8cdd0d323354eee187918aa77308fc0a68fb2a76f3c743ea8346a76b1bf417d881ea7673c7423e8fd6a76306ec1ed928ea75f021c12681eb275b21f40f453ab902e3ed4126900ea1ab1b7486a86e0a7530e1c1ca838b105d33de6798cf70691340e6818cff06914bfe3ad876325fe33f41a1518f87ae463a90ac15124293fae1cd803d017540fe410903f11b63faa9d3c5470a96359265cc81f00ae0ecc7ed4fc18a423f02660ccc1199632e482a53a582b608e29d1c3af1b0d4e8678b8477055a229c20a539f945237b440b8a5914b6472451d9086a73b207411f91a91d494e6e34f8d97208144be0dc912ea73314e432c5397903a09047525395902e175c2c18fe4a727021c0f55391903a0904752538f8d42457a9c6c1f110aa07ca9c3c709270d4e2e1a4885506954e26253903aa70f1f546ef50918cfa3eea84ad09521222a7c5508a971516220c5444ee790421f5c77353858eb61c243ab5383848237560e382389bbf20947e488d51f994a5e3fd8ea49cef041473b528386324a0a7c0cdb3075e3c647c04dc99b924a5a854cdc9215137be6f78dde9b3b367452e5245a11a297a94bd2972489469694b8bfaa347)))) (q (q (ReplayFast.packedGroup 6 0x180c3ea86a9103222ac9e985a50b4e16a4234881f0cf653e43ad87fb0d924e1c7e5877f21a6130c9818d6d20e60ebc89890390876435c78490df282a557c7c15561a58a2082aafcd771c194b1640b84572589557604c9064aab70db483252c58722205c12684a9021a021c9628caf1f3d3f961658fe4a7a70b2c9e954a7894a529aaacc09301c13df63fd8eb8aa87205caa18821079e115c7be52258716489283dd0a9175242b483d5557903619ec2f69538aaab4cac8015543904622acaa15553837e4c72a7ecf5329fa368a89dc50522755546157873106c1550eaa18823096e4c7489f93baaa9f4c4486b4eb98a9e3ae2aa6cbbb1b31550e411846b2a85552e0809076aa934e045b05547806e416a948c2552521550e41195432a8d54e640d858b0c5654e287ac81f1c1a40bc27f91a6aa8f208c40b88ab2a8e449c18784b7263a44fc0e681cb21e93a0645e8e80aa8f205c411875b1b4a22ac40d88190d52021c1c8830f09360d3425b8df306da4c743ea86030e5e071c2ac8de4aa8b052c85c5543837e22ac25c931caa8351640f44de19db61b829d8c14b2761397624d83071cb946062f691810c2536066c08de0aa7f20742f6867b1f7d54f693f839f299d54ee12590c4aa733a0445e9168aa6f2d1c992d325297554d62778d649cd745844568e6aaa6722b47e35505848a0504a8255319bae421aa97cb612a5b2ddca45552b9eb63d0aa93c31b2a4d38267038e089cd70c3c7355529807a0e4c05d54f18936021c0f75051895e414283dd07b177653c46085527896e413a6ffd3ed1bfd54962a89303226e41e2850c09901c153a653a8a7d1bce53a26eecbaf1779493e9819520a167293c0d98a50a8bf3d3ca6b948d1ef22d5485b50ab94ea41f4a25948121555366a6c8a4ea5e330349788c0ea34b4694a2f8c051cca3044859924e9d0b0eac742539b8d9e34649cd53d59a32181c9ea4e77879a070c73b5097a12e37726d5cdab1bb9426684b90989bd336ac84c4d819b0237a2a43d48721413d46a438b9ca917521c5cd4d9d9b3a522a922d245291537c65628df0a913296ca4454d587225352829cdb720a54246848881c9c6751547194eff84aa3bfa6f7cdef10393dc67b8881c9ee73dcc40e545b8a8a516aa23c1d3288d51b6a368824a89f06fca2751e58b4e47928c7d18f10453a1e22e8edb08ae3a1c72d52ab8a9e4aaa9f8d3f1104551ee1b584c106060eac04a82ad06c54e1e9c388249e83326464a8f40a30f345c68c91869d13344c744520d878e051422b920ca6f706e49bd5101a7be4402a6fd4df1039500614694009d673acc40e52a58d964a92963c3db258d49ee93d8818a1df0c148775201a40251ea6c4cd891ea1548e187943aaa431d6c92a551fa562037a979c0e725e554760e6807b03d541b603d906ca2fb0c3c1c8917caa3712647e355199c06037277dc07f1df542ae8558f50aa2f027c82354b5a96a3032a8ac5ed0cb1544e18d94f89bdf19ec2f68fbaa26b2aa47a95201a40244d26d1cda31bdd544675e8de69b13420c75d8d889b4f369c6cc550fa03e385a804d00710864022921d24329114e7e9cf9488a91b2dd4a4654df8a7219f4a6f550d9c064d42a85c67b26654806a7e8aa8aa0f130415683ab2a0e4802a84c09f20c9541e16794389b8b0abc6e254b9855a52e280ec821203a219480b550584d608e2a81c2291f7542469d39090aa03020c6b350d98a5a4362818c4ff206153fe35286f50dbd53f67c38a8aa9e753cc7a854fb813a09cc06c4cb7996e02eaa7cc3af07053dc633e8f70a9ef469460254f5847a08e2a79d4c31b1153c66028d99261953be5ae94d6a9db097ca75d1a9047153a6a3d8ebb155153361d794cc9be7209425b8df2a9cf03cc99454e5884e3edc8e154e3880e10142138cbea9c32b0c6f853e1981a4f8460754df8bda198c81c50f5a1ea358aa6eca59291150e66d99438a9b746a485c5201855a36cc9009438a9b33dfc52854d796e652326dec2731b7949061629240a0e7149c83954d5810e3e7aa69c1cb039a358aa68c107201d533e7da803d0db1533604c8356a96b52d460754cb83da218c0f754c99d7a29faa63c101201d531678c8ee2a9873af46f54f61875e3d82a60cb4916b952fe5b9948d172d52f68428d7923a952465278a511e7235d4a48547b94fe2a249928a9328f552ee55f8deea55b3af453f8a92997f0d8465f92aca49f36449275035854e40d2a5cccbf1be942068408f50a96f026406c54b5886e10e46b354b389ea1b6aa58c8190cf647b28e1d253006e470c93f52cd9eb619ec966881b10fa02747fb54af817202dc95b54ad81264d4286ec05121b936569d38d650a0636526ffcdff1ac552ae04e80d8a95300cc8114fb384823eca7b9c6811ee6233c7de4f7d9efa2082a53c3952075414624a9050a77b42dc9de5365904a1f6c9b254a59c063a4aa51c81d0c064ceaa50c0911acd527e0829028a93b0c6c1c99130a937181c7fec58d1ff9406680c8820a9334ac46c95497a8aa180c752823f103952562828d94a407480c81184fb0ece1aa436c4fc3903a06e47e154939da21d5aa48c5e10bc635a29d8c1012761523e26384b91f99421654f9459154142e608090289be70c6c73a5161904a0c3c8b04e799aea35a2798c10d269936e61818db8a90700bca414dff9bfe) (q (ReplayFast.packedGroup 6 0xab402b95989d0b20843548e8523ee0c641ed92409d0b47dc18c831d2b0956be33495ae99e318048a0517f84ba45fa93bc2a11fb93b0613b92b0a3a74a6c8e994dd1bc63b045225583ab0649dc6788e85104a1fec16983c707b620843549240ab670954ad95277ab060b4c23992771d36055c6d952838bb63fa2acac7270e52467aac1ce85104a0b4c3fd95829d0b3a143fd9594aa37534ca8d4e8585a63a129a9c76726a550c616994309b7b015c6de881a9c3320942fc87fb1c313b0651e8ec1134950c6a1883c7250550c694194311c4655dc677881b20ce56049ef8e6d104a20843ea8fe108e61304156812326ce1054ada8d6b245610d46b395c1223e49f4a2a8fc89c4750c441287fb250633bc73683db248155dea1888250c064a0c9ef83c710421f54abb9431104a4a0c1ed8cef1cda1fec9205577aaee3f22920c3ab08e647dc9208e51063a36cc1cb958100aa408c7118db11f6a396a660cee31982359a941cfa725054aa66b18f0d255143fe83390ff1ac54a0e239958725054c1e3b384f91cb54f4e41287d527a54a0e941881b260e015c23983b9055a562ca1888252b7e39b49e8882123ae33b41dc80571c064cf49f3809325a2446c3a295a699db11cc8eb805708e60ee4ac58e0323ee428499e8ced01260d54ac08d672466520c08f8db2a7a30ab441286030faa4f447e58ddf09861dfc9ec8e0327ce4b4498183b91c714a0ea18881b104a180c33e919320d647dc941831d2b094c1ea1888250e120c7c8fb53998cce4e629e8d3d10f024fcc98355c190421e9c2bf87811c6d56fea18882508e61fec93b8e9b02ae36cc8fb55bd84e6206a9b5c8250c064daaaddc1232609387eac08d6300aa387aadcc1a71acd56d667f95b4ab6f3d6c13295aaa6cf33bc9b355af8eca56baadaccf308294db641285f926d956ce9d692d2ab63473477155af8fea1f447ef55ad99ba07a2ad5c6670a72395a88dcd671bea013c177555f82b6557c88d5001828a4002ad4c54f0bda19f488d558182be5602ad3cfdb05de1b2437e919eab4b335c67092e0ab47087410c8d66a0a30f5c828537783964ddaad0d1d32b3f491ca6e558980ae09ccac4559d81d6409a6c8cc191b21566e08c9304ab333f6c17786c90dfa1b826dfcfb51b7d565e04080c2ab2b0f5c6f9559387620e02660c081198150d60a29434ab23072c0e68fa8ab1f095433380baa86f1984a1b9036a3a737b4a6e91d3291154667999518ab1b055c0e5811f293d562e6798cfb05dd55fe105957eab130ee4a5555879b3e3a6aac2c47324ee560474d558387660df2ac0c1571ac555fe0858edca1ff015487f543185a611cc1eb8e9b28620ecc90c557d87560e1a9c1c15b04d64e0aabdc3cf1fdd55e60d281a91acd55de384831f23ed55d681b88c11fa155ce2a29036aae32aa46f854598c6e4f6ca2c556f9bae378c4dc94df134954be94c952ea027084c809556d8b1215ec8cd556b84d652daab4c6752095559e1c583a1070554d68d493a49c6320943fd94629e9311b4411539da73a11ac4115033934a5102ab2cb77290d3876157903c9e4b42ac8418f8728954c5e35486d89f57205c1268faaa35f1d3c3a68fbaa06b0b3c81a53bd903e2d4c7bc93bca87746d493994d8aabf230c7e8549d859652729ced39d2abe50ec19484b71cea22ac411539daabe50ec40c881b273a19ec8d787090e0a1ee4387870d0f6e1ed489b882308d222ac40f931726663eec7928dbb1c3a205c6c7913f27da559270ec469103e38748258f750a0a34c481985551e92155aab2d54521ad4c5e98b955e9e4b20642838f25212150eeaaf8825063e1c241d7943a9b4b0e2c8c2531790461c146dd843b262d4e7640b939d1b4a208a7f2cfe510454e76aaf88251046205c40e814d1b760b6c16e8f08aabf557c798c3af1ec5550e411814d20060b6c16e94db21ad557e411955f1036205caa1846911562094798881d029a4e7440d88251e6220740a6881f292e1f943ea86c91fb23f2c3c0877f0e861aa411f8ea5038a070c86b90031db63a1cab28e312a69559604394cf072202ea9cec82108ae47ec96282dd27393cc63fd86030fca49bc7e593df0faa208479884571045480e2a190d2aab71cbc181955aa9c732bca71522d849a48b2ab1c303072247a61d78382a58b0b6c1e89002a72f46a49cb555f902e208caaf881d029a22ac962882308d2207c40b83032abe47a4364875b103a05348fe8391048a1aa4ab18edb0876533c98a80871dbe4e7406280cd2405558e41188172abe20740a688ab1eb2400c16d82dd23514b1696288209e13207411f91a91d494c5e79d83af102e08fc0a683031156400c16d82dd21ae46a408092af217232bc2089414aac3115c08684a907fd557e41188172abe558440b88231036550c4128603103219ec45587d507220c0c98b814d29f21fec9c38fcb0f021dfc2619303075e3cec898865921ae10ec0e192af1e125052aafc82108ae406a9e9d0d31bbd4c5e181839110362064a7c88250c0619ec3fd938725921e043bf9316aac3208c45588190b52558440c85a70b52205c12688231036550c412860308d2207c45587d506064f4c32486471bbe3f2c86984c31ada557c3ad86c90eae0ef490c843b05b60b7486b91a902024abc6579414aabf0c0c1c894f8a7a70c0c1c8881b104a) (ReplayFast.packedGroup 6 0x32e62398cb8ac77047c6b1563982d2059c05d563782de05ac05d563590420f1c8c28e40ac67332493c50c181ca430291dc3c705a648eab18cd0319ee1062b17c08b204954d61209534ac5b39b41a44ca99ece32a46d4522d902e0934086922d10e2402ab15c08506d60d1ab10d621104958a641293ef0e2a23a49b5562780fa4c429cfc0ed0ac949d693a8d62ab4356849cf4f1f9e3e206ab12c81d0ff617e497e9436ac4720943fd87152c434dac474926eac3f434c412533d8faa4cf2945cd63251601540ce561d903e0eac6d8561b860a0a441a456199e3a126c7eb4f07837208fc7835617903a14e4a115615829a16a440e53d7a7ae104ab09c46108ce4ac2b08c0bf19ee380aafed5fd03d2337c66a9010a727090424d81c72725583e0e3849b2565583626187e5209d48fe304923e9f4f3e9c6b3560b855a4f62b04c8211ace0a5c7105607903a17e486556058072039c05e5603a40252eab00c3bd0ee20d72acdcd671dea566a721c7711c8557fe12a808703d557f66688cd9202157ee8e68e16abf30e6c01980baabef39b495055f59032359c8728cd525c14f3617b93ccabe7021c96f91f69e7f20640a2846b243a3cfcaf75547aa8e359aaf8c24d272557be40c90e51ace046497055ed824609cc10355eba56e57aa773c5851dcd57ae70190c4abd3020c93f51f79f5247da8cac08b23295046410845728222082af3c7d721a61f1aaacc0e52ab1579603e927eabc73acc40d553b806220bc958953aabc30abc3599416a28705148a18818a00311cc8004e15903a17e43318e14abbf207432d8675207141be40e913720dd577612680370175573623995cc9def20840868ef6abb71b249c25057873a3cf29f2c6c927c943a641284b721d2415aaecccc919760d72aebc5ef1ff94c269848344ab43422c40c8a3d148a5682aeaca7d250a2a648e055d3992e32440498e1706b9574612a9455044a40da90bcd65242e44aaae7c3050556417a82ac36b0126039482a55cdab06400440b55cb902e115c08690e5028a4022ae4c4c106c555b6688956cab8f47c497052019bc6422c52294dd14fe371c9008ebcab8b16049d355c385560f649e7550ba26e542aad3c31f0726520299ec8250ff61c247e44ced87224d52adfd0672762435a87fc82308d60f5c7ca515790363c347719156ab83208c1ec9148a8870ebc86b809926a152e618f9480a9fb0c0ca7c507da0fa53f2a56c0e5295940268048816a87301ec96e53fb9ac6435c9fd4df59372486c7a2511b90420f1c77a91b2ab6f208c1e38e7721ae45da954cf9b25513fde31990d0ab73208c1e3846b2009476659f93bc9e73293c5288f39102e3e8440c91d92b71335e6718cd71fed51463018fd2a29b453495b9450a2730c0c870511f87220c0c1bf4fcd9c2e4bda761c81d038a41727e0d45520b948b69168816a45f205c126922e9e7b117c79e53c5861e4f126fdc6f90f5e37eaa2dc2d328b5520638483af0705497e40e82410372497a7f5c087049a3faa6d1c6d3260553a64d289b9243642aa8d2cc0123493af66f1908b148a53748438ebd29d229d483e8da329023d4a91dc457247536f69438fb29e2b13dc78a558385a6560aa8ac54f2a293a163d393169f4f3bd4151841ca457042c21390169bff0ee46d85589904a1f54ac45583ab0637fc412922b1f4e4b441d98e85294e4afc9f380e700ae11cc1e382ad1dea475c709841d05de380c25e82f925613d863649520a7a3056c7ff4ec1a54a35928c9d57f19813e9e74283c71f4e464aac2c68122b1529e2298253294d464e74283c7245637fc41295831036464c931522b9d0a0f1c91552dd821a4b72a18c10b03d148ae9158e85286211cc81a82ad1c263fbc1d98057089e114cac294b71d824282915ce8524564fc2ac4d0d31f9148ae0ab815f0a9e0eac6d9837caaef041476e4ce199c2335c0ce4dff9d0a11cc74e8e85079e50c40af81571bfd55ce3339572a18f020486355158cfa5452742c8211d0a55dc91595890766015c41287d52b0611cc15682ef05e24f4418f87091ec14f469e893df1bbe36f29e8c8250faa560c7d3881b0c06377c9e88fcb0efe1e048c9912d252a450430d8fc0ab130eacabb882510421f54ac493df2b063b0c7e68ddf1036131c7e4860d28aa48ac7428473055a0f6c1ec8123082a447c89c95b7225a1a8c7f08433086a446a89cd11f103644e47a18df501360bbc02a8d629d87562491585392aee20947429583063e1c14387870d225a4b5c40d8ec32b6e44e41d58473055a0f6c1ec84c1287252e402a82eea5af19f43019398ab1348ac29c86672aee2094ac18fa71036464c7634ec3a8aa06e4761522b904255dc41287d51d0a560c91595891036180c96b93df1f920e4ca2152d7877211cc02b95832b12206c15682ef05e2209430187d50726510c7e593d109864b5c9ec82e11c06494aa21c31f0e12510a915d22b27be2084abb8e852b06570440d83db07b243faae0d3871ea939ce04c8e72a4573a14abb922b1f4e206a81ac319206948ae41295831eaa153c8c99262a4ef0bc493b53679d1a428aabbc3d71d0a0ee402b8473055a0bbc18d8fef05be4382678c67d19e1455e0469156a51320947e591411eb64a22711cee305fa4f32920c14521ca06728fbd2151ac53a161d588210f4e3a143ad86a908e6))) (q (q (ReplayFast.packedGroup 6 0x4d3e16e934ea1ff3b6c87f5633848a3c743eb8087276e443405f91cd2c660d0a98ec3d726393b9e3d38ee6aa4f549c412512187763e62ae0d5c1029a0b6c16e826b29d708fca7555c1aa0a4d3cae091a899e30ebc747526d88ae56e2882c46508e220ba885c3a507120e0aa19d3df21f9549e1eb82db05ba3634a9355fbabf60d1aac4c8250e1256229e3c81f07720ab49e353178eb64c5aa05c2af2815481e1e39206a08b208c16990449cbb090405f4ee79dce2082aa5c303243133e61698cf89e3751542fc91baa25716848955533904a54cc78d501d9042359c77a901ca5df363c0918f74a0ef13ec17186dea793205c8968fe29bab08fc6ea528990460f6c74d4cf9861e33b27a1c7772bb537ce41283d71be550d61659434a22709cc02b819ca5db208422b8ed8abd3380caf48d66a9f7346468a8e27021a466c4105147a7ee38aa719c3af07054f3e7158824a8af0eb47dc51bb849a46eab0ec2ad2185539ea73961ca4bb4974a2b8816a45720849f58889245536a67d79037207220647ad80571b52367c0a38816a36b3aec8da881aab7f359428091549b3b36745279245253628a4513887914a1480626187e8a2af32348ab52179d92485a83ed07d1d79387e70f8818a9db08eca76520ba33e482a729cd111ca5591e1eb96469ba7374c90053fbab024feab01cdd32c05542ea85881cab9b5734411551baa36209286dc6c926560df2b24c7712c913fde38a831f2ba5356e6ad8ff69bf737ec40f5001a002208aa40c31f290157fe33095fea4ef49dc40f4dff9bfe207a9e8d3d1104548ae9158820ab0b14e4ac25573aae620727b0c7031ec141468288824ab5756ac40e558d87c2563289dc5a7227550d6a1a88229cd739ac412504f8a8a3d72a93d52710494b1696288229d072094741904ea49f20947eb88e51f914126824881a9d233a4441250558106415282bc25720ad48fe390923e9d03206c740904aab5f1eacad7518d85aa4632a2cc63b28b155d6aba881ca0db06f4836521585b24852a62c08526113bce64a8c911e7132ae64d8c971e7156c6ad88822a1bf00f486f50f3852a0d9c9c5516d8e4245b28c8cfb5017556c6ad8881905b60b748c882dd05b60dec87982dd05b63c3465550f3904a43cc8338ef2a32320748d59190aaa713047694cab85ba0b6cad888191956322caa98cab298a56c440c82d3103e4cac1bd837506f20b6c16e924f21b656fc40b5553a552208286dc7151ade206440f90db26061fec0ab811d2aa61c5440c87fb0bf2021c8879123279e0d440f38346aaa74dec04395531c66451c9528ecf29f5554e8a095531eb63c7447493b725da444c1a98e171e86498cb2a55538e2a20640ab811d22823d6c26083db08d6554c6548cf91dc64a22a62d4c50fae17e46558d6f2b622064169881f21b64c0c16e87fb279241dc33085850f4e4bbc2d084f127723f8a83bd3b1102d4f262fc8d6f2606322c3fd8e2b279241dcaa58e5d03c6079440b8fcb286619848a0910b0c3a4412a62c09d2b622064169881f1956436c08e837906f61304a628cab1ade4c0cad8881905a604743fd926d1aca38ac72c937b010e33c48908816a98b09ccb2a94c4a243448488092de99e333c4a959140a4db207c95293b1102d33ce1b3938b19e60d7a927c11d191635bc3fd87090eb63ae404e82732caa4aa441087d5249e531426184bb24da3f2aa62d4c5040d436e86d92daa49f1aa438487fb219e493a655d06721ad47963fd91e51955595e70b9448ab6356c441182dd05b646acb2b82411f61595e41182db2b62419c94355b190460b7416d837b2b62208c16e82db1e1a0dec260965710460b4c40f881d2a021c2499587fb2a424f04152875b1d7258047fc85991f12205a7fcc09d1f7a3fe47ad96551dc556c641290f320ce3bcab00c82305a6207c260837b103a1fec99596572a024e14384809d2c020ce419b82552a424f0415283751f12205c96a86672b6207baa80c82305ba0b6cb2b881d0ff65404786859909820de41ba837b1df6435c7b28fbb1f7a180c12a8667010e3fcc8e695c8aa03208c7c48816ab93027470b95c9054a5404b084f8985ba0b6c78693b121ae026c7c45015a02a47bc8035657903a153c04e85450e9215442a9882305a6207c16e82db06f20dd499592932cae4f7c8698821230e351c72f86fd1e1a419ca5390d70242527c21f8e2f08461084994951f1d26494c1308ca5230a3bd41b7959ca30f207441193031ade419c86b5657903a208cb2b84c110460b4c40f837b230e0abc35993c0a30f2074411874f0aa60b4c40f837506f64cac8c3911d2736438c4105657a60635bc83390d6995738aca024fdd9fba32ac7ed5655813a4e8ab29c8231d3621cc7f750e7a1ce205a729ce531ff9594622a8fee9fbf1e943e78fde9d5b208c7e493df1d595146a288824a86f50dc40e4fdf8ce63f7a9e4d3df1de620949e48fc8a2c32094a699160ac9f47348c94ef7904212a441082931ded593620e886f0831592e86b93baa713116c9c45633820e58cab24c3bd0705407614c901caac30f1c6b38ef505325582b23c4b92aa559162fc87d71fad47be65791eeac874abc70156419042020c77a9018abd7205c01e95eaac7f0a441a154e785a6207a65cc81f05a632e2994d32929ce03bc77a563da6ea09048d480d30471) (ReplayFast.packedGroup 6 0x3d248024db99b7258a42a08391203a5064a238825029a58a46b58553048a3ec440d87e52c5215042a98391288e2094a0c86430c9658cc4748fcb063e53e280ec82108ae0f1c76c8f412bd13ec67d8906903a2435c95356338722209492793c51e4258cc8c55629a88e2094a0c95c11032190c31f864b2772206c3f29629203a588418f8e4f1ade16347ba809f1f1e435c8c5501d9b72208422b83c7203a570440c93b92832208491d881f20ae14e431f86430c8e05346e191bf078e115c6ba963d1116555487a8e0d077a49248d382dd1d9e4b0c114826f04be4dbc4108457071e0e2419e889f2c6a040cb17536fa6de37e408192e4ac7b208422b901aa03b3bd40868e40a5cb4b947ca562fac5e435ab20c8210532109480c5057829a20846dc9057072220841e384571db257a464c8299284e590424f927f2c263e52b14d419288e20949dc881b0fca36e4321864b0a8a1c549f7962926d64f7c78e92ed203a32641c895e8a77700c490880cf21894c768699472a88f511c0e984b92639511e0a69447029a35ac2a985412776548c16d963ca88f511c2a8853d2776548c16d82dd2c79511e40d944707ae50646dc95c11032190c31f8647029a4cc49c9945b103e0c3c7fc8d6f0b1a3ff49ab8e811c4e08fc6ea81c7093607ac0f8807f28b2435c8fa8e611dad3fe640f8ff922c54e4e998881b288e0f5ca0c95c11032190c32393932082191c32195c11032511c40d9331272645f40a683d726623b5432586432832485412293031d9235c435091a9047257cc03e8df7019254f486255f3abe647da820cd65103e1acc350924d2082433c1949162a7273ff49ab8e2727253b5676d8ed4abe757cc6b7931907ae206c6c695e7096e3a0aaf9c49b2be5363626187e51d054cc61eb8db9029a20849768457092e4f0464c933107ae208424b8db908ae4f046ba94192b822064321863f0c8e053429c945b103e0c3c6e19555237e43d470683bd24924dbc8d382db05ba0e3c1c48ecf1b1a4b0c774826f04be12bc41784611f294cc61229057266248e416882d91b1a57a411c839904de097c8d69635281a040c195919523ed4cc61eb8821092e36e422b93c11aea5064ae088190c8618fc323814d1b8655548df90f526620ef4a915447a88e0f5c0a6960d22fa48542a8855322ca434c75882d11b1a549c741516587ae05348b28820ac1b09141eb94192b822064321863f0c8e0534b06881f07ae570440c814d22e23d247309005237a0f5c8b8814d1e92401422d8451048a32146b58c870062592c2a8854521a643140758dd5038e4144137953aa37b071c22d8451048a053411c826f093646f42a0853d060e434ca9951bda37a021c2a8855321a6414495883911cb946f6a9182db2c7958364108dc3237e4cc49dd82dd2c194cc61eb8821092e36e422b93c11aea0534ae08819103e370ca0c87710d9243d28b8c81f048a0f5ca0c95c10c8618fc32391710c7e570432194190c8e207c12283d726564cc46428d6b190e592c2a8877121a6071c8de5331a65618fcae086432832191c8df881f048a0f5c40c960d0aa2154c3b890d3266145c69dd92490aa2154c36490d32663071c8ded1bf103243d468d8e83098646f4998560da656206ca9182db061e0ef46c690f52c1a45c4998d33129e150666dc95c11032190c31f86470c9650646788545048a519418192c7191a35c464483d928020aac98a95cf0aa615446b284c3096e1304412881b21a6021caa18e530b1a4ecc71395412095573eae783651c2e0da41988333066a49fc87480e919ae5494b0782452b8220643259543256608a47ff4cd79036099c04e811b19ae105a963c303283233c42a282451b7205349638e17193a484401892b5218932766dc92c706065194a0c8cf10a8a549c90e83912bd14b1e963830328ca50646788545048a154c2a895c11032192c0a692110062327486280e901d6033c063906506d23ffc26184b7097a13044128ef11036434c95b945127aa38aa963cf3b1ac646a496355278aa6154432584c3096e1304412881b21a63ceca9394509fff05347ff88ab08ce54aa7ffc14d1ffe4484778552b9de2400aa32c82128320f1c8fd55279ac635bc715560f810e583aaa1c5530aa2434ca92871f28e550666dc814d06060b6c16e83af28320e0c1c49543087a549c16e82db28ca3cec86b5527a82a12f425894ed1de1550eaa183db1e76435aaa1cdb9029a4014aa182dd05b6519479d90d6aa870ebc1818e17282a419420880992a8551960a691a928c9506618183af284a36e4321864b0e9e50643a785530aa20ebca9382dd05b60c0c6dc86430c96434c8a994152352589c96390d6a833208422b83c7283254ac9e04db99b7200dc1c88ede9b7305346dc82dd290536e679d8db91fca05347cd845723f64b1480290d7020612a48d492e49fcb115c7cd91fb1fca435c6b78103252a05342a29555047e32bc9c78397060638ca6dccf3b2b821514a2d881f0c7e191c4108cf11b720c0c99582db21ae38cc6b78397252a4e3c350932b029a08fc8d48101195e3b6c21e86d92a8a13ec6c7947d1b6d3fe629e8541249a4a547278ff8a74702649d151bda37a45c48174ff98d663a22b00c3912bd14f0676c901caa433c7424b936aab370f1c23591d71da6566c70195018096364aa95c4c31e1d)) (q (ReplayFast.packedGroup 6 0x5374a4493bf2a6148e69c78a45291246b45149530ab9f37b4a648a291f42573c513508fa11e48e27a3d38f1e8d522e5bc948a9ea32de47a8548796f2521a9c0d381213556869c08b62a5334a6484d4d61a5322d8a6f8caab1be152ee55594ba9b3b36745404d599b3a2a0a6eccd9d1bb149169228a80a0bf49145414de7a48a376292ed25d1bcd37ae92e8dea9bdb497453f4de39bc637b2845cde32115375e6eb8deca893512482f4cf1828233c27a9d1452af9374e6e98f52aa87550c412555f82c2557a6aecd5d1ab2358472486c9233d4e1e3fd9386a733167c9cc4fe19fc240faa7dcd1129f54d2e9a5881cab7f4e9cadf51579922455a83ecdd320f955b6303956ca6bf1fec9af4dab8b3219dc32e8658a053055c8144e539ca6208a89ec53b22794ae616992b8ac5f58bc41150b9829642e26fbc3031bed4cf699e8824ac8b59144124e818faa3a02947c1bb251d4cc61839330a6171f749854ee79dce20829c4c253271150d6a1a8822a257344489556278612589aa04d409104955be18e9310aa7754ec40c513b8d9644ea6e3c9b92436371a92ac6c924a93f9655a8a3d1b3a206c5448fe52ade36acad091c0a473425491c8daaa3834704a70538f9bae422a9d0c1232741410640d8a891f0e410294ac0e5010603128e0ca83152e4702962c9b924363d1a7f2ca891036376484990951f0e29d45404fe79fce205a868c3c721a1548e38483af2a45520e7418e2ea243349436e5529848a54a277dc3111df5410e8218816aa570e7c05f51659c06459296fc08725bd3dde7bb9070a6030d9c98052b783d24ad610d904a993b0ebc7b152f784c609dc97b52cf8dba1b6c73692ceaa271da43ad9512a02b335c80a4fff995a34f48d04df7872237da66bccff205543ce18190f2a70f4f7c1eb9386a1d3153c3fd8f42a05303fc08983e5205155061d58f62ab270b4cac94fcd860e3f32705c31b1c153efe7e888c31f7d394e22b81451f294c860858ee3264139862f6865b1cc143d640f86c921e9573e8e48818a62b209418d904ca2fb570c8be562f88d658ba9f1c08727c550062d48f949f871fec7e18822a16f126c1eb8492a91b535ca46933f216d3ee61df84751f714b1ea2594659de634f4a5e4eb1904605947584fe9805e358a772d4551eb6185c7724fe79fce3fa27f0c8210afe3f82678c26b29d53f867f094f18d423592ab4c81b1ab655a47244e5d894e093c1c7903aa0a30f5c828553b828a326c64b8c9308d657ba85cc3e521714d0e40e8545268543be16d90eea733182c3409398a0a3071c98d5371903a58949b892c0a7934da49194efd810e3bf2689c8171a26343c3d384f12791592e41182cb24b546f631b82111035480e29f9202a6370c1c98d536d904a1c149b6517185f24f32a93c0e722cb00dc062524ba4962072b06ce6d0db146568d49070a81b4f7c8a44e7d84d654d267ac3af06320df265cc81f19720b4c1d9805719ea39f289ec6892279417e1af905f013e130c7ba513d8a0e1ddc89e51ad903228ec7d091f6a4735754a705285a50a470454b8ee99f662a22741c46108ce20ba83bce6d20ed561672c9584a98b385ca628d669b1b4f7c26184811d21504ea0982eea3d732fc20e50d185461094b26537787c24dda84ec39106fd426e84d909d267e2d82a0dc4b728353afe411847329f1421e6f190869ab71be437b8d5b1d7e4342889d0e5222552ce70694b323d54c6664d8c951f9940368068f82a3ef2914a6e52f79a424bdaa9ec53b134955fe254957e9bef53f4ad89130a29f19ec8a7502580fa4092a36c4c3063e120ca3651f1995247c47b355f39f6e4d429cfd39f017d3b5612d8269105d4fd62cc85a927ea205a6d2c3951b493df63648f7ca29b06dc2ef88169b07360c72452bd817a4af48a6517da762358a820ca971559458e7ee8cbea9df207c5a98f7929dd3f3e7e78820a8ff1f54a3f4e618cea19628fad3b3068d516618f830728d94b5e89692d69cf334f473c56578606595a93bc3ab24ed37563018fd69d033c7404383429fdb0edc417531b896e4c6a7e7ce271f9e23a47f653579f42205a66dccdb19be401a7fcc82308d20b4c74d4e099c122092a2dc8250ff61c548874f53a1063aec7a95393821a32ba9d9c4c327654c2670b9308a4f73b3c283927aa663125c705514b8606452a9ffc28f27fd4d769ae8822a51f04149474e45902e198472251a59b9246927dbcfb7085a10c4958524d9aca493489d55a3ab464cc4ad1821322094cc688282151acd4666b2991991d35333e6679240a01b236c36d519d902e0934781919d2019589638f8721103a44b4b1252e58e421c7c896562f878e3e5282dc81708ba067c82d4fe791963f9a762d3df1d8958d623084212c994fe640b8c91192a00dc8a693f8a7130e749c4536f993257a2721c6d31c85382e25b8e0aa69719ec9a550dfa1be205a698d04b1a623dd2961c823029a370a801d32b200549261c88dcaaaab46a49c8563d8e120ebc7b151bf89e23a12abdc82308aa55ea82bc81709f23912895cd0f1d9244aa8adc8231f52456a91dc52b0e6e1cd2a7cc8231f523a6a726c8191ece21347264e79995a39e479c524b838e492a9a3c603268d390e721881eac670a941b3835aa88f205c0a28faaa8331ddc36494049cd30e44734501d9eb619ec71a56299db6) (ReplayFast.packedGroup 6 0x422c6f38a8910363e1c84992c52b3e417c8208b3f2132427c74690a305b643dc2358c190ff6472490d89b9147a54ec6fa94c9152655c4a1e952d175a55bc6cc8a29010e58ecb1b927f1f2a40840738de09b33207c7bc8b3f16a6420c89a8b4716ba535c5cb8ba91b3242ec8ec944b156a08a4a75556f86060ebc1c88387010e55bcaa793692249378620794149e3f20943fd8709267a3ac475693df1e3e208c995846b0d524e143ad8f950dce3782a3bc8250ff617e42e6954322a1567eacf8de2ac7705c40ba8173204232dcb1d53dba7b63ce298dd31b10460c3c1c8913f22614c2e3af930aa59718543094f45a99237b47a28a29259628f271ccd8f1c5d4c6e41183d7263538061698ceca1ef0b7487b518f87560b4c747557d87220b4cabe5511aa2238b298ad48d172d3f1652291eea18717e441253599bda491ca64509ba992426a704c82507ae3822b29c2d32ca5418ea6b8f50a68315143fd93409a0f420c89a4f8baa923e2a7f8cb471fe13d4ea6495109fe356847f84f6b90460f5c7b5529d90460f3c800504d904a12dc1eb904ca4d32094b228fcb1e2b1c8486954ab8ec238ac7be50cf8d8e433a9a0c7152681432e40b8d63226648bab0bd6170d0226948658a291bc5548e79095230f8d53ce40d8a8b1d7653caa45d5310d0226e27c5d52d1f16522a716cebb283d578e53a949e9b13205c7d08ab5144e3624af194e89cf712d4257882ea34b059440e9615234a20943fd8e7b02a2205c0af8819294638b440d8fd11eb6328c1d794aa9cf7057c40c815102ca207441291a51ad6396473d8f15102e20743fd94a3103632246438c8525b649a4367929ca4d30abc23483b91e214a7686794209e2b35ac0a8881702be20640b2881d104a1fec73d881f1cb24694a51881b25b6027426083af2bc14e5640b87a7272a476c78a8d689cf705940a8881702be2064412881d0ff64694a5196151c5a206c6518c9f1cf6151494e882102ca207441287fb02be20648d280e702a2205ca51881b0bf25154254957f1c060a64a6a4e7b9ad620940b2881d1cb21b3c410871f0bf251540af881902a2205c3fd91a52946206cb0a8e2d1946327c72b8f5b1cf61fec1de83710eae0ddc04387610952030493492ff1c0539ee04e80d8a1a311a486851a582a2205c0b2881d193e021c1c8958e9b332efc5dd91a31b324692acbc0e52b2d509e7c28ba317514fae9f59426a53f021c94f53bf8952021cabf810b04164efa98ed31d104946ae2359206aa0f3f2c261959a9c6b0ef43b8809d1e31388e40f84691c45594e41184732ca535865a38d609cd72094a698e6aa827051498f4d89a43626944dc8ab5102e3e8451394e91b123acc54553e784d64f9a695c4991c1644fc69552919fa24ccc948555b8cca196c74a4d2b875e0c6c90c50358ff64702a86c3af2a1952c62cc94b0a4073b6cadc53418ec249527a7cb491e9d5076184941c9d630c0c1d792190eaa1d3c3ea8ddf0f021dfc41193031d624d0490187530e8a0b2c16e82db206a1aa41d7881d0faa3a147da8d2b0482556ca098e34a06b3c2440b541381924312758c7550e9e1f546ef877f0f024c0c40e88230ea61d140a68163102e0e4475882cb21ae46fca094eb1860644c2a09cd6d21a54d063f287550e9e58847e5945527213c7e9ef8f5f08d6208aad6cce32b5946de8db881ca19f1a8486754a19036528478f56159b3e058440b9615103132be40b8457195d442640b814508ba44226c5cd8b26814f1e40f82d3278d4e866f191ad1451508615684c107725082934c20b24d148e651d92389fe354b4a45933f16b9373e6e788971fe14bce1d992f2a727205c11f93929b0f02746c354119f365042b26c14d047e08e2b0ec11b083d58d626082ad08d20f1cb1a961d2c9a384ca3d8ef527420b4ca098eb107563f747f78e6f08a60fa48a28165206a541c8d58d631cf6026c7a9837d06c60e5c6838f7d1daa418c9ac4eb185a64e841568469104a074c75890c2a8270ee4026809d28254d669ac8fc4a7430b4c26093a1104a0f1c156964d262a0f9c8c753a1855a0f1cb26947b1dea11a470993a10772013404e82d305de32d417e80db04c209d470053a1a7420b4c1d58e389e47205c22b8f22996332c4a3b53a1ab6220742a787fb09824e8440c868108d24fd48358e571ee6515423484c1055a0f1cb26947b1dea48cc70983ab010e09547c681f70412418c70082fd009a0bbab28c3c708d20b1cb2853bfaba207a2700d1dd1fdd430e41283d72186380283cc5a520f1499e41190d71d5d3b7e1c88edeaa03039ca80501990420f1c80c4f91903602747c8887d24cd540ea2a8f5b2a0552263018de49bc7378ca6e9489277e421a67bcd0319ee1052994c5ed259549260439248a93f5444a0f94bb230f3aeca3e53b58722438a93bd277276a1b828f7d4dd248e375ab2bc3ab192a0a84b2b5611a1ca359c0d39042a4ef207c1629276ab930c0c910523187b20aa4918564d88d259328e9cdd723a626e27b2d141102d4d0e9a1881c9f130c1c25b94d3216d388e15683b91e214f369e682ff1dc54f369e68e229e23207c7d48f111ac5415e3379056a68744b49a1502f8d521d6c37050f5903e1dc487a547d9512530a719c81b0cf63dd28e0c81d0a9e3b1a920c46b2481426e40d8a8b1d762a4cab84dd79bae))))) (q (q (q (ReplayFast.packedGroup 6 0x486c3308a890bf24c94411846b10420f1c8eb8e75193a1fec40d90451d664b44a7e52e99cea327482286610bf2208c0ab815f2abe50747ad95d32b354c962a294ad264a26e49c78a3d148a47bca5692e92a314c964d28f39264a2d1c7f88c1924da2eb451390cd1e4a517aa0dc3af104611ac41083c723ae39d464e90450cc217e4a0d8f6b1d72557a7b5c82310424cc489f8eaea9fb51acb164e7f8e3e4dc48968f458c323f42a97cb3f103e2d4c7bc952eaa33486c4dc8f392a323d147ad8e7f134944667ad92d11f7e15449ed55a7810e39a2a83ce751036541c8228661206a3272a83ce752a0e1fec64e5507904611ac73a85f92a0e3d54ad3910f223253f473a881b208a208c7aa95a70b0a17e497e86611ed605847b7955f0aa2579c30c919b27da35c4ac054fda9fa3d7a88cc8231cea17e4a8395a7221e44644105507a08a206c73a87db0bf2541cb1e9365208a541c3d38585075e208cac1881f1cea1f6c330881b0636544c86d958d237e34a471b8d5121a6148c8c053659eae4d943c092cb1939541e4108c9d2b1a208c1e383af295a4114ac1881f1cea1f6c330846b0bf21c24a31875b23ae541c2618f5b25a23b4c7e88e7f2abe15447019587240644b41ba8e251f6a494aac6c823078e0ebca5690451cea198423585f9096e475c769959b2a1a3d6c04c8fd12332563486b52cb8b0a198497e958926064b2a822ce75208a1fec64e50459046205c822846b2869411664e8ba3208a2e3c41188172362207c7bc8ab514524a6c73a85f92846585c82f904129c22cfc5a9943d2a5a2eb470e8c3918320e44181881b1c2a2fcc4108e991f0e2a246f390931bd24a6474690a329be30048e4854f247e41ec9928b4729de43346068c0f086a10cc8e784030802021c83051cf904639d42fc90452846206c33e8e151042300470e8c39171e30645f98ba3102e05148d8881f1ef22ad4514929b2c2e417c82094e1167e2d4ca1e952d175a3a647c38a891bce424c6f492991d1a428c8e4923f264a2d1ca7790cd239e303c364906b29be4c6c3eb846b200a452476d91eb09864fcc9348eb50f0a44828d8c30307560b4c90c4e1d9046205c0a28eaf05b60b747c451eba656207c40d94df0cfa0c0c4118817028a11ac73a85f920d6153c1bc877720f6509490e901f23d657bc9eb85cb1c39385640b814508ae56e2a11d04506060e4474c8b8f156a28a494d8de7167e30044118817028a47242358e750bf226e49e383af193a509470091311bae3de4a118b5320be532460c926d17e638544118303072244c416d8817269e3e2270acc392a6e4f8402581a1006e385476f5045a08a39d42fc91b11036537c4118817028a49b441086a90fb60c0cb2993df221e4e1ca91909d2afa1c3439187252656207c86c86f50df6556c76395c5230143667c18edeaca70514936882108d640148a496531db64cac40f90d929be208435493d30e46533c76f50d9a1b21f6c2fc96451f9635243c090d30e4642446928e86a7a743642fc93651eae4f4c3c09091274e3494763955b22f1411640b91b11cea411440f90e9193946c673a87db1046205c0a2881b0bf24d3c8d893df07b6443c9b4918f27e652e46dd94cd013210f4a2182a5295e54328d8d1b110464f1c40d8e75102e0514936882108d640148a48edb265632742fc8eb12616518c81795df1d2946c64118817269e051475782db1f1147ae6b382a523d548fe8e094df134a17e4a6490870c1e28f491f92c927ee38ac98e4e75904a0c6c411882507ae12dc73a53e58eb64f926d6c9a51be94b2e8a08523259636b2acec3a92b39508e4dc90332a621514a11530b8fee4c2a83dc5ed0cfa43aab0bd6172485508ea118a3ca7b720843d3859f0b42348a7c8c4552c5d56f6ade8f90aa6f2e8c7bd909529c2425c84f8e8d287a54b45d690a7219a535c5ae95b12a6d32b66568d3d27b5580664c8c97192258027d1c09d075e3e8a866cba3172e433483d5477875e0e0aaa4cb53103e5524a3b52f9812a0dac97c5129a25246c275ccf5b2a0151ae025946b1b25463e18d831f1bbd436638790d8aa2b39b4a67562d86060ebca0a51bd954246f454f526b8722021c935962ca9fb208c41287d70bf21fec7b78fc91eae1e04981562d810e58b4773507fa396481aa3bcf792a593ab641287d70bf23ab298dd31b103651dc83f94fd1d9e208ca739515231d53f698d907f103e51dc40d9515072253f2a34d4692b7154564128817104611ac28385030b0a19843eb85f91d9e1fec934951523821f843f1859f1c563ab4887931d26560dd47ca8d6d247e3ae476d90d701121d643af811f24f640841108ecd1b963f9a83fd07f0756463423b882305a64a246d99218a0ff41fc1c894fca0ff51dc40f85070a06206c98d88250fae17e476787fb2c4649a426183910606208c235907f010e577490e95e8a8ef51dc1818e01104551de40d931b28ee3c7c64e5477a8ee206cb118c9ca8ef32741d7931b104a205c41185850cc21f5c2fc8ecf0ff651dc23583031a2649a4261921d2a324b442a8874f26393c7e40f881b263620943eb85f918723b3c3fd9623075e52b478f8b8f07220c0c1c3882308d643dc16d92c50b92550c2828def24d25414135956b0986358c90e8ccea58b2e8c74c881f06060ebc1c8838710460b2c7bc8b53134a) (q (ReplayFast.packedGroup 6 0x206c87483cf2b523abc16d82dd06f6546aaa9d5c11042208c23583c72aa64704ab18e7510364db4ae088211a56208a9b6c8250ff64db2826cf5b04d63f428e0d5c1104247041e38822a6df325c9b751c1a382205c41181452b82208422b846b1f2947068e08123209a17e4ab187fb0cc209cc79592ab2b822084411957508d632a481f51c1aac639d4795904d0e2a0e442fc87fb0cc25704410881b23821f94a90867d0a6249bc411955f25de11ac7ca915d06f638041f493229c03021c1a1526fa7be0f249374f2b904657044108f2b1c024fc40af8157283938064118e011e573cac411846b2ac65704410830d06f60c44ac08e9c9e57208cae088211e56048c235839120fe09cc6c94f2b86063cac13588231036558c82687fb1cea1c54ae088212a420e441e3846b24013cae7958823209a558c73a85f910361f946a993ef0ff63dbc2a8846b2b82208440f8eb30e2a54841c886c9078e19843a28f9128d63d6c7e8912d1a8a5432795c823209a558c73a85f910361fec23595c110421c54a908391078e1984aaf8f5b24013dbeab1904d1cea17e440d8eb30ff61c54ae088212a420e4441183c725a23dbca35c46b23ae51aaa86d19f2602475ca868f2b2a2d48068eb95012441354e41195c11a5620827a3cdd7248e3d1a826c8252b8220841878497209a208a972cbf725c955d60ad8d9f2ae942be5a9881f1ef2427aaa9d1d72aa5468e5dd91a2a61b4c3485752e5a61a301a84acbaf177d429e5d690a6a1272eb45df4dd99bb2424a6f3cde7212955266ec90949e9730e47a54d7f987235fa7c9cc391f2555b661d8f4a9abb30ec7c953cd8ff62092990cc932641536e64394da9917322c95351e9a3d220627ccc4671f313e467c88822a4db05149365171a2e24f32b2bcc9b2cad5226a44881c9abf357c6ae5157990a455a68ccd192ad940d681a881ca96352c440c4fbf9f7e207292cd25910455946b288822a6534ca440e5029839640a292ecded24b9397622d8e5ca173072c85c528f879a4a3a895c55322553e2e7c595489bdb378c6f6503f87220c0c83f526ba1ae462a773c2412491478618891e0a9bb48146b14d9381ce012c6c95553813a554ca8655c1ab82208a7a3cf4729b93a3674690a49c67027c71955c19bee57029b6c8250fca4db2ae0d5c119393f563d88fd4ab83570440d8e752c460c3c1c89130ab83206c73a962305ba0b6c7c44ed38a9e19f48a04fb9896a09dc7dc5437a60650daa59c761296547a608c81a725c139d64118e7523d23b4cae083c710420f5c41283db27be3b9c354926b078e20841eb882527be3b9c35086a70fae161481f85f907b20f6c70892ab25ca354c7ad867d0d0e19e4900881b0fda42d49e18f291c3e3b3c6e2881f1b063e72935cf63060649ac88f834f1f1e435a972c66107ae20942fc87fb1b6a4b9488755c1902e208cae08e749da7327441191e907ae20942fc87fb221e1c7c7698721225a4f7c1e388210fae4fcc18f921d1cea09aca8085850cc211ac0ad8ee70f4e40fc3538d131046570473a4d139a26349c821919b1aea363c2e0961125c13b4e73a88232b82205a8f4c8231cea45dc16e82db1cf94ba666e8e2e99eb0b6c67a53358e124cd27ccc4bd1f31405e7369016ac8359046b35045937240cca988545229e28f273acdf71cea206c822866125d240d41c8830323d14ba68228661103639d42fc8823193a1fec97e92e90fae3b4c86e90f924d23e244115269a4d239fc7af4ed39da6411497485851cea1f5c64e87fb0bf24bf4330881b266249a4a838551263a434c9ed8f4526e1541e73a881b208a4cc4a838c9d25d21f5c2fc87fb25fa49a460c84c3187219842c28ed322323a645c78eb3156a26e49c78a3d148a47bc82f8b3f0f4e2fcc6f3921b104611ac76591411ede58941d78d230c36443c7568d6d26e645b44d28df526b252b48f88119180211ac6c591f125e2047ca9b8fa916a53d7e2358f6f2c4a443c7af53319cea17e482286612a0e32743fd92e90fae161476991190f4e206c97e882308d60f5c99885512a02434c6918fe11dce3a847368d8f1c5e126c21a8fcca66311ac25b830707ae327475992fd1d963dbc1d78d232ba635b48f8811f24cd3b4e73a881b208a541c64e87fb0bf24bf497480870fae19844118ed31cea4114a838c9d0bf24ba40438661104612dc9988497060e077482a959b1eb6557c1e3846b28d240141ce844f07e24bda769d2691cfe0f1c2358f6f07223b4c802889d28e939fe2a8931d21a639fa769cf6f072251a2974d507104250b41d792e9096e208c2358821078e475ca838e75193a1fec82285f90cc23b4c0ab815f1ede557ca0e8f5b284a54046b3829926323c74a0d4ed3a5d212dc61c882308d620841e391d71802541c64e881b208a3acc55a89b9271e28f452291ef167e486c7698545134a37d49ac94ad1b1620847328bf513724e3c51e8a4523de417c64e8de71d322e3c1c883031c020e1c5a98c192a6d3b4e97484c3104611ac41083c723ae541c73a8c9d0ff6206c8228eb30bf258949688e9b1e1e0dd4a35541b89861d3c7e5546ba8d65722974c3af10424ba4a0d8c391042208c1e38ed308d6475c60095071d322e8c5c78e75193a1fec40d90451d663f9455a89b9271e28f452291ef20be4104a708b3f25323a348518e6517ea) (ReplayFast.packedGroup 6 0x516cb119539104147868b394031032207c4118d7f1e1220940a6824523c241a486b925908ae2084b118e4f1f624eec7474f09904635fc1c88303029a44c416d82dd1e114e869d08818a5574cac3648e509aff208c8288c9d102e459ca018d7f0cc2206433d88250be628ec513929b1f4247dca5d8d5916a63e1c41192ab0ff645648229151134a53242a985510e9e371c98e910f2ae2208484b90af293e35fca01881922ce19ec41285f3102e1fec8a885510e9e154c98e8821104608b4b13549fa6ba2cfca1e8ee923a22094a018819075e207c41187fb22ce17cc33d91510e9e443c2a88553263a20849ae8f7920c639945fa87530e8a1d248ac8c0129623a641818df721de429caa582dd293e2e8c8498ba9297e2e3c71884c3010e46a49ba921d2c86553aa4fc5f3103e1f94a4f8e0d21ea397cb148f2c9dd3371c89a8ee92105589eb1395a89e17208422a829b1e163882943c393059636ba6bfc8231afe4a1c1c8830321de44c416e9554a673207c36487af0df24ce2943cd7f104643bc79d9286a6bb208c165935c9aff500c4108819104635fc1659057102e0b7416d88250fae16148b39555193a0ebc1c8881710324a1c6b696271a46088c1138cb7274652dc6e6805f1b8135fe1d7954aa46b3f64708831f2315459e6fb881aa9eb53d44114d979b2e208a676cdf919d936be8a290e0aa232e3ca5f9510aa4b3d5ca9251ffa3fe36ba721ce43103d3a96b138ea4aa73206c3f29539293e459a841c9b92436420a824cd8f240d5426a988e2ca02b208422b810d202a46caaecc2410372383c9908e02aabb17e48a88db91045341e02680e701b94f0607380e527814a0e9418816a6df269451d88191372486c9b7923929b2341aa87d50f203e557291cc9b9247228ec40c8df52bb151b6261946d2a124122aecd5d9246a4ab27d3c3c707720ab423493d91f4e505a752d2871d4953e6a7c8822aa67209424d81c72a6541d6a2a864520e953e623494f8a50713dc941513d88d20ab49e551299b1e44a29d0d3a1247244f44d25093a12635fa6eecddd284e4252923d5b1103535ee2d58d7a9a4720843d393d5246e348aa01d5c104d6208c0ad8e70aabb5574a014d7faa9a35fa6cbc3cf26b950464108309065e5044a0e4d7fa15251349868d7ea53b4e4c8a54fe99fd24feaac2c7fb2b0935fe6df8d7f253942ae8d190aaa38b36fc7c950aba9ee42c47a58d811f2636466df8d9121564712a32d41f28ca38b2930d2611b2e35927a3d44d1b7d55266ce9548a9773564aa4547da71e3562716cf531c5a51f4a5d5511a17a32b4a8850a396a6207ca6090a2a117422c7a3905f2992491c6f653e99e9e4c52852d0a527d2521a7bdce8327ad428e7bc9062a9af3de4a6b50a79d3242927e2d61502b63dc274fd2611d3d573e53a95cf24b9521618e81c529093dc640e87fb1ee1536e647814929b5322e6428c8aa71f48e49c78fc49b23304c6c84d7f982235fa6dfcc111b2137366e68dbeab432d24ad0556d983255b27a5cc191e95521ea4390a6aacb559485150a5a90e42926f6cded1ef55326a648f7aa91b52347a8526da91a2e62a6bd4d7173140de12a8241206d405e78e878d202d40ee12a903aa2cf459c9364ef19de2208aae7d5cf2875578eae795e2a643326c990536f99224dba769ced31039371e6e389b9243637b26e7cdcf103d455e64c91569a2b345468c55cf9e8e573a74fce9f1ac93c9e5278a5121663c9a966c11b259942268448e9923453b068678ec09e8f3d1c9d04ca9992e324c08c91aaaaeb1824869530986064c22795d0d71d1d3d5e41287fb1ead49b64118457029a40147a490f524da2062b20cd752c8152ce36494b29f4f024c7d3536d97463a648cb55e3abc6472492e4e9f8b1a3a7a7c0c8251f023f4aa88ce992a993cfe40c827309823cfaa8dd36922ed3e064748fca9fbf1dac7ef4fdd855a3f7278cce0d281557666f68a92aabb0c24aae5655a392205a997c2af1d113cf61c782471e79393e867913b20f2393c997924c9be31db43b08e74a93f206c295862d2091376e0a68dda9b4f2e8c74c8da69bb7585499954f588c6113c7f74ed59daa53d44175057a0ae205a855ce6517e532b674c8ddca4e749cc65652c794ea289c5448deb1036205c96390aaa4bb29d45138de314fa205c92e8ddb283e49cc53a949f283e32b68da8caca2970c0c254962b2296359a7b8c6031ee142368468e992345365e6cb9072a30f55c48c38df0a2b315143fd91589f330eb47cc528f82c64a3a996c267037213041d7932d2caa02746d995d91e323b8c103811b1f0159561339654a3cb1ddc36491e4a0b31f8c82c4e679cce36da778cef11d06401289ed13d137139ee73d90b6a87750eca8d9511246a497273ac30328ed546e716943aab5343bc943543b95122a4c40d941f2876527a9d0d08b27414bd697a8d669eaf209438f8f56a25344a46b1544f81060dac1a45271853249c2ae6c08723994a767c98d809b4b36947174e19875e52b299ad531210e26e499a89a4a5eb0a9497a55539372486c92e51c1877a1ddc7b14daf9b5e35a2ab1c39121ae0e1aae0d5c11042558c8e088232aa6207c1698e192b82208441191c12aa6207cac1881705a64a7270cce1927be5732aa9d1c12aa6558ca2790e91049513eae088212ac647044119553289e))) (q (ReplayFast.packedGroup 6 0x51044dc95cf2c06570451d5333903a1fec411867b0fca1f8446a84c31f763f44999825520d6205c334865d203e324464b8081209e0394acb80bf2a563ed43648e95267a39548cf900d1db63b44736940b20320ebc1b98cbea03f20743fd88d50cf63f4412a9333010e407c1c891cca03f021c80f881d0cf623543fd933320d6205c9948fd104aa208c6b39103078e12a477a810b03d2086466a82131c5e11842339227017e529cb095103810e207433d88d50ff641ac40b8fd10cba19a412a8fbb0aa24b2485b882127aa434cac48e2b1b46440c8bc8e6d29e20b8c770517987224a82664d3e92152369c66454f19d2a1e9c86a501f8fca130c64a8c9b2c5941ae40e867b11aa1fec7e882551f76154499992c9104641ac2d886690cba16bc99e901f192a326c7f5956110421b2474a93d529e21b7280fc81d11aa19ec3fd8fbb26663f4412a906b0b6219a432e85af267a208c26180871fd6407c6b386c91d2a1b748bc86db1cda1d8c39f873b2a564a84a0580eb01d2129c25091011ef54cf6040904f01ca54ac3648e950db541ae40e867b11aa1fec7e882551f76208c85b84c320d6207433d88d50ff64cccb0090b711aa20743fd92c90cf63eec2a890d3267a4ccc36480871e923b6c8d7874507223b7c88195f7299d3d263f2882311aa20743fd867b26664b247dd855121a654948938fd104aa407c2618f49103a19ec46a87fb266642dc9648fbb0aa2434c7f587e50d923f4412a901f1046130c6b7858d1ffa53ec6e88fb50062507490e8d671e0a36dc6a091af0e8a3f248068d571d2937466e890e7201646946db941d036248746b34f499c5635948818d7125b60abc043962d020e07a466d814b22665074a66506b904241ac08684571e9257ac40e808101ca33141ba9378abd757ac64a9291006e32bc79195cb00f646940a59128a0d7207433d88d520d61fec7e882551f76154499992c9104620841e3810d08ae45bc410810d0aa219ec85b88d50986020407295972a56331472086c91aea3c7481583711cda52b490f4e419c821b246ba8371295a55647678d391dae38342c68e8b2855390672087fb1f923fdc82a8399073a0eec8c2516fabd632549488037195e3c8cae5807b1b6e44cc2c6916eaa4b42dc46a9524abd72084254911aa43f5564a158ecf243d44a68948db69f4f205c46a87fb0cf643ac2d285a90d9242dc3f284c308ae3e9c181962d280248746bb8f492bd635e2ab1d0872a622694ad589b8a30b08548c250b79046130c18390b7039a072cab14e85849a041cad681e919aa084ca415563875e558a9a9d3530eb62074ad786a90f4e1f8c3f088d51d0a40bc6af8fb50dee3a546ad93dd24a619d47df80ed1af53bde41088171dee432a65accb5194d5706a0195c11039459e411933f860e0e4489882dd05b63e22a1bd43710393e2e7c5933f2a593c262a98f96ac9721cc8055411865a5042664d0ad199147167a591c499933d2ca2691c5a38a3602662c54524fd48f691e9065198a332493f4ca7994e0bbaa7fcfb529fd500e41192b92806414441154038722500c40c964b1e12459c6bb88250bda208c6bf814d048a40746fb955722d2392c261809f060658ccb16808722c9592e4128f09103e35fcb25916710460534a018819048a40741c891e106064aac6fb8f8708ae4b0c1e390ef24b23e5416e8e75075e50943fd955d2a1e500c40c8d7f22ce208c0a68245203a209478483911cea1fecaae8457078e3e542308467103e4b0c9558db9272618b441287fb06060ebca128f3d0bda091440f9403103241e43eb93732276141480f8ee91dea207c8168e3d0dfa0abc97a810927fa402420b81af1a4251b29c9ced927265902a87ce0d2a1e20943fd85ed048a207ca01881920f21f5c6bc94b322761e1c7159472aa1f3b64a878df1253a4e74086907725013e1e4118d7f22ce0534a018819048a4074b258f09104a47846fb8a89103e0e449558e9906062e8c2f68c011f0e20845f990791cea43841d794250ff63d5c16d955d14524bc4a0188191afe459c411814d048a40744128f0923c20e4473a87fb2aba28a4410930b0bda3d5c1d7907917e637dc544881f25560c0c6dc8f8714764e846ac92852472347c78487fb104635fc6dc91670bda0534a018819048a407440f850723824ce482c91750a521f848ff5239a4724c2c2f68f57104a1fec83c881f1c625204930875b270a149426187e10b4e4d8c730836d1da255442828dfaa47348e4753924ca5e3383497894d91bb252cc6f8924d11b6482c6b6810121ad376640f8f7916a62cfc51d8dd91046053494d91f71ab24a1484c909f0722269484392ad2ae250f4ab2936f1046488cb2680d526e94dbe9b791d120c6424c5d494bf171e1aa43ad8f831dbd35e640f8e0d07222094774902d09fe14146b48e2b1af2377c95e87871f6a46229b9c8250ff638ac9b9931c9dd30c0c1c8873d0e8e377c7c087890f0e130ca67921d257948e65d18e99103e592c7bc8b53167e28ec6ec9099213e2e3c9b38303075e509490d8245134a407c91c93e12ae2269441183910606438416d83af284a3a645d1881f2c963de459f8c01029a2d4c5c7952f21262ea4a5f91d11dd23ce4911964d26ea032467951ffa3fe15928f0c8231afe3c248b3814d28062064122901d23c2327441285ed1046) (q (ReplayFast.packedGroup 6 0x10b47db95a51dba489c9298c9f29a55476ad691d7238d40a6814849b102e093408395f1028a54742438ebea7af021c2398e8f0ff64f5c02b86032c164fcc08c92411e3a12a425084a72c323f2c41093df0f0238ac78b8e2f097a10b47db949927ce4b44964953b102d336666c8cdf1db94b8697090111b3e4132920c6030ff611cc08c924104aa09046d4524180ae326c64b960b2482046423980570c06326c64b810b2b960f1c21392d12bfa106433d914f0552450481c92d31cee383c945524190423e0438f8721256656b4707932307b60f649458f33102e4904a9d91372a053cce30192d12bfa19ec8a055fdabfa3ccc6cf9036a7e73a3c3fd86032c161d3c7c08ca910413a3e7478822a767208425492b29d1f0ecc1698e8ea56f389c95b53d7a7ae208c8fcc30323f1475e23e848525654f5e9eb84770c06582c3fd91d70c0619f4ae087fb0a9e40e4043811908ee1c7c39082ad27664f7c7758e2f19ba07cc9f981c50386456a9f9c8231da641bca9d8816a7670ab4301867d2b821fec2a7903927ae021c08c8477276656b420c882307b60f647e293d70ff6180c9d993f308ee550441084bd09621c8438f831f2b82021c08c92b31c1e4a2c769906f102e3c0c726810708b611446738d2125d5475e8a984b727be3e048eb8820a07309541209038a5d7489c9db528b845207149454e0f99b2383aaa0cca910454f5e15695c1010e046423b86032c164f5c20a93df085a10c4aa087fb10460e441eb82d325d60f64ac992a7285e48d4645958100aa3c7467095ad19ca445aaa0d3df010e180cb0596192b5a095412090352a814f8e8d493e2a5cf46a49738d62aa13375c40c8a3b1f4254228c3d33b102d59569399655230d582eb058822a667555440e560bac16130c3f29333103e0ab4a6683ab08d20b4ca738f1326d24f2420e9163199a3a6ab05c4c30fca4ccc40f82ad299a208c234960b05a63c4c9b454cd863a5332666cccd194636caabccc9b192e55e480952a187224a828ddd403276a46ec14991a8a0630a4c9da500d84820e44ae64f9984de3e6296fd40303864b7aa6ed1a929b9383e66f81e8a04f0d941cc80870d92090407583a9204e52f470786fd1f6a1d8480654bd81d60e640624ef186d20d9477851b58ff64822975c46b07b64baa8ded1bd236a52f470684f70bb640c2a38c1c328e14abe8de91b5234149ce53a957124e6461aa3bc2dd05b646a486b8db300f64c42733c8192b5e16647335333a666208c3f288d509860c0c1c88087048251dc79d83af2262435c16e82db07b6058c0e195551cfa4abc11c8819282a3d6ca9391cd22b2205a999d3332ba6205c12687e50986021c1c895272c5a54ec41155d3aba6208a907c2dd02be483a769c81d0ff63b4aae9d3331032574c1658cb4aba7235440e87e5075e3d8c3fd8ed30606130c90e95d307224ccc40c80872ae637d408c962d1c06012ca8091cd21423d6c96882551fa21544896811f1ae23fa26fac7e517463de499988192b8229d455a8a3d1b3a235440e83af1ec61fec76989b9271e423caea94e1167e4a6474c921b0606130cae99573134a37d4af18d612aca1b2490e8f390722021c23590b71f5a095405f91cd26a6380a7d6d3331032570453a8ab5147a367446a881d0fca0ebc7b187fb1da626e49c7908f2baa538459f92990d923de418184c3243a574c79c8391010e3a6490d846b216e2e8c4d28df52bc63584ab28fad1032540488a904d2c2a4b827d6d3532c5955ce36488d5103a1fec769933310321f8426195730a8a1d8427c93371f5a16849688e551c56566ca498fdf10414d4e903882126a62e3c40c95c114ea28f46ce89b9271e5754a70921b134a37d4af18ff126da3004649953b19524f845138bf329d233227d2c3af196a3e94235831d0632560471f8e9d251220849fd86a9230532d61c990dd226232d46d955c7903211ac1ed811f02ae571a659c24d05b600dc878925321ae44cc65994c6996b055c7b65333a6663272658c2ad08d232c465a9252ab9b57348a5564b9f6a205c126964b2755402e40b845d007a402a6f2c81d0fea19a499d56018102039405f5333903a4ccc2cc8817049a23543fd92c90b4a38ac2d488230fca1f8426180872c0215146f2865f0cda0e442ae855b06060ebcae995272c5a580c08386c91d2a3eaca49879f0db55806043881d2666166440b960107225772b00c087103a4ccc2cc8817049a58042a783910eee141c33d87e509861b24b168d77075e573c9cf80cb0a523c64a0b560191aa20743fd92c9266616947158599102e16a441190b70fca130cb008b8f075e50447f5875b0d92021c12695890aa241cc1c8962d1dbe46446bb906aa8232084b01922f2822574ab00c81d2666166440b88232c02580c3f28e9917462074999859914524a6c4d28de320be379c55a88171fd62cfc6f489b9243637b4a70929926ce3de42618c01216e1fec46a92c90b4a5804a96881d2666166440b88230fca130c5a982ad07724854a0b809926d24f64b16552da87a54b49b695612536378c82f89b9243637b4a70943d2a5a4db46d394bf2c5a47446559440aac33724043824d0b52208c9f090ad1e9636047c98dbf289a2fcc1e3810d08ae55842548cdb03d254949b987d71f4d41ae706900cac072084254911aab9f0e4405f5441a436) (ReplayFast.packedGroup 6 0x5344128dbb1f66525c40d4dbb9cf220647d088171b765184790814d28064e446618fb31035330e40b8821021a20940a6823f28a249cc9ef8f1d198536eea3088251cf220647d08817029a3e04b058fb310355186a3088250e123272790ce7910323e84a3081c7038607144128f2121ae36ea790c1c7104a06e440d960b1e424f7c0e281c328aa205c69e8fcb1042043422b90cb269a33ac8fd53b7a76e33f47404d3d838e34f44125461860651844118e7910320e449848fa1102e4e247798cab1c2e021c1a384a11e720d2467d959c9e4f434c79a559d9de632ac70b921d097a567479353099cf22064a30839110464c240438ef31956385c1a48347094239a4410918b1f42205c9c4940321662944527914d1932524465d803102da05a4a6e8e6d09424e240a6823f03860f6c9c69003198e32f48328fed103e1bd4a15876124255376a6e83d919d63fbc7418469204e207a65dce7910323e8440b94610722208c0438ef31956385c1a384a1271208fc7798cab1c2e42cc0628cbb01e241947938e831a163434a2b53099f42205c01e8ef31956385c043823f06064c240629407094e128465d80f120ca0eb479354619cf2206404394031f42205c11f94611cf220647d0881710464ee4684546190425184a3881c51dee208a684cd092a66208c73c88191f42205c0a690511a7a206cb109390aa6754cc1838824aa6754cc04394031cf220647d08817047e42cc5288a4f229a442c0e3849b10464e2473d8399253d442e73c88191f42205c88593b910454a7e94f834719fa332c79c510b9a12442c69e8e7910323e8440b881b2c42208c0a693909a7b51540dc8d3d1f01442e04394031cf220647d08817047e2084a309471038a3bdc4114d09862639e440c882323161c54a99518b9f42205c9c4814d010e500c11f918b07220b7416d916b29d646a46868d0922163c9a684c4a103de34241a34e799cf2208a790c82528aa06e47908d3dac16206aad3ccab1de6569a9b0c715104939e61c88e7908d64d840438ef31956385c7e088251a7a582cb0d9455038a51647798cab229551664109459068e58649ef8ea89cf34dec40d561bab824d840438ef31956385c7e088252c16472440b8d3d2c3609040ad8e7926c249c441080871de632ac70b8fc1104a582c2358d3d2646293c0c2824102b608e2991d32327be4e2c9ef92711042021c7e088252c16056cada91f50c064e429c5d47f27160c4c6ef4e799e7239e473488210f4e4e443018dd51b963e04a2c8781240a49ac41086a71a9e38ac7e78f37268a07ca6eac8250c063754a2c93b6a3eb51648fa53239932209404393232c6246ac67f8313283a2084a3f8f811ad655d46ef4d3d8606472440b8ef31a7a57041209361010e070ca3888210f4e3f1c8918e79191e321c6558e171f82056c52793b71a06459c6478c87030a54d28b3d32327be4dec9998dd510353f0624d8307068d3f1e0e1882509360f941838fc6a2472084353811f07b6448c7e09322ac373bcc9b08cab1c2e021c0ad839b2c36459c7b690dd29b9459e9b0839b21e63ce27e0d2291f9d4d869b08cf51f820b7416d8e7c9f834dec40d90511f824f7c8bb4ea9a1ae457267ad051104a36ec67a82dd1cf94d869b090511d514d8682888249d533aa40ad95beac131154b044ea9a8aa1c240dc881b2c163e0441081c52b6d49ce301960b1f953fb61d38fec9f832094b058fc0ab7f090413582389f833f4ca288fc09cd33bcc0438cab1cd15376a0e94dca72f3e8440c4c89991e32241c88df9075e0e1a8fdc3d123f532366428c8d272d4c5e7da803d262d49e61a391cd199649e2b2aca752ca945ce8b995bea0a341444114f539ea649ca69bcd371d51464e8689192a8a32094b0594509987330c80a4dd5904a582c6ea527d904a1f5493e936099a32094301960b0e121fec7c050df902e117486f4cd599aa33449c651f9904647e4411916727be324c6719403048211a41568eeb271a33449744ce39926459c9ef88230ff63a3c40c86032c164b2467186030ff64b2433d8eb32282528c043855104aa434c9d94ce3902e338c99f949a99c7041c41084a9010e461c0fa8ce32365324e8b393df10461fec74788190cf6180c64b8c932b2216a41168fbb1f7e4b242a8825521a6021c41084692c06109c25488171d664f5c7175591a2ce4f7c41187fb1d1e2064301960b08d23a6c16c82d12b2246a49648f15230e583c994881729364bb2b07c82308d2021c8b393df2b5a4f5c717549ba1a61c847c0518784aa09348c34f159e3a12a47e58f151041459e3fd960b0c0658644118e8f103219ec043916729360904b0792b328a206e40e1822d038a1c7c3909137281238ac6b594f8a9373a3c40c9167010e1fecb0586032c324b24a4d85990b4a205c12681072be256b49eb8e2b238e3f4aa4dc6030ff63a3c40c92c922ce021cb0596190cf63efc12a92b32b5a4f5c8e394511c561634a4d8e2703d256cc95a54f9a6d253e2a04d60b0b1a4adca4d51678ff6180cb05940322ce50249648fd70e3e1c847158611226e575a9ebccd519a207a2747d5c11d1e208a8e3c487090a471a747c4731d1e1fec02b8603010e4f5c24d938320523ccc2a2811907ae3ee4a8e825504a6092499d8cdd090a33649704cdd87ae046424d847324624c1466e8ce30862)))) (q (q (ReplayFast.packedGroup 6 0x3adab15c3ab0e820e44043962b2542359c736804f055a56626d8c81f05a60eac02b8db0a443549c70c92210e3e1c843a0874f0e9633f478a961927be50342358f9525923b6c22e95ef06ce495cb06946e99fb570412680870722549c72e814525420d1c67e836906ca385c08395ad27ae55e40f491052bea44dc33d8e851f760f646785221810e0934a288fcb1f024f7c78e8821236656b49104ec5a1f6208404386032c16051476296191baa58ac8768f04a1f709340a2810d08ae49c487d9006a06b467481a874b0e8254a49bb8391010e4d3c1818145299e46349bb8e9917462e3c5a98f79167e54a4514929b2b8229d49228de7233a2ad46f4909f26ce1c7c3fd86030e4241bc92195d529c254bc8cb8bf3215220847b8874b0e820e44b058303028a3c54b0c8d2518024f7c2358f951db6396c36d8d4d1cda1e1437d91d5289e303c8568f4b1b023e4c6df944d1b4e52fc8e8941f22f63cfc54454cfac564a841a38e6d19fa43b47828edb1cb6533c9d5855b21e2040486b8d6319de4522782c24d028a3c14aa3519d8e961d04a9493770c06582c9a787fb06064674a069618a33b0e4404381452c564a841a38e6d19fa43b48ce8edb252954a62a793770722021c301960b269e1fec181824d1da64ae48dd881f10423e0438f87210e824b5c896952923224d1c2d892a51cb63c5473692a0a6ef180cb0587fb0e124ddc7c0882128a24f7c98f8e5321d24b8a98fc7090ff64ddc301960b1f963c747c0882108ae04340a2824d263e386488d540d9cfa0b6ca065377828a4fb49bb9266a52b0e4412680872a4e533c72d929524924394a688d66a31b46346f95413a3221b628c6d18d1036051438a87fb2c16180ca0987450ea615442a9854525f6051422b962ea5f72084b1190d325f64f141c88edf1d0243fca8a5413ab820934a0995c1231a206c38a87fb2c46021c1eb824d061e126c67c881f26824954ae792ff1c06475c08c95ad2609504e410810d08ae0f1c254941319ae46cc80087fb0e2a09349a092550ec657a404395aca003207c1699000a31b46344109445037606f486b920ca31b51140df88250ff61c54a2a8f810986048c8c6944528aa06fc23588250e2a1fec7c081bb037a435c9a08391224e3c346fc93691c3633a4740940d249d463640f918d24623c32a22d5b1288a32e4ae0824d028a3d049d8846b02464524757943f104a1c54364808726823c0498b4f41849a05144108f41021a115c872818321fa00c47cd5317849a0e448938edf239a37e498b8d6719ee4edc6c65445ab825114410824d24a204046488c99192e33041068123269e09cc0488e09294257b423e962299735704126881f05a646349d88e090e2a1fec65c8c91192e32646608f1d23be207c09193b1231a0b4c6b19231281a523a65cc123103e11cc0a28cb92225477e8ef8e07281a4daca4791569e83208422b8f4099af208422b810d19ae46ca7cdc82120ce3e6ab1fc087073658fc86e91a89e2b3c54b0c53e3848240c49f15565903e3de45a98b3f174650f474c95649e5f3cbc8d08d691db653fc9164f779ade16347bb90d6a25f44bc40c8fa1102e208caaa8e5d07224ee4a6c90b314a2293c8a683031ec652147289567075a435c41784a125bd4ee6411912f10323e8440b93b9103644bc40c8e791f42205c0a69555202a3d64320907520a22094b058d310b1a29442df8d8f0c9648bc4108f391e3a021c1c8902326560b74748912f10325554828882507220c7ca40918a9d233a449ef877f2a8a435c6fc8d6d2316455492b927ca02b070c0e290d7204548be2548f399aea3ce44118821225e20647d088170482500c0a6922f202a0f447cd91a928713ce679c9051104a44bc40c8fa1102e500c527808725be0e44411814d1fb244bc40c8fa1102e555472e814d07224b7c0438a51149e45341209403037244449d782691dfa532c0b48ed503f203147c78d051e553f6640d8fd927be1dfc3c08ff9103e408c88690d72c7235b49268c8c9fb339e489788191f42205c96f955520ea053482888252c163f6491a831f21ae0b7416d916b038a409406b94eaa04755541c88e509e7335d479c9051104a021c1c88303276d555673c95550ff641444125555a25e20647d08823010e205c0a68c8d04823d648fe83910386435c64495550062408c06680c4a25f44bc7aa8dbb27be090473c8a4f20a220947e187fb1046206c82e8ec302b6582ca2a81c321ae39c470881890faa3aaa897d12f26ae208a897c26b20a220947aa8dbb27be090489791b70472208c40d81c519ea582c74887d52b6e20827aacf55072239447aa882305b60b749a495349eab208c9bd881b20a22094b058f552392205c120924902b6021c6dd93df149e39e43a18751252e1feca2a81c3038a39c470890d703123c7495d960d25414d261c88087269232ac7798f630606385c1d083470942129c8bf4dbb904636ec82888249b7739e46dd87fb193936ee6dd8c8722b936ee0ad915d191e55528aec15b191a293c86b8e71031245727aac8231eaa36ec73c9051104a1fec7028c87191e5552702cdbb1cf2208c7aa9051104a1fec6468e0524b652a4a8d525b90323e8492d88169b77208c9abc14d02b64d5c40c54a9949e52a40c38e70a52f090473c9051252e209273cc82320a239e440c8fa1102e) (q (ReplayFast.packedGroup 6 0x3a8c06390709fc71b6436d8fe31fce39b437d863d21c634c48258d3b1e5d35fe14c93b4ab7f056cadf81c52b6d32c63aa874f2c123e047e98fcb167e1d4c3a28749269e20646588b531afe29d4a9e91d11962207c7bc8b53269e205c513929b235a28eca5d8d5910323e843aa874f2c123e045fa88211f96209459f87530e8a1d2453a95d52132427c7c2934f102e1d543a7960907223f2c3a987451dce38fc3a7875504823e04410808728e251da71fce3f010e3c74736872d254138fe36c8daf1c7d3e1640e8ab50a9e1514a7089b9134a3624a1e921b180252348ec8e65214e535c65690a9215a3d2c6c08f931b7e51346d395110f961cb47c2919f1abe553437d86f7255e42fc545867b26763f549ee553d902e20647d08a3b144e54f455b854f0a8a26e44d2921b20f935fe40f8825102e35fcb0392fd28c61f3440e8677119a1a0c31e8d831cbe467c6a38d431a9650dc357857d1b42410c6e285c50b86469a7fcce6d0e5a438a658d60919621d3c3aa8fd327be3fe48d282d308d2466468388191f0220849a7881724be206ca7a855f0ac215242b18d37242e35c48c9937ca9eb341c658925f076658243a787551fa64f7c7fc91a505a611a47c08821294e53d412088191f32206c1d9846905a6039c02680e11d2e037404f825f04de3dd46c78da51b5d3e668c9937d05523e648a292bf27fe384c9d492071ace4ac47758cd31fe954f640b88191f42289c94d91ad1476542471689b92a7a421a8c9c3b305a63fe4a7a825f04de4ea623482d3055a451470993a89a0f32c440c87550e9e58247c088211fa64f7c7e58f1d0a9e0ecc7fc822b1a0e3fe4116822b05a611a47f794030766529ca7a824123264c9c7cc82ad1c5e384c6c78e332a3d32c640e88190a8a1d3c3aa9609104a3e044108fcb1e3a0e441d9881d05a658d4658881b230e47e486094d528f24bd2b04c391061e44c416e82db1f1148ae1d7954aa09f15141c9904f2c0b2084b02922b2c115806b0080871e16504a8fed2b9103d4d3e9a7881d029a4e440e181c521ae47f40438c8926664844018824107220334062534f86060ebc9a792189fbb207c2348fdc9b0f3d6c3408d86a59b13049665527a8aa180c7f9534f9be64d3c40c82d3103e549c1658375265656c440d867b0c06582c8238f751b1e1634715947707b6536a715ce2b21724fb486b4e2bac16180c3fd92c91c5651447e58f8127be3c746aa88212366335c22b810d084e380c81591c31cda1514a4493370aba19b42ad94930df21b7aa93c09f05b60dec1bc82dd269e2064a938d6d1a1e345c2a88d2d1a5e44cc86b936921d6549c29795b1103543aead88df310361fecb0581011f1219ec8758fcb1f023c74410932f2366115c9a5914129c65002a93c2d3103e0dd41bd932b269e2064ad8881b0cf637ccb0586032a4e59249a0852b0e66397c706858b2962412c659824d2c0234ec6db9137219e446aa93d5b1103637cc301960b0ff64d3c40c867b06f6549c89b906520a23eec981913f1eed41969a788192a4e44dc04f837b06f24194ad8881b1be6180cb0587fb0cf60b6c16e950b1f021d3c8d79143232a4e24a768f9926d23bc2a85d34f1032549c89b95b1103637cc301867b06f60b74410950b0e1246ec8d7550b90420f1c22b934f1032549c89b95b1103637cc301960b0ff619ec04f82d306ea0dec1bc932b28a23f2c78e932f1f76542c7df8e3b20760abc1ab84bd29c9446e41084a922355396a7291b2a65f20841e382db05ba46a4a3b932f10420f1c16d82dd235251dc8d9840b2a894cbe8d99545081a0d5a71dc819103619ec40f87492606397c69a904b1a6238ec6db5527813e0dec1bc95b1103637cc301960b0ff64d3c40c867b26561c7ca93874922864cbc7c094511f9620849ef8f1d08ae40146958405236534aeb058f811f963c741ab84072365549e9a788192b62206c33d9527013e0b4c1ba82db06f24cac3fd871f0c06207c695877f1d1134ae301960b1042115c1e38d2b1e1e4f04a2880e11a8e3b3c81e8dc31bb65794899532f896e34ac1ab932f1041549e169881f06ea0b6c1bd837905ba4cac9a788190a9e1ddc34085072a4e491c7358f1b248e027c169881f05b60b749a788191cc6027c16d837b05ba46548b04e639cd61fec1bc932b2b62206c3018e6320de43248698e889e371fec410845723763c6c1e38ed9228641bc9fb90eb22823e546e191e527f2479c721923d0dfa4bd2744ce8922a65782923c52d248d458686b8d6f05ba4da4169881f269e2064283854f06ea0b6c995824d010e45849d887fb23ca206c8c8852d22aa3e243bf871f28a1549e169881f21d237ca9a7cdf3269e549c40d906722f943263fd86812192451aa93c24d010e0e44a9393772b82021c1c892211f820d941b4849b1cba09340a28e17020e4accad693d72af2121c89f91051d3548869bb83912b82021c301960b269e1fec181824d028a48849bb83910c06582c3fd83032a5243ec4108f811b6254a49bb8391269e0c0c0a2803d21e6511c86f905b221253140f08e17220e39cc6b14db19b620c0c9bb83912a5243ec043903505a611cc1d5919d06ce51bc02b958aa33b4ddc18183912a5243ec81a91f9075611cc169919d1ee21d2c3a086032c161fec7628edb2c563c5469286d90db639b437e944f261e) (ReplayFast.packedGroup 6 0x21c6f28c9d26be1fec7df9605230e197424d83d7096e4c0c96093ed092635c43bf81cb1f121f1c71195f90f92368c3d392db0d42435437286e31b0a392284ec2dd213949e69599278a3a7474c51d8819156a2074a848e2d13721a04ab15605903a180c33d8fba9c6f20843d38e369ebb3d74b0255bdab7a49166f9934f102e491481c90512496180c7695039a07220948da8822a07340e440e8df3248a3f149c881c3038a435c847960b072234f49ef91769a7b34f4384874b0e820c7c0e181c521ae51549a78817246a5864a3f963f1cda1e9c77386d8a07337cc9228fc5211e582cae09145269e205c30187fb0cfa33447698f8120720c7c3a5871f0e420e4404392d7225a46446ca8d111d424f5478a8d8f2bf64acc707846b04523d9a922d5c114ea4d3c513929b248a26e46eb95d51be648243018817228a46d496895011c32486c847960b1bce552c16582dd05b60b4cad88b3f1cfa2d4c5448f7921322ad48a0909f22f6538433d943d147a54c4a3291d120c655949f695c721ad5596b118cd11f022e8cab28b8f0e3e1c8474c936d297e4d0c5d48da7134a372496393bd180242ec855554b875e552aae3c4b72b8d423e6f9934f102e2084847937b20ce20743018ed31f46570c954508f9042423c1819262a11f37cc8a2934f102e46d41d792d1211e09049d281c328ee552a847c3032b8229d49a78a27253649144dc8dd72baa2ad4a70908f151245ec40b9209228a37cc8da8603228219ec51e953128ca4e04968950110423864a5a91b917ea4c045d18d6105960e4c8984d61967e3584ad78b8f276a569c1c884a91d323e2c9b38299298657248cb90851d1e42a4a258b5323b2530498a90bd2176369c8d1930ca4c737cc93187fb103a41740e295b6a4c71ddc6f99145269e205c93192e5294e321404c9194a94f37ccae09145294e0b7486b81052bb64f8aa53d2e52b820904a538df3228a4894aed93b50722021c254954b0532472c1a392e7075a0da49078d6702164f5cad681e92af2568c8ee93d0a5cb37cc8a290310d924e12986d30d25ca4712ad7c8170c06450436486750cfe582c38493850eb656bc7e5876f0f9620c43968d5ea6034d3c40b91451be646d496895011c3220842548f61260232a46b351b990420ebc25b91b9227e552a8a2cdf31bfa0e446fb881b0c062074a2a939102c64514a3b91309cb339644124dfd9bfa44e440d4dfd9bfa582c6f95139ab620e4489c5577837655da943d2871f6537f66fe8755293a1d3c7e58f1d1fa655ec6cb88192c1250cc82793df10420b2c9ae881d072636ba6fecdf71035413e9ef904ea86709048c3549da93a5822abdd6090e9e1d54a4e8f809b2f5824165874f0eaa365cb0482cb0e9e1d5443b957b2c121d3c3aa949d1f0155ee410957b08aa50cc7e94d979b2e2084a4e8f809b2f365c22a88251bfa3f4ab04c7550e9e58247c088211fa632c4adf881d1cca4d3c51385450a9e40ccae08a75134a554c4dc921b211659546008ab52bc62fd49ef8fcb1e3a1d4c3a288171aca35c46a295b90e9e1d54b048d6519623e0441095bf103a11ac2a28745269e205cac1881f26fe055c08f92031d3a38941ba8fb524a6039c07291aaa6ff4d3c65896090e9e1d547e98f81104256fc40e8545102e560c40f87451aca11ac9ef8fcb1e3a4dfc59f934f144e4a6c65895c114ea49146f396090e9e1d547e98f81104256fc55a8de9103a15142a79033134a554c4dc921b2116595494c88172b06207c7bc95e31ac22d4c8e89063214a1d143a98d651a8a467c37d92af1f96351c6b8846b1cca3004a538bf527be1d240af95811f4a41b440d8a891bd64764a6b8ddd215242b47a58d811f2636fca26872b1bf2369c5db91872476553451e8fff217d4dfe9018e9d1c4a0dec1ba90d71f6a01ec05d937f24a64c440ef80e519524a32adcd5b902ae057cac08df9214e3bec12a8a3d2676206aadcc3910ea61d142358545104256e49018e9d0db20dec7da93b524a60fbc07380e519524a327d2d34f102e0dec7d24d65ac121d3c3aa8fd31f02208465895bf103a15142a8855327be3f2c3a987451aca35bc69a815f1bf232c469a815f0e9e1d54b048fd31f022084adf881d0aa2154c6b28d331ade4d3c40b912d156a2fd49ef8fcb04aa09247df90430b8e34fc51e8fe30a8a26942a7921b137257049a78a272066578c53a9553211659547328c01294e1d4c3a28817214e560c9aa906d2526025c1bd837726a257cc87e80eb2b76113c8f14fe3ab023f8c9a787530e8a205cac195c326a937ae40f89b92b8229d4513881715124b1c6f58a3d289606340c7818b153e2a8495782171ae651747b44df990423c741c88087218237e48e693eb1ff23b6cb004fe39bf240c29aac81f104a1f443e58817103619fc724872d233d429e59f8d61144e4a6c53a92451bce37a494c921b171e0e446fc8efb1fe24b1c7a793e9214e32b485490ad1e9636047c98dbf289a4fc41699354a7e3207c8ec8f792a2134d63a787552c123f4c4128f81104232c4adf881d0aa2154c6b28d331a6a35bc9a78817225a11ac2a293df1f961d4c3a2874927e2480c74e881f06f60dd486b807b20da206c7f18fb52322494cac7937f230e03947df904d20863bd48f4867f1c0635fc076906d0f961f44ab4919f2b2a35f480b8ecd03be))) (q (q (ReplayFast.packedGroup 6 0x289c9cb8ab51802206c75d8a8b20623e849e688232c6a207c5a994c129ee327440d8ebb14ea56f451d8d9d144e4a6c40c88171f4247dcaea8a8b22f655c42cc939729165684aa490972702208cb1a90a316a65304852881f2062426c9e68dc91ec24db2a7bd4f729ae56f440c881b104658d451d8c9d291643e48ec54d7a9ae1d6c3548f611e863de436490f9174626e459f915f1752486c4d2908ca1f3208c87c9635103e130464e8087206256f440c88170b32426c9e695db06060ef48338e351dfe3eba947c82310364a3c818909b279a58d440f8f611e864cb48d28fb29f5f13047d78fbd2a4e361c772548b902e3e8453a8ab5291653ca818d1451045426e84d881f2062206c8fc95bd103219ec71492d5279a208c8068dfca063426c40f963510454b5684d881f2b7a206496a882326be58d440d509bab7a206496a909b26be37dc40d509ba13640c4a168b3f1d3256f440c92d51f424a8451d8dad137251f49c794c9279a426c9948f532976426494c8b8f2436269480d8de51d1a3fc451393d517ea29d47149433010e2a24ae780e701da46f484093e9195a42a47328b8f285a2cfcade881925aa3e849508a3b1b5a26e4a3e938f29924f3484d93291ea6486c4d2901b1bca3fc47a78e2928664fc41c891f92b99406e96a95bd1032426c9ea84a9010e208c22b83c720364f04976832b2bf5426e25480871036426c64e93aca13750b459f8e992b7a28ec95089b9271e36b440c92d51f4251f4a64909b2976426494c8b8f134a206c90d8a8b144e374c7468ff1072249c4aec8ab51b124fa47a78f4d193a29d27a6ccad072249c440d8ebb151650b47bc8b3f2b7a206496a8fa12542486c4dc8b8f1476208c7a69511217a3724abb83c70982486c4dc8b8f21122d4ca3d92f31dea359aabbcc0129ed433eade88191e12433c72c54a58952434497982d3294a3b8c029957719d940c6ade881925aa16649e68823228a581477d90311b794b5640b934f104557ee12684a9010e0e44afd52a18952021c95093cd2b7a2064411934f102e1664989854f25aa0e442548087052648dc181927906064f34ade88190d02153c411934f102e16641c89455228236d48d4958f1942438293cd279273247f46f994ab10494d863b993612b7a206491b93cd280a1b3cac253c7a8aa06e48a054319dc650c297cc4c106064be2aded5bd278e208aaded5bd104537965138de524b94f56714960b279a3e049ea8f09279d4e5e6f993969e6b37cc79a548b9be6522a72bcdf31cad549e6f99526a3f337cc8fc4cd19be63342939cdf324e5526e6f9949a9c6f37cc71b4f279be63c9ab02cdf32c09582e6f9960aa66b37cc99a88249ccf37cc73355859be65612760cdf31d813e066f98f80a68337cc9a051a59be64692867cdf3219d4d7e6f9935ea73337cc9cc4f7d9be63df27e7cdf31f9d43a66f990e8ac4737ccb114f439be63d0aaedcdf32bb534566f98d14ab5737ccad553d59be64f529c2cdf327094b066f992c0a5b737cc96d52d59be64b52b0fcdf32c3d4f3e6f993ce9cb337cc72c513f9be644fa705cdf31c1536d66f98db49ecb37cc7b253619be64d82828cdf320a149166f992449c5337cc71456479be6591ab0ecdf32c394f366f993ccaac737ccab150c39be6430a852d0a52641346e68d88170f4e166468e9283272a389caff54f7a9ee42c46c88d80a27b44f440f4df39be6208aa52c3b329494e5e9cb91d29d1b3fc474653ad821a09349d692dc9bcb379475e4d89903228ec6c44c9d993a366c9a788229e6b582ca4d8f349b37205c6cd9403103a570440c85990cc254fc6fb881a9ccb2fd44108c011cca42b26cdcf31228a208a990cb8f1d323a32a45c817144e1664a45541fa2f6507a994d5c126522062818c30d20614ace043820b25664c849328d9a9c8b46447229278a83f507c89a8ab5225e530a77fc39304aa199c77f92751df2380a72bd1411cae515412a964e9c1b383496750ada15a3d1c6c05279a4f20d0a752c2411d4936066c0956d1e953a7e2cc8e9e9e4f582c7938824a6074c0c930535b89724d6a79ad60b1e6954fea01953ea623071498852d5a8064b544125329a8064ca2783d4031e0d4f064108457278249fa7a9ca751ea536066c08f9319f23572a45d48b1049474e8e98824aa4f549c41251f9a3f22092939d2731049526ea4d88249c6f38dc4125605ac0a2092b05d60b1049399e7338824ab0b5614412556d99f255b2760cec110494d069a08824a19f433c412535fa6be20929ccd39910493df67be88249f9f3f3c41250e9a1d220926f9ccf91be53d0e7a18824abb7576c4124d159a2a2092ad5d5ab10494f569ea8824a70b4e1441252c1a582209296dd2db1049395e72b8824a27f1c7c4124e0b8efe20926dacdb510493d963e58824a0a31c8441252458fa22092b23c60d104958763848824aac7182c412548b903a522cab14ef588d20ab477a961c99f333e44114de5a25e2ad267cccf91bca591c40d881f248a32726f2cde520a220726f2cde5104212647b287fb0636382c89f83af06f93d966f2882109323d94b23881b0c062064828867b1bf93d9618d8e0b227e0ebc1be4dfd9bfa4d3c7b24de59bca0e44187837f1bca0b6c187909d1f1137966f2934f102d379682883071032591c40d93d52c162074301867b0b32) (ReplayFast.packedGroup 5 0x40c440b88191046591c2a98f972256207c76782d31bfd591eb23956321362084b0f9419219e38a440d8e5925b64f3cade90c320622064a2a93cd104650841dc881ea843207ca108469055e20843508d71102e1e9c16992f31df64f2c78883db02424b6420c935b1a023c747718d1b1dba48a47e750cfa136208472c92db055e40c440b8e291036433c04e84c1075e505aa0cd419103e426c41095bd1032591cab18ec92062205c8b986a11c161e9c0438599279a4c4c2a78e29103651544118469256638dc9c2875b05a649941de8eef1fba49dc77152b3a8aa426c41095bd1032591cab18ec92062205c8b986a11c16430c2cc93cd262638a440d92b32832207c41184692cae4d84b2395631d92426c41095bd103240c440b91731c16208ca0c881f05a64f341c892db055e021c2cc93131c52206ca2a8fdb01a2573a7edcfdb1b9e0ec41bb8e45094e4a8c8b89264acaf208c40f82d32cae4be41d58fdd1acd506684d88212b7a2064b2395631d9240c440b917325b60abc3508e0b227e430c0438599279a4c4c714881b28aa50647be8ec1072e0c0c959809d098258cc8305031a69e208a777c81f08d20ab4777509b90464d3c64e909b2b7a20649e68823102e166481883c7277e206c714867b286658148a79651213656f440c88170b3240c49e693bf103658749398f65248a3c747148dab26be50cc33d8823078e33448f68f0907263d72784c75b1e121b24aed94930eea1dbc3d08d5f1cce4f9434f858d2605594640f82d308d259441dc82ad1fba44f46ff8fef1d9e3b6c3ad91f31aea3bb473793271c5e363c82985ad1c8e476a737c22d1cdd35d640d960b1aea412469853bfa06256f440c88170b3232749e693bf102e3254aec866721a240c4ade88190b3232749e68823294a207ca148c9526825762a14d429075e3eba64ac3910952021c64a8c9b05323e7aaecd5bd193a206440b90d1072212a404390310b32426c9e688232bb2395c7ad90c12ba255fca52940f1ec2207a860c4a9010e43048e694311acd43461c88c9d010e40c4ade8819102e16649e6868126264f1c86894532b5632749e69031102e56f440c8681278e021c2cc931321a20e44254964f26be4a3aad5d5ab2399434684d882321a243a440f4cd1993a426c668881b1d7629d4ade8a3b1b3a289c94d8819102e3e848fb95d5151645ecab89031279a522c9438b3f0f4e1aa4983909b10463344b1a881aa60f207c5a993071ec23d0c3649335287a26944dc941f24364744840948d26da47649368da6a50f426c668881b10464a1c87c548ba136334494795bd103228ec64e909b19a2522c53a88170b32)) (q (ReplayFast.packedGroup 4 0x206cb05867b2c4650cc7c0831f20a244fc0439137193a35ac2a992c90daa525432c93111f6a156ca5e90c501764da40738e0301d20e7470b921d054a0ebc25e84b128923edc7418e38993b426c4109031279a37dc40d960b1f024144ade8819227e44dc64e8087063e50cc33d92b910463c9ca4d93cf1e3a3a7c68a8ffd0b1a205c713878b209634c46db90c71efe592c80586c91c194f1e64e903121362084ade8819279a4f1c828913f226e021c966881b2c1619eca1993d50aa64b04b0f8ffd0b1a586495b53d5a5724b3484d88212b7a206440d93d5278e4ae481892cd2136208489f95bd1032414489b881b0cf64f34b0286592866582c0438823029a041c9c48e0f1e3a1284b0c8f3527be1b54a4a8fb50b5e156c8c89467201e0e6466981af2905383e08388232b7a2064966881b278e44fc8289137279a58140a690310cf6196495c94332c16021c70781e904361b24825858d279e52542d793aaa7ab4f5440b52cdab7a2064966914510454b3696693c72b7a206495c809d041644fc82891372062426c41093cd206e3eec78381b9102e335426093d51ff54f1e84d882120624f347c0960b10364f1cade8819259a3fca9e3d14510453fce84d882120624f347c0960b1036130c4118ff3278e4d3c40b52b9903e4ae44115031ab7a) (ReplayFast.packedGroup 1 0x1ec63cec798882321ae48aa798c8231e624f3464781c31d493d8e40e93cd075e3d8a9e6c823279a56f440c909b104240c495c93c71bee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4400000200000000000000000000400008008a0000000200000a4000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4400000200000000000000000000400008008a0000000200000a4000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4400000200000000000000000000400008008a0000000200000a4000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 29, 31, 53, 85, 87, 91, 103, 122, 205, 230, 234] 0x4400000200000000000000000000400008008a0000000200000a4000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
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
