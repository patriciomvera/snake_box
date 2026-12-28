import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1ac2682d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22a453889) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe3bc678af)) (.fork (leaf 0x340580a012223846010) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12589a)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1be36c6789f)) (.fork (leaf 0xf61cc3583b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xbcd722e2)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2844e88d) (leaf 0x159eac556))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12c828)) (leaf 0x1d633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1d439835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1a233c668cb)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1722644a889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1288a0)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x19623445883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd212423809) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x15a29416825)) (.fork (leaf 0x1822844f89d) (leaf 0x14d86a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1005f93f0)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61dc39863) (leaf 0x11161b268))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da394568a5)) (.fork (leaf 0x1d62b45588b) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2744a815) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xdfdb836e)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x20220430841) (leaf 0x12de54278))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc4581300)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xba1540e815)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x160eba296))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xfadee25c)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x11a804)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x85)) (.fork (leaf 0x17627c4d893) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xeb5cf252)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19e27c4888f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x123816)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x20230440841)) (.fork (leaf 0x1c62cc51883) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x105e04406)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b235c63857)) (.fork (leaf 0xde1ac3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x17e2dc4f897)) (.fork (leaf 0x15e2b45588b) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdd5b324a)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1021fc3d85f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc0d7a2f2)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12d8aa)) (leaf 0x1a23346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfe1dc39867) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1da3ac728e3)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x110a1f)) (.fork (leaf 0x17627c4e89b) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe7dc8250)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d632c5586b)) (.fork (leaf 0x19a2744888d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x122814)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1622b41882d)) (.fork (leaf 0x14227c48821) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1035ff260)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 15 7 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1181d9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1d62ec558a3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e27c4b817) (leaf 0x148689510))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe2dbe37a)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x15224444809) (leaf 0x13e84c))) (.fork (.fork (leaf 0xae12423843) (leaf 0xc7d8830e)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12f82e)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb7d68236)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x6704e)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xeedd63aa)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1da3946686d)) (.fork (leaf 0x14224447889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x124818)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca2b452825) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x109e0c264)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1da1b42682d) (leaf 0x10d613424))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d22e454889) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023c4768d1)) (.fork (leaf 0x1a625c49883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdc5b124a)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x102a03) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11d88a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12620c09803)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14a864))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf4de2258)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xfa1d42a835) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ba36c6a8d3)) (leaf 0x17e2c4578ab))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b22e44c889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe6dc6250)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x15a2744688b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb214424809) (leaf 0xcdd94242)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844f899) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1025fd260)) (leaf 0x1a233c48851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 15 5 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b235464859)) (.fork (leaf 0x1e61ec39833) (leaf 0x13583a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1d62ec578ab) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe0dba372)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14624c41803) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xc658523e)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xbe15c0f817)) (.fork (leaf 0x17e27c4d897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x10aa13) (leaf 0xfbdf03de)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021e42c839) (leaf 0x139842))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xb5d64234)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x5602c)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0xed5d3254)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd55a3246)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x151872))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x1328b4)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 1 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee35c63857)) (.fork (leaf 0x1e61dc3a873) (leaf 0x110619268))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44a893) (leaf 0x144681286))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xdedb624c)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc2d7e23c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf8dea25a)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfe1dc33857) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb1d5c2b6)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1b62744d893) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xe95cb252)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x19a2744680d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd1d9c244)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xea1cc1a833)) (.fork (leaf 0x14227448821) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x131832)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 20 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11562326a))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ba354668c5)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1422644b889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe3dc037e)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1922a444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xc9d8c240)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xf616c1d81b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xff5f725e)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xb9d6c236)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x10112b) (leaf 0x79072)) (.fork (leaf 0x17a2744d81d) (leaf 0x149862))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf0dda256)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1a224446889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd8daa248)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xf61cc35863)) (.fork (leaf 0x16e2bc538a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x10ae0e264)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 0 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b42682d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1d22a452889) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x114a27)) (.fork (leaf 0x16625449883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdbdb024a)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be35c6789f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbdd742e6)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ba2f45089d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf3de0258)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1ea1d439835) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1be36c678cb)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1722844c889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe65c5250)) (leaf 0x388350660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1de3b47586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb212422809) (leaf 0x121892)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xde19c17827)) (.fork (leaf 0x14227c4e821) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x1308b0)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 15 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61ec39863) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1622bc568ab)) (.fork (leaf 0x1d62bc558a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e27c4c897) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe05b9370)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14622c41803) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11f80e)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xea1541a815)) (.fork (leaf 0x14227c4d897) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0xfb5ef3dc)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11f637270))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb4d62234)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x87)) (.fork (leaf 0x17627c4d88b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12a8a4)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x15e27c4788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd45a1246)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xee19c2b847)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x106e06262)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 1 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 10 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae34c63857)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ee35c5b897)) (.fork (leaf 0x15e2b45582b) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e638c59873)) (.fork (leaf 0x16a2744a893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x12681c)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d639471863)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11e80c)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x19222424809)) (.fork (leaf 0x1ba2744681d) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf7de825a)) (leaf 0x1ba3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c23746d89d)) (.fork (leaf 0xee1cc33837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb0d5a2b2)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x13e2744d81b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x129822)) (leaf 0x1101c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2b44e88d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd0d9a244)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x720dc1a833)) (.fork (leaf 0x1c22844f821) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x103e00260)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 20 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 16 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x114621440))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1d62ec5582b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x117197) (leaf 0x14968b288))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe35bf37c)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15226444809) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x120810)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xfedf625e)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb8d6a236)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x72064)) (.fork (leaf 0x17a2744d895) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x12b8a6)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14224446889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd7da8248)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x20238440861)) (.fork (leaf 0x16e2a4538a3) (leaf 0x152874))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x10a60d264)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be3646b857)) (.fork (leaf 0xe21bc3582f) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de33c5788f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1a626c49883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdcdb224a)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023846e8a1)) (.fork (leaf 0x1021f43d875) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xbfd782ee)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x18620c21803)) (.fork (leaf 0x17a2744a81d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf5de4258)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21dc39857) (leaf 0x13783e))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1be36c6b8d3)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023e4748d9)) (.fork (leaf 0x13e2744d893) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe75c7250)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d638c6586b)) (.fork (leaf 0x19a2b44688b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xced96242)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1822844f891) (leaf 0x14e86c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x102dfe260)) (leaf 0x10e1d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 23 5 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1e61cc29833) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1d62bc5588b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe25bd24e)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x18628c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc758723e)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xee15c1b817)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x10218428821) (leaf 0xfcdf225c)) (leaf 0x1be33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xb6d66234)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x5d03a)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xee5d5254)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15e27c4780f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xd5da4346)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x10960b264)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1e61ec3a873) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1aa2744c895) (leaf 0x144e82502))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x2022043e841) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc357f2fc)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x420740c815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12e82c)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1388c0))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb2d5e2ba)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b62744d88b) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xea5cd252)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x15e2444788b) (leaf 0x140850))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xd259d338)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xf61cc1d833)) (.fork (leaf 0x16629c51883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x105603262)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21d439835) (leaf 0x13683c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3946a8c5)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b22644b889) (leaf 0x14585a))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe45c1380)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1d239464869)) (.fork (leaf 0x13623445883) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa212423809) (leaf 0xcad8e240)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4e899) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xffdf825e)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x125643274))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xbbd702de)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x610a212422843084)) (.fork (leaf 0x1ba2844e895) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf1ddc256)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1a228448889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xae15429813) (leaf 0xd9dac248)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x2023e440879)) (.fork (leaf 0x1622a453889) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x133836)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1da1b43584d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1622a452889) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de33c5786f)) (.fork (leaf 0x12e25449883) (leaf 0x142854))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdb5af24a)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf61cc2d83b) (leaf 0x126645274))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbd5732e4)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ba2844e88d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12c8a8)) (leaf 0x1d636c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xea1cc2a835) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba36c668cb)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xe5dc4250)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1131e9)) (.fork (leaf 0x15626c45883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x121812)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x7e0dc17827)) (.fork (leaf 0x1c22844f89d) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x130830)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(bitC h 51 1 3 (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1e61dc39853) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762bc558a3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2644b893) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe05b924c)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x12622c41803) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xc4d82302)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x13a2540e815)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x160eba572))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xfb5ef25c)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb4561234)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7)) (.fork (leaf 0x1b627c4d893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x12a824)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x123896)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xba15426845)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x106605262)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 1 2 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee3646b857)) (.fork (leaf 0xfe1bc3582f) (leaf 0x134838))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e638c69873)) (.fork (leaf 0x1aa2644a893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc157b2f4)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x15222414809)) (.fork (leaf 0x17a2744681d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xf75e725a)) (leaf 0x1ba3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee1cc33857) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc728e3)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023f4768bd)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe7dc838e)) (leaf 0x10d1c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2b44888d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x122894)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822844f821) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1035ff3fc)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 15 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be3746d85b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1d62ec5588b) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe35bf24e)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19224444809) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc8589310)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xfe5f525e)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb8569236)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x6a054)) (.fork (leaf 0x1422744d895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12b826)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1da3945686d)) (.fork (leaf 0x1a224447889) (leaf 0x141852))) (.fork (.fork (leaf 0xc214426811) (leaf 0x124898)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xf61cc2d853)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x109e0c416)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe21bc35867) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16626c49883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xdc5b1360)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1be33c4f85f)) (.fork (leaf 0x10a17b) (leaf 0x128649276))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbf57723a)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x14620c11803)) (.fork (leaf 0x13a2544681d) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf55e3258)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xf21dc39867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3cc6a8d3)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14d693524))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe6dc638a)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19a2744688b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xce595242)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x14227c4c821) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1025fd3f8)) (leaf 0x3a03c0700d119832048050))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 23 4 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31833) (leaf 0x1358ba))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1762bc5582b) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12781e)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x18624c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc6d8623e)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xfc5f13e0)) (leaf 0x1de37c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba3546689d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1398c2))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb6565234)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x5b036)) (.fork (leaf 0x17627c4d81b) (leaf 0x148860))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xeddd4254)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd5da4246)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xb215c2a853)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1518f2))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x108e0a264)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ae31c4b857)) (.fork (leaf 0xf61d439863) (leaf 0x110619430))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1762b45588b) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2744c895) (leaf 0x144e82286))) (.fork (.fork (leaf 0xea15429845) (leaf 0xdf5b724c)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x2022043f841) (leaf 0x12c651278))) (.fork (.fork (leaf 0x10210418821) (leaf 0xc357f23c)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xda1341680d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xf95eb25a)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1dc33837) (leaf 0x138840))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb255d2b8)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1762744d88b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe9dcc252)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2b44680d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xd1d9c336)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16629451883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1318b2)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be36c6985b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x115623444))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1da394668c5)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1722644b889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe45c124e)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23a472869)) (.fork (leaf 0x11e23445883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1422741081d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xff5f73ec)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xba56d236)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2844e895) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf15db256)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16228448889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd95ab248)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x2023c440871)) (.fork (leaf 0x16e2bc53827) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x10ae0e41a)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b42682d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da3345688d)) (.fork (leaf 0x1d22c454889) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023c4778d1)) (.fork (leaf 0x16625c49883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdbdb035e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x13b846))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11d80a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x11620c05803)) (.fork (leaf 0x17a2844e81d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf45e1258)) (leaf 0x1d633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf21d42a835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1de3ac678cb)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1b22844c889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe65c5388)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19a2444688b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xd212422809) (leaf 0xcd593242)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xee19c1b827)) (.fork (leaf 0x1822844f899) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x101dfc260)) (leaf 0x1a233c64851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 15 4 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec39853) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1762bc5588b) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x146685508))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe0dba24c)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x18622c41803) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x11f88e)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7e0dc0f817)) (.fork (leaf 0x13e26c4b88f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x10915f) (leaf 0xfbdf025c)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1021e43b839) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb5563234)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x4e01c)) (.fork (leaf 0x1b627c4d88b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xecdd2254)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1da3ac728cd)) (.fork (leaf 0x19e27c4788b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd4da2246)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x107607262)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 1 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021c428831) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x14227c4e89b)) (.fork (leaf 0x1762b4558a3) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2744a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12689c)) (leaf 0x17e2ec5783f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x11e88c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xba1340e80d)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf85e925a)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1cc2b837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb155b2b4)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762744d893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1298a2)) (leaf 0x1181c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x15a2744680d) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd159b244)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1422744c821) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x103e003fe)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 20 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 16 1 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x17a2b45582d) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13225c4a889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe3dc024e)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e23a472869)) (.fork (leaf 0x19226444809) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x120890)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xfedf63ea)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13a844))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xb956b236)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x73066)) (.fork (leaf 0x13a26c4681d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xf05d9256)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23bc758af)) (.fork (leaf 0x16224446889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd85a9248)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10a60d418)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfe1bc35867) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762bc568ab) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1a62cc49883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xdcdb2362)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc05792f0)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x12222408809)) (.fork (leaf 0x1ba2744a81d) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12d82a)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21dc33857) (leaf 0x1378be))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x10ea1b)) (.fork (leaf 0x13e2744d88b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe75c738c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d638c5586b)) (.fork (leaf 0x15a2744888d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xb613425843) (leaf 0xcf597242)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1c22844f891) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x102dfe3fa)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1141d9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1d62bc5582b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe2dbe24e)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13224444809) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc758730c)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14c868))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xfcdf23e2)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfa1ec3983b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11b806)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x6604c)) (.fork (leaf 0x1b62ec4d893) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xee5d53a8)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1da394668ad)) (.fork (leaf 0x12223c46889) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd65a5348)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xbe16c2b853)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x10960b414)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(bitC h 43 1 3 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762b45582b) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x145683286))) (.fork (.fork (leaf 0xb215422815) (leaf 0xdfdb824c)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e63ac71863)) (.fork (leaf 0x20220438841) (leaf 0x12d653278))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc3d802fe)) (leaf 0x17a2e45a835))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x7a0d40e815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x12e8ac)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xee19c2b837) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb355f2bc)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xeadce252)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15e27c4888f) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xd2d9e33a)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1722dc1c837)) (.fork (leaf 0x1662ac51883) (leaf 0x150870))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x105e04262)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 13 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 0 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1d439855) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1be35c678c7)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1422644a889) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x128820)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1d239454869)) (.fork (leaf 0x15623445883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7a0d416825)) (.fork (leaf 0x14227c4e891) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xffdf83ee)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xf61cc3585b) (leaf 0x125643484))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbc5712e0)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2402803004003004)) (.fork (leaf 0x1422744a81d) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xf25dd256)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de3ac678af)) (.fork (leaf 0x1a22c448889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12581a)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x2023f44087d)) (.fork (leaf 0x1722a453889) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1338b6)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dc446b44dd91de25d2263c7ef057d130e2f8897484bf25b4145825e8983097c4b644bf92d21bf430e84bd92d21354475863c89470b6425144bb92da09a40e5825a897306f412f44b784be277412c44b586960d1c16044b392ce01d413480d889631f0c3de82c2895f167c4b344ad876212ae22a842e89530c5c18c82bc894f0a644018825058512962d1896689470b4415e44a1876225da24fc0f501ee0b0224ec457085d126e217849786260c4415e449592d608944e38220853325cc3ff829910050c0618283010579124e03580d4860f0c2418382bc8923389c71b43a9875231d2246c3a918e5122e1d48c70890f0ea4637432386462e3223dc323171511ce1918b8888d70c8c5c3446986462e121acc35916fd119e1ac8b7c88cb0d645bd446386b22de222ec35916ed0d761ae8b6088b30d745af445186ba2d72227c35d16b5111e1ae8b588843002c5a8441986ee2bea20bc37715f10fd61bb8af687e30ddc57a43e7829a2b621b0c36115910f8e1b08ac686d30da455d438b86d22ae21a9caab07160d4c54e43e187162a62091c95f02450f763a1897487b721145228848878b1f9443c88428787199c5068664876f15a437643ad861e0af21d5c5cd0b9e26121d4cc69000231aa1d3c89b113a0afa1d2c96f05ca013c176439f92d2190c501864086d72b4456980798a4201e44b9408d8a6202344b5435d96aa0b245ab435996e62dd409cc5fb12d604e44bb435596c627045b24333971e2e440b0c1610c2a25a2191cb81059a2e0a18dcb41167e2c544dd8b1681c30384595400b80162cec595832100160d5c1bb8b3b06362bac57d8b0d00160ddc0a68b3b06362cf45918b25162a2c5c5848af9073e2ba2190caff136e2c0218dcb2b15c226ac571400b874a0c8c1bb8afd06ae2bbc1b58adf06c22b3c1ae832106660d541ac831b001638d47198a5e8017002c536431b863629ea1acc35915090d561aa8a9286670ccc551432186422aca1aec35d15810c8e1bb8357029a0d841b48b1116262c0457d8aeb15da2b8c56d8ac915760e9c1a9832315362a7454b8a8b029e2a221d3caab0b4e2a9a1d2c37706ae05345938b29162a2c5c1ca8b0d15f62bb41cfcad915a2268c5694395962e2c5457f89b316010e2e1c58a87058a2a221c5c32315150dde57882cb15e50d5e0a6836b15b905361bb838b06ae0d4c1918aad155e2a9c54d8a9d152e2a2c0a68a8887170da455e437786c22b2a1b5c36b06d20d7455f436b86c22b321b4cab500062ada1b0cac3058e2b121aec32106ae2ac2190c33306422a82199c35506662a421aac35906aa2a0a1acc35906ba38cc7188a5c86bb002c5354359863629e21abc32106a62a7a190c33306422a3a199c35506662a021aac35506ae38c47178a5a86af002c5344355863629da1a9c32106462a32190c333064229fa199c33306a638bc7168a5886a7002c5334333863629d2191c32114fa0c8c1998e2b1c522952199c00b14c50c8e18d8a7086430c841918e2d1c56295a191c00b14c90c86539831b92c629ba005c95f14c100260048a0100150bbe00489ff00150ba600489fd00150b8600489fb00150b6e00489f50015001e00489e1001500160028995000d0b360028993000d0b2e0028991000d000e002898f000d0006000898d00050b26000898b00050b1e000898900050b16000898700050b0e4b2896113010b064b1895f12fd0afe4b0896512f90af64af896312f50aee4aa800a8553253400542a3911a002a150c76b000d0a7e3b48006853b1d9c003429b8eca001a14cc763000d0a5e3b0800685271d7c00342818eba001a13dc75b000d09e63ac800684a31cac001424b8e52000a123c7230015090e3048006847f181400342398c06001a119c601000d08be2ff8006845317f400342278bc2000a10cc5dd0005085e2ed8002842b151c00342138a86001a108c53f000d07d629e800683e714e400341eb8a6e001a0ecc50f000506ee2868002836b142400141a18a0e000a0cfc505000506662818002832f13fc003418789fa001a0c2c4fb000d060e27c8006830313dc003417f89ea001a0bdc4f3000d059e2788006829f12f4001414d8976000a0a5c007097200120a4c007096e00120a3c007096a00120a2c007096600120a1c007096200120a0c007095e001209fc003095a000209ec0030956000209dc00309520002098c003094e0002096c003094a000208ac00309460002089c469001104461d58008821f0b34002410d85920012084c2c70009041e162800482070b0c002410185820012078c2bf0009039615e800481c70aec00240cd85320022065c14d000903260a5800481430524002409f828e001204ec1450009026e0a18004813304fc00240978276001204ac1150001024e089800081230444000408f821e000203ec0a1000901ee04e800480cf026c002406581320012030c0970009017e04a800480bb024c002405b811e001202cc0610001015e02f800480ab0174002405380b60012027c059000900ae02b8004805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x142238bc97307060e1c4b7873f100d1c4e16383050d611b2660986c91829040e4b782e502060b9a381c67903721c06161800505811bfe627828918991bee6108c231826305460389df17fd1bce66e87c519bd1ae635c896a8de31c5437046df8ad21b8236dc8e90d551ab64b984b512e60bdc1be832e8b4b12c435682c28ae703042418260898b23fc15188d2898723fc4b8442192ce03744cb80d8882f25b40af826704b90f9e30c8621057d0a2638b896d05121c6c4b5439592da09ac12b437783c2077c15e435d8a5e16ba1acc15f04ad0d5e3188633057d0d5616284c4869318b431282be824304842618968868b25bc3b888e70f4d0c8e3ed87d7057d053647388950cc903861a483451305031e4238a491085002e1aa86db06460d641b08b7106ba105c1f3800b029a0d5c1bb8b51167e2d4c57f839501c22c0457f8b41167e2b4456980c70ae6259a070cad915da03845808b410b4a2b8a070cafb15d22be45878b2301c22cda1f3c3e71612108418d8b1e882f108418d841716462ce40058b528db70ccc5cd4355975e2eb436d8b9d06aa2e7a36dc36116da119c23d845986662e621b0c4590db60fd459c8361082e2c9236dcb4f07ea2ccc5958b4d168226f459f43f586c22c8458f839506d30d4c582436186a60f9c585435387ea1b6c36f836106d21b641a946df86d62b5a36dc6b715cd1b6655384ed1549001e62d800718b91b5e64a8005192d1b56651878d19491b3e6ae854d1abd1b3636689751b9e23c46e646cd92de1b344ba8dcd11e6373a366c9691b9a10246e746cb9bee11146fa46359c2e0bbc70c44199c3e0024710441787ce2c3c20c86b706ae2baa1f3c4170c6a0dac1f346358d6e2ba21b5cad106d6259c03b8ad286672e3c199896d0c6a2e42361cc8912ee0ae464346bb80e601bc4b9885b12cd086e10d896a847b304c11e8c148d6f2b840468ae28d6b335c6768cc719a11ac603680628d5f25bc3bd886109961e7a299c96f09aa21842994645899e1912356c7390f4d1aae46d8a4711a9146e28d86a28d5323a446c46a18a9e1324262469f92ea25c439e88af05260a7c3d9468b8ee2239c46c43d39b5e0f4c6d84281850209e4345468d8cc208a40cb82c28d1725cc17a8a4b100919ee4ba88ab147a22b210ac1f5042a16c217ac7fd12e508a632e82290cc10bc617a82f1058119de4b78409074919b64b7804105ea0b9a1d6c96b0c02020c160430b86160eb2112c22512d5199646a8a2d11b9196e2b487150b5d196619b80f10679195e4b4815f0802062a31fc89111260afa30fc63f12d105860b0861f12d9194e2d981f30ca316fc161464f837e070415e40e581ca0b021fcc3f907fa260a326c6f70dea1bec4b389690086035a2d0c5a112cd192e4d2820c8c9325a40ab864792d2047c0d1818e8c7708ac08f820e8c73127c160803f01bd18de09a821a8c2b070403142bb845606fc08d820e85471e043c382be848f0a8c12382bb1309182e05780b3057918261e083bf0579181e4b9873f10ae1f64494860483e716cc0f985ae8c0b1ffc4b94603914e25d2300c21b044202642ffc22d058117f603a80d48bf720a441582c28bbb234c44a89748bab239c3bb88d489df25b414584c782a612da1e5c3d1138a0f2a019c7f10ade210a018c7f1098d00be3ba82be804b00c44b4803312de13bc0178967006225a418a8025006625bc290897089df13bc4b845cf8fde1dd4422431592da1bf418a45758ab21fc4422454392da1c4434986e6862b25b430785510e2a1b9201ac315061a154c2e7402592e223fc4b8803112d213ac012896b0e3200d433585f70c2619a201ac97109d600cc4b7803112d223ac012896b0e3200bc4b38861006a17742a1857511021dbc2ea85f08a8700bc4b3803112d200d4019897112de23ac43085430b7a154c2d045f189621e82012c02512e117665e48bde89f7304c1188c14804b00bc01a802512ce00cc4b78861004e00c44b484fb11d61764309853e8bc3220442745df941616e22eec96712de21842ec45db900e25ca2ecc96f12ce1dbc2a987a10b3a16f42584509927614222c6c8610b19095e12b896c8baf185c2f385e285c3377c1708de089f71bf438384fb0ba625b22c9c8610b2517560f582110b75174e4ed82568b9f1dbc425434d9a520d3469545cd85f610ca2d6c2fb086916ae6808d128b4f35ac16d8d6c8b4723fc46f45779c0215da2cfc3b1085d16664f684368b2b1b0c4b545938ede140a2c7c4b10f4916362af876f108d0ba61748e0a8aef0ba4704454d911625c22a4c7790f3d151e21c89d9085d15162a285b484b325b412c89d704a9151650485b68a8725bc25887710f4115063a089748a7f25a431f82390c7914f62a685108a77110c29cc1c3086914de22184348a6b19b433889848a6725bc3cf8a410f390ba670282e91c0d14c6430850289df23ac30984ee8a431214430876f0a05142e275850a8a1f1a7434d82be8a1b16bc50b85b08a171c542a885ae8a1325044c245078d321a5c15f44fd89fa259a282c61311bd140e2a98881108d14060e5825689ff1974512865e89fb166c50b859889f725b438384b889f31d3c3d844f792e21ecc52087b089eb1cfc49488a689e709644b644f1944213c2253c4a712e513c64b785e7057e1db439a879e84ab09544b644ef91fe)) (q (ReplayFast.packedGroup 6 0xb7416f82bc8fe7225c44c82be8fc3225c3efc74f0e591f363c588428f971f2c42e839312e51f2e431896e8f9325cc42b86048f8b25b430786f50dc11f0e4b686270ae20fd23e0c96701ba26843ac47bf92ce041403880d88e0732dc66643a9996e334a1c5c38b07511b3e60c8c2e8d97306461a467597da300a30acbed1811117622e8bde80d701ac5dd45d797462eea26bcba31769130e24886151835124623484d7180911a623484c317dd11a622e849117c11176199846917950cce035845d176d01ae22383331749018e16380af00d60754031448d8cea06c4381448b8592226434d85d6891324144614125891204921a9c3530d9d0bb61a98b2f05da12345a3444786a6111c2458b3085c30b8436546358c6a1b2a3decdab1b7d1eee6d58dbc8f73361c6cc446b9a9211aa3dbcd271a751ed66928d3a8f67349c69c47b19a4a34e23d6cd011a291e9e66c8cee8f4b336c67847a388c6330a003cc39000d1c9e61d80068dff304461246d9981e309236bcc11184d002e0058bd68dab002c5ea46cf965e111a1a9c6cf06a62c1a367cb0316391066707841888f7383420c44679c1e384a22cce0d1c2502b60568bbe86d702b45de400b815a002c5e0436186d62e9a056c6cf08b211ec23380ad06c22dba367c36b17551b361b58ba88833384420c42e99c060ba2365cdf10d951b0e6f6872685c3372c17046359b920b82239cdc508e511ae6ad846a88cb356423245a79aae169c3678d648b4f169c6b94463990a118a227cc83089d0fc664083f0875331f41d440079896001a1f1cc4907c50f8662383e08717310c1c546159802135e5f584c397ba12465e38469976611761998ba0888f2d141764333891a0ccc234845d16ce2d0c223433386662e4a246cb2d09172c0c58c42e3952e0b8a243ca9505c5106624384190c6a387220cc4191c49121e24884870c6a386a243c4191c450b861708ddd0d9a3752170c2e11bcd11ce2398ddb0d9a374a239c2e11bc911ae23586cf1ad111ae2d38d7688cb11943678d6688cb169c6ba446388c611943618c9288cb1b5c65044638daa32ba227c44f08c61b0c64844638dae327a227c6d519590fc61f8844f0d86323a227c6d719390fc636a8caa87530ea41f886c319190fc636b8c9a87531b5465440078752001c37f8c58800f001c63343e3891a0f8c37f8c5687c7001c63243e189160f8437f8c5487c3001c631438b890e0e2c37f8c528717001c630436b86d611cc0568b6b08c90dae1998b9685db0bb42358463089e2da2176c33317290b8e1f884c306d60f8c1c583e10db10a9626b804512cd03966a78d4d01ca35341c98d4e81cb21744b940d7800225bc17683a501ca0a9206ac96f12ce010c06b80d505c6267417846018c0225aa24dc4530935021616380850c291c5e4b6815f0729144e1c087168a230b1c28985108f430b1c03480628c9725b438a86de8c8b25a433786448c7708ac08f864b0c751a8616286a08f3f0b1c04480628f3b0b1c30a4117859205940998116801300244ae453d858e14f23cdc96d04d212e23ccc67503622d0459f85cb0b8a1c0c08289668f2f0cf44f2833e8d6302e4163808705fa0724358479580ce016c19d4793868226a419d425b908a287c426418d92da095c4e6825a831725a40c589bf03191e4621b89f308651e3e21c89dd08651b96372896c81470b2c05143c7878e25da360c6c112d51af635e896a8d7f1afc4b54327864e25ca396c0010e591dd64548974891f1ec44b842ef85de123a06cc0d912cd166e2cd89668b3b16744b346e78dce25b2371c6e312d9152e165854a8ed720044b9476980020a923b3c80312e51d963d3896e8ec71e944b747618f6625c23afc7b512e10ebe1648116864b0c944b94329865225ca195c32b12e50cbe197897285b70b6c1d7432d865a25ca3aec2c700c5034e069896681bb03744b3475b81aa259a3acc0d712cd036e06d896685cb0b944b7402d858a00b21e4c3c912ed0f461e88976879f0f3c4bb43cd879a25da0c8c19112d11d5e0c58968831f063c4b445e38592178a10fc21f12d50886110896a843b08744b54223844625aa3aac2ed12dd0bae175896e85cf0b9c4b74753915625d23a8c8ad12e9190e32189688e931e744b7463d8c7a25a23a3c8af12e91d163cf896e8dd70bbc4ab46e98f4625ba370c6e912d91ade45289748c83096c4b6425d84ba25b225bc4b712d9136e163851089331bac4b644518dca25b21fac6e112d90da60048498808f25a430988eb0c810116023804512de136c4b440ad88a202b45a48b4b16822cfc18d8369015a2d2459f85c516810da64b380fd16562cbc58d836906432bfc2b68b00815b1adc1fa8b2b06420fd459587450d6e02b41b48b1d16060fc4261836b07c60e2c36c83e1152a266454b474587ea2cac35b8967162e2c6c056836886432c5458d832106d102b657f80ad16011d0e0de8741850a098239cc96d0dc628ac3734189831225a2399c85b0abe0f6a395c0bf01760af2339cbc30ce62f1227ac4f512e91ca64b380ab01f6035a36cc6d915510fd61fa8b328d971b2c6fd47278d9637e235bc3f516690dae1b58ad489871adc572405792de010402b82e685af0b4c16b84c311a51c964b5808b0522086a391c9730e7e21b43ff47218f4225ba38fc0c303921c4a38dc8e111ca) (q (ReplayFast.packedGroup 6 0x2b648280ac89232414171849088bb2414171845c866724141718332888f2414171844685db241417182ec88d324141718469181118d6243863485c3121c1704473890e11ca23cc9070f711196072846488b7241c6c143a3920e36121b4c5570ab60afa14ac45b081e0e8c14a847906d127be09a83ae93db25b4142879a93cf158c3f8884293c30af418582b7066d276e37b89b693af05940b482bc8de31bc44b649cd92da09744dc84c08a9f153c31683549397153c3168814939305c40b982bc938b18bc26249c189f630824dec8e111ca261230fc14509be194a267c9690c8a133c337861e93771e0c4b849b78e2a18a437642b9857225da4d9c1070581187e510861e919f233c37149af80721d6a4a9c85b12a508ee609823b182926ae16782d5057926a64b68269031914e622b853893472d042e28b3e843b25ac22f8137043926864b6816b050609724cfcdaf117e36c24cec96d050a02a4320499985c6241419986730bb1265e42d855d1089265643c884e932701d403b86049323215c42240db92ce1d644cf80da931f01bc116820e931b259c02183910bf9262e14184c093030ba4361857713010c6e388869106351db63b68773057d262605b8269090606321ecc3d912ed25fe47388dc8dab1cdc301400b920a1b544c48bb1124225fc005498986d6002a490c1ab1739241e6bc83bd1af524165b1812116c9121e4b888ff1bad0b8e48282e3054a121a482c969120a0b8c490896709b2121a482c96f090e012417148f791ee241c4b740e59a9e35344c380e5120a25ba4c3c39312cd260670a841892ff0d84056497d8ac614a426d497b92e222044a649798ce62e7a0ddc1bb036a16ba4b2ccc919a122fe45f88bd058505b60b5816d11a90e6e1cd837892c71f2c1c0825a91a325b405488d092c308a42584415882a104446e495f856a0d1c3c9495d968203f459f495b910225c24acc38106f11cd639a860292af158c2b382be8ea3223c491473b806e00b214fc97512de0b0c3a8873b053e1d9245ac96b0a4a22d24aac5c10b8626124a9c51f0c09254650785da929f0b0c2708652929b25c447f84eb0692186a4a5c5bd0a4a16d2026c025009a00b2478c41107ed14f6294853c90e323c44ba486f92e223fc275848e852f1c8414b8744872721bc438839312dd21be4378972929300ec01645c98a5e14322e3c5c90b8e2612480c935120103261e383cf056a032416043c38cd617dc1e1494792de12c4161873b0ec91d8e3b1876491eb25b414188f4927f19ac161493985aa0b3c484472f8e5e1cb249ac21103d616c21a9cc130da2305218dc5290d710bb61a9831b05d924ce0388804925b011426a875a9243121c02282e2923f14a415f491d9b5e22fc6d8402b81b200ac3ad41ab978606ac5e243519a520d446954679978619e45e2491b97d22fc248cc90f11a51b4e60986d3182917ee69485fb1a551afe0fa81eb0ecd08be35f822f0d71084e2ed82130c0924364ba888f0e7e239c11f490983a6075415e41c9838e072415e490798ee150463c49059a9a0e5c6a745ed92ea223c47385ed09e90f2e1e589768ec7281c3b14901842a1d9a082cb41167e041408582c091f7178c15f43cb856e0f2a346cd211a6905ee0a2814102f61a3247bcc77055e31e247ac16b04a923ce1f388d491db369c6dc48e38c6a11cc17486c308b215dc23d48d192da09ac27748cd8d8e0b0a461c72114721ba245cc97109c623fc3af48b58d8e1afa459c8850a5e13ac2d748b18a2a136a11fc603047e1d1a457c96d04aa272c320419789a61c840cb861e915b25ac2fb86c50d8122ae12182330d8122a62dc8a130b65229e4b788e7114b1cfc0c1c74503061d92293c5bd0a4e16d2451c1cb1143110c218489f92de13544778744912b14ac26d488d8c2618bc1ca896884cb25b4132827d096d21ee37e887a8e4b25ac22f81370e490f764b989370e4502c605880b505790abe1ee82af12e5222e47a88e111b922264b7840100860b92110c21f13860882443c1d70ffd220e04680870b5d21fe37a887b8c1e1bb243bc967007a042c3ac487388ae151a434c929088a070c21a486787ea289c37348638a4a16f42dd481589960d52095c96b045604ac40a485f8c4e188c15f485382b60af241fc08d011616ba398c7310e961cb241bc3a101560de2338c8f90ce2198241ac28304c1186e247875f04f61a3230bc61b0c2e0afa412c0370bf9193e15e864f10490ef61de89769063223c2a3845312ed20ae08e8133075d209e4b380b110111e7618780b10f39209608e8151075d208e31488ff11a520064b5822d0106087a33bc9730a3224dc40f43a5874a19dc47989688e571cac400481f92e61cfc3e4475192ea1d1c3a8873b0bda0b0a14dc7510536180a40ec6f51033187437645a58b4a25ba3ffc0b70ffd01e603c8966902f25a40d38041031520564b58223135a0892409c61d11d2237a2fec96704de17f2407c2ab0ed1203601b80b502aa00b2049c2b70ed102460498091085d202e37186ed03ae0776388896a83b7115c21781dd03b60af2404c96704de01a43ad41a38346069c25a480787760ee415e48058346069c1604803818220061d083788fff0a0c135815304c10f2e1e589768f3b0224034879c8db7187436d47fd92d209bc08e8188872f0e5c43689728feb) (ReplayFast.packedGroup 6 0x1fcc47d4aaf84ce03040af874293df172c2e882c2837f06fc1da89ee955b25b4555c62914312aa603a826f040e27541024565911e25d22b0c379070a0dec4c140f192da1c3c31583f481c7038c078832c8927259c15e80b1092506a62b08565057d06960d481a513052a9e447850f12452a9628b84da80b70184033805b014528a646e8a2911a52a8e242816b04c106ae5cf85d712d22f345e781ab1762135a2e9c96d016e09ac279c96d0ba613ca512c32314492a8617d8a5d144a25ca54fc96d04ce072412b4a9d8ada00c44214a9b8692197241ac1bd10692066388855110312a662a886ec952f23fc282466b92da09a430582568c8725a433585eb0c85276e1aa881513b52a0603a820694fb0bfc3ec89728e7b1cf436646a182621a8253dc96d04d202dc12b4a63842229ea51fc3b3076a1c1a2e4c8850b9128ce3f2887d10851a861f386a0846f304c11b8c1493bf25cc19689a5065d276e024896e91e725b412b89b504b91bfe47488f28daf1bfc36b8c13182a302c5ff89df17f916764ba892b0c05166e42b87d9109d08462ce82110b35262e13481cb04c11e4622289290f2123de4b6816b13150fc6595832105d90f861f083f086d70dac5e84463815a2f4a227c44f11ee118c6624903889e330247ec44f197d1c1e0618a7c84ef240c4b8427384e625a413b870712cd032606489768f7318fc5404739827a298a396c13f11360a8c39c87b90e5922362a889da910f121413480b702d620d2418c3bd106104a61868a3e801323f40044119823204a230fc1430c3d20ae47f89708e1718a444645c18aa21c2c2e085b28fd7120c44347e18fd61f820a8c151105512ce4b383810965272e3be89ca814f014405342f985a20ecc17c43d59b5e36c41e983d4861f28cc4b641d583aa030c187879e86370c6c4b548c3918625ba433c86712d9175e26185d6952b216c2a9884894e329c44b54a938f161e2415f4a918e7e239c3a24a8f8aea0e9a304c60908612a362af8a8b8e1e1a4c43d4a89876225da543c73f12dd11966a38464950b13ac32e4a83880e0bba540c2bf069217e433f8a7694ff25bc47584d50e8929f606282bc94f70a5c1614a79816e037a4fac969099227d253bc5e90bc5272e27289ca8a9f13942a74a7392e229cc4374a75890610d2539c74f1299198e337866294e30a1424a4a418906286a501ca4112e9227e05c80bd05791cee39f889e88f318fc33240e581ca11e2053c0a702aa1cea2d3c33308ba17640d58bb080bb216c424405b80b60174105445b9a66116c6a285a6916f29ac1fa4601916e36c2110c22112d5019e033807d04150186030807b04151686010801912d60a1430044af92ce12bc50185a0927f19bc49f4a6f8c3a1bf453586ec94db1c443764a6b8d221a3c15f4a698042007c08289a312cd299e52e884510b61dea498c7831102210a375c9310dd528d62288a350dc529963c18a1a94c718fc39b872c94c325c4379896e94bb1f7452e4a5f818e297617d89728ef70bec4b9402f8ef600ba4f8c43113e210da52dc2f114b325c452bc88114ab13ac3af4a4f910216ba525c88110b6213a0c7c9690322266c0c74a1992da0fd450c86e0949328ec15f87891085291e2ac85150d0228e2522c15902ba0af2521c34911a529062f788e90c0528fe17d89730fba1cca31ec96909aa1c1c31e4a0d92d62ff43648c07183927964bb8411079a2794506490792ce2c5c4834a1b909a286c421495392a625ca004c71d001117fe11585fe947b0c0c1e7c443087504061e38101079d20964b3838112ce02d4412479188aa070c3c84a3b8fc61f9c15f4a398fce14b426d4a2f82e6003416c8039145d1bee61186fb17fa301a519c25d136209524c8c7d9132128be15e860b005918462748611145713241aa4a2786a61b4c16143d587aa260a512c85b108918de4b5845f0c6d1d7605c875c944325a41358756809f013c02a80d28ebb021c3ae4a1f814a029c15e438d871a260a02bc10300ae0b021d1c3a31b29287603a8606942f0ab416049e393c60caa508c51d0585283e4bb8411078d28364bb8411079d0f5e1eb8976941315c42b782be940f01d403b87c88f27048435b454185721e4a157c2af0a8225ba35cc7110d7101e637e811d12d101de03b8078934f25a420087c4800722fc00182c08ecb1d944b647c580860622111c96b0446269c10f47c3823a09bc10341b3836606dc070473592ea0afc3f987348e071c0c4b647658e1e1f0a381c70f0f8904a6094815b075d0a76663897119ce33a43798cb30e05060e3b28183053a0b0a502c75b00c21d620dcc1d7093906c65e18bc5036206e416046518b7a1942500c92b12e9026e0c4809b0ead27fe2d98a110b6d27f63b78861108d0276103809d041527ee4b782ad0ea9203e27585b281f703e407d89828237046c09483ae85f30be415b880e821f043c16049f592d217bc474863c90ff1c5443f495d8f06238a4a8c03b02ba0622483c2ed088e2574595432592e60c944f58326920b110c19348e3910215a442147b9855e25ba39cc5410eda1cb2366c97312a21daa243c96d0abe1ce2235c48711c50396072846a8b4f03942d344c3920a1b321c5c8f707150fc647b83f085c7241417184c31869113e47b844e8f4723dc3d1436b920a0daa1b0c90506c101ae171890500d5)))) (q (q (ReplayFast.packedGroup 6 0x1e23180068107226c332808311ce25d2041c8810fde25bc15480830f960e0c57340838552020c47f889b145225a44b780490cca25dc2758881027a04fc4e288230fde0004437874f01aa154c427858301a202342db85bb01161222068ca4b12e60ae44b7887112d225b447f832d01a20b9c52d826701350356154808311fe226c514896912de0124332888110e2208c4b6813d027e27140988967156e09ac0848a2112e6062404d822302420352244c71912d50aa604188ff113628a44b4896f009219944408871104625b409e813f138a1fbc0988a9d14362b5c4b3826b1442062404d8759140a048402980d50582088c52b8972810704fc098889b104625b4440866511fe28a409e89c5010612944b3810912d209ac43886ad0312048404d8a2101aa226c33288e712e9042605b8a9c81ab25bc4b6896704d621c400080d507062814196805681ab25bc4b6896704d613ac43887ef113604f447f825b12622b5c2d487590eb6281402980770582001406a8a57055e041c084872d12e625d43a78851125223843b5877503ea0aa4246882d105e122446082330cbe067425b46ad92ce25a4021896f11ce25d2252c08d110225a44b687ef0002292c50d855315c225cc427896f0f9621bc15c874f12ee0cb4252803b08a6286c17b833706ce0d9454f44a590e223fc068896f12d20b9c52d826701350cb616a837306ea2a7a068c2f706960cec22940cf924a2552041c89b0cca1fbc04180cf11021fbc3e5884d109e154c4b3838312de239c4ba40cf9496088a041c8810fde25cc04187cb12c62b9a041c88111fe226c5148969104619943f78add15d2033c4b9888115be259c2a9808310de1d3c17b834b065a0ae43ca845312ed033e437874f09d6220433288ff145225a415c874b12ee2ad43a5897309d6220433288ff145225a44b6813d027e27140008077019e03442a98ae112de00ec0208adb0ca20b3416082ad00ee25cc4b6896f008601044b38553134a1ab416686510b6e16ec25280c1051209cc25b4adb92da16ec25282890e3209cc57189cc819f259c0678ada956b2bac4b982f70aa62b844b7804115ca0b3432885b70b761c6455a896a95d7259c021896f11ce25d2574c88112d21fbc50d8967008625bc473897495bb25cc440889b0cca21c447f8a2912d2208c4b6813d027e27143f7813115d225cc440889b0cca21c409e813f138a23fc51488230fde2adc2a9884f10c22b744b984eb110223fc04182e506da0d8c24782b90e9e25dc02f845295bb21bc430896f0aa613ac44080010e962b74430896f12d20b541b98375153d2b761738a5b059a19442dd82890e3225ac4b4896d04ce2b72574ca9d1436259c1358a21140a026c3e080530582295c47389749497154c525422389d6220444d866510e223fc5148969104625b409e813f138a1fbc098896704d6088c4b3889b0cca23fc514896915d2010c4b788e712e92ba644d866512ce208c4b680b711fe28a44b4826b10e204f409f89c514421d6c5028189013607a412b837300ae239c4ba422384462a744b7804314421d6c502818901361d6402982c1000a295c06a82af024201dc0f48975098224a4144819d01d21dac3ba85b1042a27bc24682330cbd2b9e427855312cd2ad622f8ab495cb25cc16084b5055a0cb2571c90912d52b862a98861109d2b7e021896f11ce25d20e9c63703a625aa52bc96f055a035606a8a56810713ac3f7813d0e5a0ae43a7897706960bdc041896b0e32293c1d08081067d020e22f808306752b764b7896912da1d5c04d89cd1272015a55bc89b0cca21c447f8a2912d2208c4b6813d027e27144b38adb04d602dc5028967016e25a413584eb110223fc3ab809b00a60b0455b88e712e92ade4b782ad01aa1d7a438c871156e25ba56dc967016e28a44b4826b0eb2010c4b788e712e91da609d889d14850ac6158876895b323fc1a488de95af1f2c3c1850304b6259c3ec8ad5872225ca569c0b712cd19a64b6828304a9014605f8051005908e62f985e3047219a2568c0b70182259c2aa87f892670cbc19582ad12652b3e4b888810c352b364b681cb04d223ca565c43f05dd2b264b6848113412a6e15b8976948723fc52142ff85fe1f744b9429b8536090c161405f8682017c19b4a778aa21bdc376491b827e04ec2758a9a9187224c53b408783a20c4c04387a08b4b308437d86c91235134e44986da87b325bc25885a509a6230a1ebc3d707b20b024d8c7cb07060e4442287d912e50fa621a83e90865198e272855a89c7138c33149a192da26844d888f4958f13ac38a8228916713ec60e400387b2000a3fcc71911651fde22082ee8d6f1fe43fb86b6958b1e14274848e8807100c438896e9587215c3b7884c8e0719f43814ac18512199a55fc4e30cde1982253c4a712e521fe344887e80070f5c0014ab980de037a508c52b0b5d129e50884a68e7b25cc410873c95630a1410d460d825a04ec30685e70bf22ac22d0c07f0b41283e4bb8137141d08ae3c58ab884471de442b825a825f25ac115812f04452af6144870f09750e361cc838c93231de44c84abb92521d4255cc56714652ade204897511d225a255ac08b07420cda231cc3f04e630f2056c463015a274c5dc40ad815a2f424e9cbc3178a274c5d84ab399ea33cc17f87dd12e5156e2ad88149563) (q (ReplayFast.packedGroup 6 0x72c3ef44d189a21c82143c96d04ce0a1a581c3bd0d171a2c4ba4b018e1e0f0a57fcdaf117e36c20d4c1a9057e139c1aa47f78e1e25aa1ccc30d070602dc1bc427584ea0e643fb4743815209a43a14a318e2a1bc45188450942325d439f88e7126e180a016c971005a13ac4428a1095fb10f421b4afb816e15b44984af98cfe1a0415f4af78ef2237a095c12b075901fe03f82c08e970a1406082548cb319644b5472f8e961cba57ac50f136d2bce1868383106d206634988188dc7072c371453f92d21354475853e893b0c3424e452d8d2214b2578c70f0dd92a861868aa095df18dc44f4aed8272086a575c78315d322044254ae7838a1a4c12b826712d92b96437827b0ca522e60bd88b8918718942fc88c2954b0ddc217452d8a5a2a923efc28b0ae5067e0cf82be86a31cdc3ef402d805a25c21a7c351058234a41a78d2a95c7239c3b888de8bbf1f3c2ef494b9296253a559c2130961129e39f860484331cf425341a192e2068410c891a837f04740df4a0b8292051c32885b91416252a30fc6510c3e137c509ca130b7106864b8888509d616bc0d0802d854600b254ac11d075d29ce186854682cf059c0c2866091430c0c4504a4b8f06292a016c97109d622140f98a72804b00940164035910200d21afc7790c5a0d7a4a9c73712a526663e7887910951b0e27489da8aef1b0c2bb46958f9e21f454a45a784e6099c37143218d2a0c842d3489b8d2a0c844cc446b913611aa171c3210d2a0b8a3d6cab30f5916ae55985aa80d70c84035449186421a54248445d86421a5422e433386420cca176c32105d9176634a85d888d31a54190846880171a540058be717f50ba644d82e88aef226c2bb4adf956633f256ec69517c92b6e34a8be295af2acc67f4ab78c52239c44787710b452a6e34d869d05460d5c46f45df8f062a6a025c5df0b6900b6025802c919b1b144664ab590b6157c4224ab18076014254fc88510dd2a6e42d855f132926062af86ec911325bc1c1888885c3226c1708980841b13ec5fe40a192d2047c0c780a10419077612481c303ba0fd245fc3d7059622fa10bc97312ea1cfc10b82bf0646067c40f4217842e089c3014a8f8a8e073c24b4a83983e2fa433a4a5b91d2187446a4a5790e21d5a3e2c8e712de21c447487c512d1283e494807512e527ae22f8a0e8b3b17a42ce49cd89d607cc30d49c591021e0c4234235846a260a4e0c4eb11fe1982365c6cb055126b609c865c934b22045614997816e02cc057824904a615ac4d280b70ad6265c4b987d9126225c24d2c453100e10bc17f893112e1265e22980b3015e092412982fb0886201c21d495591ce223c46a49079102203a40ec7110cfa2072460c5290eed22c60f98ace913725dc6fe84611bfd1bee60686fa90a7217c38a86ec8ecf25cc3e7885b0ecd1a565ec81c517b507364b58bff181627020e2c1cd12da1a540e2896a905f16cc2c18354905b0e5c4b7481592da121438b47958746369a3bbc77f0f0a0afa3bac96d050a227c320476b82c6214a31dc63b0ed50bf630988da854b1b3c1114049854a01244b4406381120bf403146118aba1e14308476b8bfe0b04039820e867f0cfc4d68340866312d417d83308ed325b414280c1115d1cb6142815f04d602a424082608e4f0c8459589a3066508962ff8224888f0c8422389068d5b2fcc60388b28b5b115c2d6465f8646096a32cc08b1561178e3bb877d057d14ee22b82fb088610cc4fc853a8b530af404483368afb25d44738746888f268c223450782d620d226dc48314f5045e4038116897318c42f142f38242180a16dc96d04ce25b40e5835881ff03fc17982da86df265c547435f89d2157440a42f199ba0bc466f41278ada2184440884e82130aa460e8c328107020c3b488ff0cca208c51488d3148625b4317862d0212049c4b585070fe214a42d489670ada19642b685a912ce22c44b4836f0cbe15b426d807706be12e408e84430afa0aac55283248cbf25bc473897486df110c1b74659954a25ca093c0831486158c09345a9816e12921afc56d0f960d7c1ed457d8e0e129225cc967016e12921f0c42d084e095a093c8ff11a618b4041810912d6290c51488230cca049c28387f112da25a44b3826b07c2239c4ba43e192de26c4021875b00ee25f21b7c96904ce21c40c488811086213c17b87cb10b621844b7803b12fa01dc1038327055607221b2c2fb01010a1e4b681cb090623ca093c88111fe234c3168083021225ac2838a430fe2213c294871912fa15f427585ba8213020c52187f111fe234c3178a2912d2208c3b48957094a0a1c411896d037a19940418a430fe212e4440876911fe234c316882312da04244b38ae112de292c4b98957109e1294062837106ce26e43e584eb0c5e28a4438812708850a1e44084eb12da099c23184f305120dbc1b2883f08ae0cdc15c886e824f0b1c4b4896d04ce09745418289050e143441f852908ae122419e865915360d2c1f085ff057a0b04093821e8973020c52187f1104625b425c856d018224c225cc82312da0a1447f88d30c5e28a42318968894b255c4984489866e27ac19c446392da099c25c43e3896a0b0415a833887c325a402081b30315020625a895f067a0204160438b92da0a14196c1bd13990aa623183e08447118c1c540d588c60f8a068c4630e4d) (ReplayFast.packedGroup 6 0x115c219427587fa09d25bec5d70ce62c6a1aec71106b92dee24080a902d60a2c4c546c7823e0b02049c0930579146e363851a96f30ef44694b778b8a037a4f5c55113d52cd602183830eb1016602c8260950f0b7c59a497f8ee225fa379c6f31965148e29189688e8b2a1c3a249a792d209bc4d34b758f122c62369c6d304761232581c2d315e523664b7873f10d625bc47388d90e8a132c31f468b877a1a2a367cb03085d19e62d286cf0cf22c6a513c96d0906099c588488786be0c8a3a7c74f110d1b3e6108a270d9d2dc6387862916e12dce4b68267039223ca5a2c4eb149d1b3e61085a504762d122a5c5cb0a95106659586ce85d30ba420c4b718dee26025b7c457092e10ea59ac2dd16692db642d8ae887370dec1cd46c592d61c3c33e86c4966b25b41bb8b34947b070c51e4b6b89d607ca2edc4eb0c35156e274855a8307084c0c185da85c7050c17145e18ad217825a8c0a916a12da617d88a296cf25b4141832c916325c438a88811161174e4b6815f0ba528564818cd4915b00f40c546c592d617dc36288ac91f725b40af84da8b2b217c47d41bf942a16520adc15b037d17a62f48602936b25b40af82db136a0972574c55315d12d96222892913e12d8e0e585369113026c160447b92de0b4c4444431888a24a4218445988b211ea243c96d0d121bdc2434b4583622c6a460c8c1149d2d060e58267113e2d1229bc2fb0a6d2a3e2298a8f0935059e0b382c2915b165450a88ac941b28340874b3f968227bc59f4b61914227dc5904b5f93ee10c21a8c89106a12d46135815316892cbe17684d6863333ac557431792da0c5c18c870716792b761868adc831b1c1c0c644a9895212aa590c3030a6d2c764ab87f88ae7010c1c1875a87530ddc2b9420b888601d410542a5854a0ea257ec44b15f917d6449868f0bca17d425c4add88a610ba2e4c4eb0e321722390c1530e412b6e5f48bf10c2a2cba56bc96904de08044d34ab190fa15a44244557811a142a296c5570a5908d66098c15047a08d2246c48d178528be4a187509267137c330487592e60e4449941dd8ad607140ee411783be004c08b48198dfa20623d1c11510e9136e4b681cb09b5183609f86970c19113e008800f145d001e003844e81a303443d14467800e1e8a174c2e908cd116617484588f5b2b5c3d64aaf95ae343a1b5c36b15b902b60568adc95532f3c56d446188c225da1b8c9b906e12a7e58e896c806b218401a41278ede049a405c1c5101528c65a8896c894f129c4b946df8dbe25b24f5cb2112d9266e518896c8fa31f6452543518fa20d42396c1d70e59230e4f58976910f2a7c4b846638c4e198a43fc485155d1ce62b4887e8d430454350470382621ce2370c1bd110d1a06370896c8cff1f6c34040a58cfe230a043c0a5010d0ed6381896c82330ed408c41238242048a30fc61f13350f761c083dc91db215c4ca46b98e1e1b9a082c443155100165a08b3f000a04120aac96b0a5e1ae2042c2d502a901b6036808482ab0554558479981ca34d447646ad8e1e19f4376461f8f321ab2103c121040d0b8e0a2861e85530b8c1544b5d83ae0a142b94b5b92ea239c39f860296b3215c43e8848865b25b4133832c94cb21e4532425d92da099c0e5825c94271944509865296af176430a4ac590f22b125aac8570ef221325a9c96d0906075c3b441ab83562b6a370c5510e222c82326c967008619343ac826b0dc12d462a88a3095e318a457847998f3230725a7c971110221ba5a6c4b114b12d2e222860492371c6448d4b49866e02342a98a4e968f1de44bfc88f12fd1b3e2ec86cf17890dbe1b787de960f0e9c3ef47898f161e243dc487582762c1a428c85110ea21325a2c28b04c11e663648bfe8d9f2e7c3cc896884471b3c1114005800a27ba5a1c1910242180a59eca4504ad2cee58a8967173e25a459589a3064122ce459896a96731e0c58c46df8e221b7a59bc26304c11b3e50586ce91a30fc422388d116292b7e4b6860b07290a7614e8ade966b25b405b839496470ef45914463850a118a599c5170c7d2cc6388856b016e0fd2597c99b09f63072596c56b04a60fd23bec77d14d52ca642b87791089246e2fc891a94e7114c5394b1192da072c1dd83b916211e662ec83210f322f0a593c27f09812c9607380da964725fc4ba40d5986e03521b8c37101860314403854687af36bc1eb8db0964319f437b86e6963f0d5c535871114312c763878a6b1431020e3c1888f01052c6e5e68ada9633235c52888d28acb21c42b288da812726ac04945a9861616a2589c43d0875173622185cc891b12345e24b118e0e095a340c5190d012c3e6738ade8a47010c51045118a461442586c85714120f6a585c1cf03a20af2584c04500861d12583c55914491a06340897c93db25b405489ec937f1a4c50c4209841226fc1054b058bb22fca505c5d90ce926b62928a0a843f26b410f46bf99ce2b7c68644a79252129a2dcc5bd0d7e16e22bec73f0af92aae4b4826702a6063a513c005144d266e5f9899a950707140e181cb12d60e8e4b6870f15550b861d18deb05c125464a8896893372ff45068c0715050d064948922821f30cc154405f8682017c08748ed88ca1eec1d182e19b4e36e423982e085d70bac4b747df8f06020a175c75513360baa235c7bb074623b4235472184ce))) (q (ReplayFast.packedGroup 6 0x198e5af843486831f4c44783408cb722044f14627876211fc5394049809225ba2e9c15711e10c8644d832112d116a656289708b3325a401d809a829305240a38b3e8afb0ec44bb436b86d62f0c0568361173e2e744e88bc482ef25a40b08176863f0e0c3754207863e081a2b9c7711459024e185809288bb054c5a041a986ae06a2086c10d12dd083622e820c832f065c4b4431793e60c5a2b2c7e5145d0e6624183988ab72ea44b942fd91fe0bf2296c2330f3113f62a88b8a89ef1f3c47644af966a259a1f6c3b10d150fae313855a87cb15cc4b343c78cfa2dc21bac4010ac90dce2cc842e86db1fc44be41bf92d606fc3604363946a25b21a1c7d50a59045e0078116867f2df40d5433994aa25c2039c07300f90cde00e801903610b3e011801f03610aee22f833884ef184c35441db80861ff20eac973055a0d1c4ef4175811a27820b8c0450eb50466222892b141e1f0a071c3750f1a0b3c16e82df05a625c44b781db12120fb40b884eb110215a4436859b12e60cfc0b887150ad20b3c4b8888109d6038c1f68171059e0b740ed837302321e344b8888105a625bc2b4859b12e60db41ba866315c200c4164806d0fe904660ba896681c707cc483865b07da1e34169896f0b3625cc16f82dd03b624241b1835b06da0dd403187f504d225c444082c9066e15a42cd897309d621b43df80e30e7225a44b888810ad2166c4b984eb10ee1efc0ea827712ee117c1d881350232293a0eacb4d09ee0b3415c881b03a9038e03a802b05760b0425a80e3068625da19fc967066e0b2438987f4866f198c4aa41d5896a0cfa0bac79d172105c63c68b4f0ba60b3c4b884eb12ee117c1ba837305be0b740ed890911ea0b4c4b7836306da0ae419b83e507d605c40ba815f13920f1c2d4896903aa04e43a680770f3a259c43084d5095e13f42de8761127e2b0219bc2b9110213ac4848baf04aa0a2419b857c8ba70fb416782d312de25c43c685530ac6159c4b385d3145a25a21f6c2cf05be0b740ed890906e60db4256897683b70b3c4b8896d05a625bc16f837306da0b741f681db156e25d2167c78d059e25b44b888ff0c522c644ba42cf907e25bc4b888ff059e0b541b1837306da0dd43c689390cd220fc4b78873111e25d2334c1b908ae2d3c15c85dd12e213ac312862f0c521c2c4b3855312e22ebc12a8669051200b45a44873927225c416782d506e60dd43c6882305ae1f7c312862f0e162ebc12a866912ce0a242a9802c907f1e341b6837310e625b441f892712e925560188ae0924f223c5cc483f837205344ba4337907e206c19b487386e60db449388730c521e344aa8974924f1e340a689748f8f1e0c4b846038dfa2e8a2dbc9bf12e50e7e2de84ae819f249c067431d8bd60e7a158c7c712e5081e157831d040e180a0f5c5bd03d616da153c78312e1089e15382b0833f089c0cf47c78886070c4b98075064e0cac04e810700b51d8613986fd0c811436046850c8b2b17cc2f2859487a325dc1e889c70799174e4b684850ba516062c085b28eab25c43a684f70ec21f1c3aa410d92e60ab44fd810d13bd1f064b3896900861f025d9c16b090a28fc47849bf85560c9a238c9bf12d90bbe23882ee975f0a14484825493d727ac4b64bad8ad22eae44080c6975301cc1a5832a8b5f23a44738969008625ba07ec5af01fa16ea5d3c9690802148a5d2c9690dfa183c2674ba392d2183c3214225844a25aa104c07304112e863f38a64973715341d088469733239c3324b97963619cc0d5462b82be18ac4b64b4d92e21dbc5a640fb8816103c07d4a8184d2110c0e58a80972b072c221809c92fb1a644be46bb890211fc35d897112ba25b2591c967007e03dc3ac420d841a043a516c3a711d62a5a27cc87909f1285e01584b48d7712043f787f1122e28b2032c07300ca0822197c7cb12e612d403e832f0d76285a456c8ad05811f064b3809b093e1f0256dc7d90e6521d60d18874949f04041604a2d92da217c3254331855a0cc24f1c76f0b3515264b7873f12de239c2a443d992de1dbc1ec499d88a6201c3c7465f9526197a263c96d04d6131a194c3bd145228b44c3897480fb25cc4f1832880cb25cc03e89e300c9187e5f881cd181a1692032c07d00ca0ca22bec4eb149d0d0e22f834283530a8c0d444698afa25d2106c44709862ee458d8bf308d2187c10643b392ee0adc1d988c2930f23a446a486d811a022c32d472b92d2069c01e8b428dd721b41c081828d970ec4591467792e61f6c33b4387870e261a0d8c1b10ce625a22ecc2f70e5512464b68269037a2672154c8590dd5083622384c317722c6c26b85d915b62fa424882a9041a1b2a5c9c1c50396219a5c8c9c90e852e3e4b788ef0e892e3622a843291db1dbc4764b8b8e2a21ea5c4c7dd0fb20ff21d4c28b07512a662b4881c914b259c13785728f6f16ac3d846e38a2e12ba236c1c50dc509d623682748f5b1e4c1074799848606fc4554197832e25ba39dc8a512dd17fe4b7886b0e7625ba02dc5ff00b60b022f3c6fd153113d64ba88ef0bce226427a4291852225aa35accbb0d6a335c55787a51a421eb43db8798813f027c1024b8791021ddc06347638ec625ba57ec3b115f92e160e781508c0318046d74b8383a21e825c0c06f01b92dfe549884e893307140e5849880b701bc02d43fd8386) (q (ReplayFast.packedGroup 6 0x25dc05980af019d042e4bb896712da02cc0578443019f0bec4ce40c583ae2782061c96712de218426a853f032e298a049c009110225c202ec92912190026004899712ed00264b3800904a609242b5805d018625da02ec3bd00ba26d44b8405d80ba0ec44bb405d92ee092412980090ad6265c0618966806703144ba400992e225d44478629019e017401980b712ce03042b587150492091428584eb11fe2b8c04685b30b8225bc169800908c2042c54d88b112d20dd44bb809317662504576865c801300244bb8093819e00cc4ba888f11fe18a4571896f05a602dc4b380c10ad61c5427585b30b8607cc2e0850b011a01740df8253049e09241228a3f0aae253c13c829304f606d4494892512e626f404988df059218dc3c3891e836b033c4ba888f0e8e231c19c40cf80ba00cc0608715016e259c0df8975049209142b58629111e25c4411850b09d623fc57186ab0f0e02342d985c103e625bc470850f15ea16142bd810b0012033c55381b5057e0b2411c8707129e25dc14083b90125042e2e184610e36086c4bb896b027204dc03c405d837e25d444b824b021600cc0608245049202dc000870700ba259c27e896912ee1c541278a3f0c522a540a8813900f225c2085c82312e101e647f8a8480bb259c4bb86930c6e02342858970806700cc4b3899712ed00ce08589750066020c4b840338ad606fc02e80330f0625c2019c7150066210c423825110be1bac28788530e2a1614483897080bb15ac02e89730492091403c896b011625dc31b889f05f225c42c6896e80f325c42b58a8b12d21c3c349805d12e606fc12782410b1a25bc20089770f060be40198843113e0944164885f153a1bb436180790311069e38486ec808325a40d380410cad0bfe221811f13a20cba061cadd0186114c4b9842f10b60bfc424436d8a2a0db207fc39d01fd01763ec805c86bb031c42d878b064621221a1c96b08ae19621a0c453079d06fe4b8878310dd0316090879314a61d4a061c45306e5024e06180c50e0e0aac049402f8a2e00ba085c9770216265c4b3410b8682042c4b581bf12ee04dc124824510fa25c422f821b011a142a1a0c10b12d625dc4c48253049215ac06087e912e106fe0df8976863721c420088da837f18a42b581bf021625ac4c48253049215ac06087e912e106fe38a887d0a4e25c43c188ff0bb504d62d0896a8217262412982490ad606fc1a1897306ba042c05480bd12ce04d44ba897306820b2424d89768217092412989751312042c1a1831b12ce265c4bb431b92e61f3c21b831a86bb0d0c085898912ea094c12480b701820d744b3831b086f25cc5b2873c86bb25dc1a1897304a6262412487d315b90d0e1a18ad112e10d0e4b8834312ce299412989890fca09244bb845306e50d0e4cb8976863719442da422f8c3a26020dfc1bf12e61a3c3488a93045e02dc3e3422f8f9e15ac43e8842837f262412982490d26110c4f8413590b60d0c5498844821725dc124825312ea262408581bf12d614bc388813512ce15ac1ae824904a62624085813512ce25ac29787110d2a0c6c117869315b90d764b9882f045e1a4c3488b6111462a4c533431b826a259c12482531312042c34a896b12862b720dfc5f512d504d6085896b1312094c124856b048202dc054887d0b6a0d744b589750bea25ac388887d12ea139436285f71476292418d8ab1027a1a444178437127a25142f9852d147206fc4b98445048e01dc36887fb11c21eb2085c977026a265c4b340d38216034a09ac9711312094c124856b12ee04d43f4898912ea094c127856b0182221427587150a1622a429585e5156e25d22f2c96f0bca1e34169888f104517963148557111e131434d85e48aaf18a438a814b028e23fc0b388f110e2100430141358492094c4c489710ad61fa422a898904a6092412280c5018212a45688135110a155c10d47e98f0629941e287e90955278622a83728be729ac57845e58bca17cc25c46038c0625a208fc023003e25a408f88051555277e55581a712d1274643888e9102d26fe4b98075088616da4c4c971131225dc1de856b136a28fc3c18a32936b1e0c411498992ee094c1dd89f707721c1c30589670d2a2d8c4b94845908e2934422497d94762992093c031024d22c630e85e68d87217c361489592e213ac45847ed8fda22520aac96b0d26055221bc461128610da3e3c56b0f9e1f1a427c4cb15211f1e4b3885b10fa1f1c427495f8f062eb21aac78b06a9059e56381669293023404589398e2a15a45a248f58582201401e8a20830f07cc2d98187058521d643a875691db25b4314864a91a325b40e286290c951ad64b98d05069a1ad245bc48112da15a4433489b8e1e22da0edc1db12d121de4b684811369167e229859e82c7058c16c894890e715a444081f2842b13ac10a44cd899a2e3a436c0ad06d60d842618bb111a22e722dac52f10fa1c442b485b4907f072c4c444f98d2629b21a3c4f912e10cee15a8347067520be230894306e51efe47f87be903701d45ca47fd88a60bec4af47d585be00923dfc63f15c5029e16f80a68f33065406444138802128c2e9440d881a104c4c1474d942e0caa389c96f10ae1d12375c4e5105d12ce56984b28b471e0c2d1468b92da29141ca466985ee2562248c96d0922273c4f6434192860d021a8c78106a1) (ReplayFast.packedGroup 6 0x30ac3438685054618da106cbe917ea08320f8c24912e907962758c2b0e1e19f461485510892220446089b1120e00245bb41a5985625d40b48c29090105a6314824882cb00145cf8361015a002c4b489710e1a140436b81ab17ea0bb45f48b2b02ca01e437782ed0c5e2cac05481bd04de01e412f88ff088e2c5c2a984fc82cb2e7c1b080ad0e1a06ac2238b170e32002c36b8bf513d62fa203cc447162e19f44464005800a02b42618447162e0594002897100f105964b686fd0c1e1c542a8845080f302b426182ed16560dac5d8886d16f608ba028c44706da2c5a002c971001600144b883b500a22fa424884670dea30aa028c96b0db2119c0688c2b041a2fdc1f8861d049225d2002cbf50dae119c0688c2b1852187c11d800500a220641064051800a05a400286fd041a05945fe8c0b1842305430e85510e22179c34786910d4a0a8c3508a6f00f2000413480510752021c4eb41698c3a120c37e8b2b0aa2220440582ed0d9225ac5fe89b70a16302c3538c151841014601c816905aa0142002cb17088e130c19f8b97065e2e7405b8383008609ac1f28153162e111c261820d0fd62ff46058c2118260d4c11e823703e20794002806b16562d44394847508fa08d40d28405032508ee1068c2918560ab41f88bfd1816308460a823b05da130c19f8679173a1c3c49c856912be22043538973001221ec4c642ad985618741248974847708dc11d8783185630a41348b2b12be15a444089c5015225cc52f87cb00ea110c156863887e31bec1f842ef85da130a117c61d049225d20b2c1bd0c66120c36482ed088e2cac58b8165065e1c541b08b9d05de08ba37ac6f50e111bee0b58269090220d4440800887e30cbc38d83f1098512a65fb86fa82cb02a40de826909062d740b281690f0625d452d8977077a12a237dcbf30df51b6e44786da89230ed45f489710e1a140454c84910c261e0c47f86368d43139c3504491837a09a42488b2b05da130c19f832f173a23dc05980af04a51c6e5bd872d065e2e741b04633890206f413486e10d920cbc1768361165618cc5ce46c989860cfc19787ff17390ed661484670db20ed45f4420d92d62ffc27d820c82cb059441a432792d62ff4364820c80e303d403880de855b0ab4193467996f62ec41978bb912d219e43968bfd18151b665ff896b001613ec36c470d80162fdc36b47098cfa15a457846ef9856119c0548501050a1e6a376c96d0e2227aa250c4a113e114065fe896b00161b6436b86c917d22fd2226c96d04ce1402182c44d162501b6182806c8dd7259c210882d01b111c638784708dc701d422186dd839e1f0a368c9730722280419382af14051b16494897488f70abc39f847a8cb715a432d46c392d20ab42008888834f19f437781a68423259c26a8210876708fc0c1425392ee0ecc12946b5861a29d234dc443087710cc35d83b10875188e2408b908c0318044b945b792e61804585452995aa16da224c62314ed0dfe2b1852916890bbe39686dd11fe1e0c58c897484e31124138837f05dd19ee169847f07ed19ce4b38075072209a44d7465d8762120432cc1cb068119462428a7a8c9725b4312869b0de1138e55f8a2309c508c6368823112d50d0617d83408c6f2c644ba439387260df44e2421f83ee087a319c1c3050a057c130895b001118061c889be8beb0a8c3a745f3952225ba2f2c07501ef03dc01e80de8bbb2c644ba45db907e25b22e1c1c90f41134627584d08b83223c4ba425f82a6097a2ddc0f5157116d64b7804308020e0c16981028b3b1c642ce45a5943e037a2d0c15f09e51676275888110c516564dd8b4e87d30fa44b6439d92e21e0c1ce432f976219cc197458d839a1694605874317f90a6e14d867a8b0b099c59e4433886a27e4219427f84fe2cda207c40b081e260a2c1c88113cd15d6430857489731a3c25c4073896a01cc16045578c66289224dc01700220ee424d453f8c4a2bda203c59d12e909b6136846f080e2b2a296c3bb1709149e3d28cc719a90d962298364879f0f3c0e581c507d1145622384d689fb25c4275871911021e0c431861a89a322142dd44b1838a27743734437886e25ba230c10b12e510de25884d1128d0fa6314864a83db22cc08741e783ce07b40c443cf839625b21cec971169e23fc13d8a58865f2ee458d4329877a23541d8897685ff259c42d85590dc50a4e1818a74850304b409d813f0d361652110c47f0939087e110821e84f301dc50e425382b60af2127c8ff0f06235a061c96f0ef225a44b788eb0185093647f86110c7e09da125c85b1331092647f8b38848336bc6d8891d0c020922106cc0b1841042e22982fb0f1d003e4bb896d0886042c009800f019d06fe31f8986832f160c2dd410b92da25dc1208d3d032e2c5422384c30886072c08585551b3a21b40058deb185606fc68b845305f617345b183e912ea36241de83b9049a370444f8b2b134601ac5cb8bf70dae09144b78cb308ce25c43c18881111613ac28180c70cca0ca43e5885510ca0bfc5cf8b3b0ab607545d88bf303621bec10680d512061ad46d78db1123a092645e88bb0ca61c3438e8984848b1de45cc41bf92da25dc120810b0aaa25dc12283b1037e25c2122c2fb088625b44bb84530f1d09060e589b916c106fe47f878312622e842ee81b58fc60d220cbc44312da))))) (q (q (q (ReplayFast.packedGroup 6 0x19fc2eb897708a601044b685ef126e23a42bb848109fa0f9c35589708aef01044b6849b0122182c4d4443f88de10fc21a446192ee11844ba83b111d20ef417e897088c325d44bb804112da25cc32e88e90c6a223c020896d12e21e0c4bb84610bde25cc17d86ab0c42186433b84830b0601d42bb873512dd19de4b989770bae0d0231ac5d712e612844bb46179226226444b8957108517663e78b588baf01040e5896c87570eac16145859b8211ca2bbc41d0da115962b387cc89fb25d444886d4845708ac1d344758ac611d222cc3bd0b090de61c189ab06f10c66309824885db129c22c406b85da248403542e18f620c64072868d0f76119417043738f621a34072837288b311642398436899b34843da400b80161b5a253cdeb0c6910de6f5857688271d344b944118d9225b2156c2ad12d1101e341856487ff175c4b943cf894e25ca1b5c74b12d90da62ec896c866b13f44b6423d847a25b2190c2e7064109c61ff827085cf0d4c1b5429f86d2185a035c06b1635086e11f829e80ab015407182e683730e1c1c184cc82671fcc20340c98ad21c44433405990c210da020c6a5008225dc1d8404180b21ce402040598db21764352897708a6016454c804080b325ac14181b9026e230c0eb83350435010636c86a50bb205ac4b4856912ee10441e78677080225c41fb878305a20b6422986a9078e259c13589b1174e010c4cb80410eb628140648133032a016420946a992ee25ac14181371212252410d4677879e25c44ba8ab712dd0f3e3528977082217644b486d902d6114c1e7840112e20fdc16882d90d522a921e7c96f12e219dc36c89770d4a0f3c2cf46778cee1dea36cc5d90d4a1202061c9670abe187406146c990be1bc2356c08d127119de18687dd13490f664b7885707b10a464b789750cee25cc39f893710ae239c31f85e907650876148821c8c2f0afc30b8a2a8bb318a42ec46a9861a0bec4af89728d4f18a447f8b188d4b25c44ba862904911a866638971142a16da348c78310a11a1631486ac8cf7295c5a1408185ee0e84040467992e625a402188748927259c1c182ab0925008e011802105e1006e00c801b05e116de18c86f307e111ae4b981cf060e16da1b9c4651bd611aa154c6f911ca0aa208bc4110762045a197c3bd111e0dca08bc157065d024604881168ceb2d5c2f34651890a1b9a228c48308a106962af81a48acb24ac2b243f199760fc2320cb0516ad0fc61f283f08c6f15341d08a1a8c670b4c1be88028bd325d449b87db064618fc2f4443988a60ec421c453b838614ea318c44300e518ae31487be834b1f940d24615877a18bc1f788d28bfb1c5440745b9853216e416145f18fb2248a111c96b17fe13ec11145e789f604222eec96701ea2e022ecc96d0ad2266a2ebc075120903764b3842101ba1bac02287448b4318c446a43a999760ea2230c445126e24ac230444b8c1e2c02108c96f042217c20d2c861034910f61be85d8879b1f743ec842e879325dc1e489f707990706225843d0875032e0e0879e813f032c04f422592da13044e7864080ff25ac03f82248b3b05843158968894f21ac253458d92d2055c2008816865f100433d42f185e22982116c353065e2e7a104c22d04110bbe5d882ee87e30fc46638cd08b0b261c4ba426182be099c13045438fb229742cf453f92ce0e042fe44d985120a14228421d92d6022c39289d50439012626c804886a70d4c58d8aa913a61452293c42f12ea0ef4354450b96ae042408784fb08e11406195802b136513f60a98b6689af114c17d85cd08fa1fdc5c944cd899a25ba261c2fb08f912a617d845316161a6a250c4530b991246183847c818b1204062447d88aa070c34d43658a9a21e41b2447590f21f9c421447197fa282a224c96d0ad2150a223c56911290bb61768b1b1552274c59742ef85de2ee4554832f173e2cba003c00b071e1b5c19380068833002c1c786d7039a001a035c2ef00d50fc66768aae87d7240c29343e59206335a1dac8fd0a4d0ea647e8cd6821f307c08740ad815a2fd21c7c0ad17ed002e056800a86430c8430a436d864219d21b5c32117e50d4e22385d6867f111c26142ed85da175a16ac55309f901ce0398972855b054c47a42a38b0a25b2140c89d0a7d09b644d896c84bf27a4543423d8c5211c211dc5530b3908de4b5808b14e108d6328896c8177097c4b6406d817601b2117c0bd05b205cc012420d871e09b20f3c899050102fe05f87d483cb1dcc1f541ab910200220d2c76f1329059623f8b0281a325c447f8a58812709ac2d0400781aa001a03cc61311d601463bc88d4800b25c40028b9f06c202b41068005173e0d84056897102ca119c0688c2b185208bc002816508ce30a40688971034a08d411b89691852057c4d381ff0802010c0f381a5185619f4135870f00f206ac176844716562c5c054855104c2014407484490eee26c406f407992d230a40af89a703fe010c13581a518562e7c1b080ad17ee12a4193858d00f2079458b841909ae2ec40498506846f25a4200804302be079c56b84a0846b25c40b2846718561e0c47f86290bb908be5f48bf50c3e06ac1768b2b0cf218a40f8420d92d61b6423380d1041a07346148c2b173e0d840568bf70356111c58b822f173e0d840568bf703560bb459589690e5908be47f8629111a) (ReplayFast.packedGroup 6 0x1e0c05040cf92e21e0c47f8629088d0286051896b050a06f4023802912e625c44b380cf008e00a44b3855f12e625c405083c4819f0be4358894908be074c09782bd045e0eb425a82b506760aec53e86368147028c11e8966814725dc4b9865c81430bdc2428632808f00a44ba8971156e25ba016c4850aa21c5420886510a561fb42bd84d0805325d44b3802d008e00a44bb8971008e1e0c47f896d005a072c4b9844312ea259c051896f09420bec3588453077a0ee44038663087e0a4c13b82c508ee25a4124866504ce291401d862510e202843ab897d0ffa01cc0d985410b2900a64bb89710f0603442ca88810aa613ac47f896d039625cc22180a312de128417d83bd0cc609dc520896904920e4c30a866504a2099c1a481d5014221c416381bb00e6033c144866d00521302051c78311fe072c36584a0808f25dc4b9896d0cb900b64ba897312e2259c0238239014600b40758976805b020c132896b005a0682075c96d12e61972073c0e1071203fa051c0a312da25d44b88967008e08e4075808312e6099c077896b037a0a1411280e712ed03be4b8896711fe03bc3f787f106920b52077c96712ea011c11c80a301d625c44b68083090a1e0c4408a1a81d725c4132896b021a08b2073c96b01160a1417c8aee814725cc11c804712ea25c44b382810106086c4bb896d04ce057c47981c708020be45b9889f02c608bc2cc895104b2039c07580ef096a078c0f487970146108c1f1428184ca0a044b5402d8aa625b44b8822d005a121412441a18aa625c4132896b12da23fc447822d005a092418d82d702be0682086c96d090a0432140c96d037a1da411642658b921e0c47f888f045a21dc469862f050d08e64ba897112d2086e47f888f0f0623a4282402d8c5e18941968289005908460cd82650cea25e419041a192e223fc275896d04ce0df42e4888512d613cc1968555051200b40d082c90c4a08e43838a1305561d52086c8ff12fe223c4b6826712e60df40de806d071618bc0ae8159148a1aac16b837506020aac08682e5074a05f431d412791d2184c46d4059939a25c2023c97512e225bc02388ff168d011e4b7896d12ea25c44b38283037a148402381270501011e4b3896f12e208443b7886112ea25a447784d503d60a5c02c893f0bd6011a093c8ff11ce0d7c093421192da0a0c0de897112de1dbc4b3886112ea0a14108826710fe08942aa85750b9e0ab2108c28312da06f44b8896f12ce25d44b4821b12ce25a4308896f09aa23bc4b682850ede218424280c106d608943b0862f0c7a190c10842ad91ce223c56c421189e21564108428392e225bc4b3896b11021dbc47f835f123625520f5c96709d6154c44081ea850325b4133835884cb179c0cd41eb92ce07ac1cf41278502049a116c7e514c9086e308876f0aea15ca0cdcbfd180e25ac08486d30a15065619f822c831f223c4c3416d8ace0e9a0a8c1510f0625c20a8c18f12de05441de8265008225b40b6896904d6054c42b8975142224dc473873f0e760484234872b04362c2445f82cb032220144b6897707760ee415a860b098e066c0ca83c8831f0994020896d02da25a41358153031e0a0c3f584b70ada031c4408970831f01040b6896904ca063c4b6815312e22204063826b0ada131c0a8819d12e225d449b896b0cfe25a402183bd0eae19ec204873715b1063e02085da82a305443c1897082a325dc229804112da0544241826502da25a413589711102031c2b385530ada131c4ba837712de010c20a885d0eb628141568409031d1056020816d12d225b40a8848304ca25c444080c70ada131c14185670ac625d44b580a50cbd0ab64b4804304d6054c291809b055a066c0ca8100831f05b44b4804112da054424182651102031c2b385630c7e15b4263897708a609ac0a9841503fe277c3cc818e86ef25d45aa873f11ce17a20a8c265008205b44b4896d02a605443ec897115f611320a8c04102da25a44b6841b016625dc22d8311092e0ddc0a8445b92ee114c2a3441b82da25a4020896d02a61132176c7b308b603946c887bd1b4a36ec17644138e322d12132c2650f0625c2202c07508250996020816d12d225b42b2815304d625dc2bb83bb0772182c132841b08de11dc4b982fb080a01044b685650aee25d4240814c880b25bc33c840501c201d403e4577808225b42b2848112e60bec0b6896904d6054c2bb896f12ea173420e888f0cf221c433245cd808225b42b289dd12ee114c2e689728aef15942bb804112da120449389748aef01044b6856513ba25dc22985cd12e515964bb804112da05b44b481530aca15dc21583bb07722b7a2bbc97712e60d0402081cb12d91596020896d12e625dc2298b6288c322042a9894a82db25c42bb84610aca01044b687d915f61e0c0b689748aef25ac4b8857712e905b6020896d05061594474888f02da1e6a2bbc4610cfe1e0c2b2892f008225b42f788e9111e15dc24084fd0dfd15de020896d08c215943ec8afb0bae26a22b2c97112ea01042eb856515920c622b2c577061a11843ee896b0cfe25c444085650c6a18fc4ba463592e21e0c020896d0c6a120447f8a288c6b15dc4b884610fba01044b68afb0bae26a22bbc04112d6118433f85d712ee114c4b68577077a10bc2418975112622444ab8b8712e115de4b5897508c2)) (q (ReplayFast.packedGroup 6 0x1ddc14f4019803201fa061c9690e0a030a067c7810f0e1ee4014406b80d60652061c62113e901e62aa855f09dd00d668b834d0d19002e00581cb12ce070c4b581c5074500be447824480472ffc58a8b2b05ce00ba005c96f12ce25c42c98023001625c44b78ab712e9002e011800b12e225bc4b3807912ee25bc4ba803512da120c1d8834080f31dc44938974806b25cc28f8034804725bc4b8800b12ce008c0618079019e25d203cc62911fe25bc0f2876f0abe1bdc4ba807911ce1efc571897706521a1c06288ce8187259c2af86f70d0a25aa011c96f12e2008c3b7896710c2140a03cc96f10c225d44b9829109961522011c97112ee0c344ba896f0ee225b4241859f004501260ac8316805f301c0f64023829a2b744bb400b92ce25bc061897312ea1cfc473800b004625b424184810ef21abc3d184788047259c4b780c312e621ac4ba873f11ce002c017802301a21de42a486af0abe1f5c3ed83230bfe012403c83570b4227e424083f307be03fc4b58b89088a0bcc10b85a7031103fe1ab826c8047002c241847f13e6030c4b7897512ce154431489cb0de2008c4b5824512de25cc435873f077a223c4488079033e0ff40ec8b4a8047008c448826c818725bc4ba800b00a2091409589f9094225da028c3bd111e12844bb402392da18a45cc83a30baa1df2005c96712ea002c4bb8051004625bc186862710620912011c973111e25bc43588e70ef2008a028c975001625dc5b08051111e25bc3bc8b9880a325dc1d8834080130024283403592e61f641e7400b92de25d44b3800b12ee157c47387791542114c41880350b3e14dc2d088d50aae25ca01ac4530abe1de455088611322173c2ba897306ae1a6c028400b92da00bc01a800b12de25d41338159062e057c4188779173100d601a800b005e25dc5138a7280f325bc435889111260afc2f1884e806b25d4447800b12de239c017896710c21de4011897712da19741a080510c5e289a011c96f12e61cfc3ec89290765002e4b3896f02b625dc0b1897512e6239c39f845303420ef4005823f088a198c01a89708017259c4ba802f12de21840ad897702c625b46158b15067e2fa4056877912e617fc5cf83530c3e03546588d0303362cac4d1872700f20fc465d85530bb2345c6c4849b0016119c1da85ab114e030c6e08d3d0bf61a342328023148a18bc16388d91b3a23fc1b9879519922bfc1768cd101fd008e69e8c2b162a0cfc5f480ad12ce25d44b78779005e21840ad897702c625cc2ff8b9f06a6187c06a8cb11a06066c59589a30e4e01e41f885530bb2345c45385fb0d1a119465d8d890016119c1da85ab0186370412e82891b3a0dcc3ca8daf1b62267c57f82ed117a0b2c00d8d1f1a1a008c587846112c906864b788e712e61cfc357877910c22d941e683b31666207a0cdc97702b625b44b78975005e030c3bc826711e605740ac814d151d058e22182fb0cc5056e061896f0ef2249c4ba40c392de1de44b3802f05b61554061897714ce167a061c967005e0b6c2aa896d12de26444b9865d12ed01e65cf82e717d20842017c0c300f200bc4b7896712d213544ba896d090221842a4897312ee1de44ba814d094101e64ba896f12d2259c26a807912e621ac2a4407992ee00bc22182fb0cc500be061802e80430064010402f92ea25a44b3802f12ea056c4b4807912dd056e4b6865d12ed00be4b7897309ea00ba03cc88f00f100be4b789730c0e00bc2ff412b8d761de4493402192d6008440089c30255008e4b584fb17fe2fa4199836d054a008a070c64b0c52038437841358aa21c444d6410d94d20c8205dc0bb12d9030e4b389690dfa030a011cbe9161e0a7401181b1044503fe68f801b0d7d03be37e861d06c503ae4b98d05069a0b8205dc2670175038634e84c4801702b400540d18abe2ca203fc96b050a06f400f8021026a271c03f40a18c5e234a044cbe9032a2fc45d88969173e14540cd40818a7216b452e8b6d12e500a64b38971005202844b680810906216c3c18502810300a44b3808110b6154c4e28970810302044ba80d112e223fc04480a10102259c16a89770c5e289c53940d192d20344313897681a30c344b8883111d20bf2044c97101121e0c4b3802910b6140a044c081014225b44b58975011225a44b881cb11fe12741de88e90c26236c3138976811325c44b5845712da0c3427581cb11fe1ad424e897709360eec51387070c5e2914457808901960a2410f40cf8ee21a9a05fc6a70f0e2a7a050c9710052028405f847f12bd02fe050808112e2259c4bb83b108a604a42a340a386461442050c97512e223fc3148b38810300a44b887d112cd011e3c1885b0fb208b41b7402d88c625b2014c97112ea00a401688ff0c522ce2016c97712e600b44b382fb0886114c5418432805b00a44ba8971005a23fc3148b38805b25dc01489670abe25c40168715110223fc314878300b100b64b8878300521c544b3897112ea00a402380a3014200b404087ef0fe2217c2af8aad0dca143c27483550b22140a040c9710f06259c4b889750052011c05180a111c600b64b5845f129225cc17c82d306fa0a5403682f707420c544b4840102b609c43b5843d057a02fc01d818b0102069417282af005a1dfc3f0402d858a143c016408181020cf40d781ad01c1028601480cf12e2) (q (ReplayFast.packedGroup 6 0x100401d86470726040c039407f92ee017c1d8847f14e501b64b9897700be0ec44b8896700da25dc313805e80db22042a9885b00da212452e84530a8d00b64b88967000e00b2036c967000e1204016405f92ce001c4bb845301921bb402f897512e21c64068824911021e0c1bf85950692094450d405f92ea259c06489730a3e1bb44b8893700fe25cc4b380c90dda072c067897712e2114c27588ff0e32002c133805f12ce032437681cb12ee25c422988ff018601b44b640c3861a120c2178a270c5e0b5202fc8810aa619fc11d878310b6056c425897b049a017c3dc834914ba054c418843513b60c6c100818880ff25a406186130bde23a4382807f0c8a13f43dc8af90a7a146c35187dd10620a6a067c97111fe18a459c40c992e223fc4ba80d7019e25d4014897712ce001c4b88719019225c44ba88ff0c522ce2064c96d0192072c02885530f060dfc2ca893104a2290a06bc9690c262ce2068c48316c5033e4b3897112e6033c4b98967000e25d44bb8971061a03440148977019225c44ba88ff0c522ce2068c96911d203444b488e90c2625c418684eb11fe1c642a881350c062e9437e82c308a212644188663088a220434f40d192da120c41882fc819f154c42d89c4819325b424181530396099c5888adc817f03844b640bb9b721612052cdc1094d02462d584cc810b05c44b34079819225b2036c1cb0906114c186849b012210d40fd818c80bf120c063402d92da1c44440855314961f6c3eb8357163e0d8c09684e70b0206a2003c06d12d6017c4bb800705f611f2003c97512e201b44b5802d000e259c042822d111e070c10d89b500f102164b88083000d01e63b4896880db01b40038079080e25d203cc97500da03440e58007111e25dc02f897108a60bec34d87de80db25c4003802d00be25dc4ba802900da001c11e896680db0a2c0e5865d0d620d041dc83bb13ae117444f89690db60952016c971000e259c036822d0906121c016406d800e1aec0418974805b001c35d8429083e1094213841d00be25dc005896712ea00a4447802d026e23fc4bf812712d208242968083045a02041be806d010a2d4c11e89ab0c9e18a409782ab06ea035a016c975000e1aec4b3896b047a0204041401f88860a8c1848662800f017c17d896700be25dc00384431506198a003c97512e202fc00384810631006e0528a470f1221f438c85530a5e211452484e5032e153a003c97112ea02fc02f8969090209240b4862f001e00b405f89dd12d2120c2408169049218bc02f800f01de259c0408c2b0c5a189447f878305f6370423b846f00f2001c05f848102d2017c007896913ba02ea003cbb10aa62e7c58a8515067e0d4c1c7832701aa001c4bb805f0ffa002c4b38a25003628345828337059e18c200dcd0500be36241a68d171a7a36741f585ab0f62039400d80cf003e0f5c3dd84a705d210dc2398db90f2a11943508034819f25dc02f84eb01cd006e69e805f1b3a25dc00589670036033c07583e5197614c465940ef84c62c9a073c45306ca12d42a0848e819f0f4c07383d4817f01e44b3896d0c5228c205ec8930bf212e2040c48109062e8453281b5049101e64ba805f12ee259c22982fb15061a6c028807900be259c541897500a200a44bb845305f61a6c4b889b5001e02ea03cc96911d2184c355897080bf25c44ba896712e6017c03c896d00fe184c47f81cb12ee1e0c308821b010223a454b87a30c7d02e62cf85268103114c18686270a4d01fe3c188e9090612043d1807f07ce1f5c4488a1b0e061eac46e407f8f061e8c0df84c90f061e8c47488d70d5606fc449855d06aa1ebc1ae407992ce01e4040805f0abe2a2a03cc05f0c3a259c37e808112e625dc03c87830abe2ad44ba80ef018e2a8423687a30fae02e458c84d30f5e01fa05cc4810b3d01e64bb86270c3a01e40e584830f06116456e407992ce157c077405f92e604ac07f805f12e602fc4af405f92d225b402f87210051017e3c1896710b625d43d18029001625b43c1896904ce072c43b897708a6259c05d852d023e054c03c80bd0172227c5cd8aa1100e00041e582b700be27441a4824e817f25dc04080cf12ce05744ba86270c521a9c3c080be819f25d4067848102d1033e4b387830abe2a840e5815d025625d44bb845312d202044b98547029a126c2cf83bb0f461174067415d810225cc095896715b625a411e814d8e4200a207fc12b12d225cc4b380ff12e6177c4b340ff92da03fc0e580bb005104ae4b4808112e6259c095814d12da21dc24187830f4625d4094815b92e624dc3eb8952829b0f1c4b3412b92ee114c4b4808112ce04ac4b389730a3e02044ba8351126e291c3b3881111fe16a43dc412b81a2072c1338975078e21dc479815902ba125c04185470cc6201c101875c817f02fc4b640cf819e1a9a094c8ff06922dd2068c96712da19f437b855f0d7102064b8896712e603444b680810902120c3c187a302521f5c1a481f0825325b44b38881148102064b580d112da0a144bb808b03a6075c22a823712e6259c4b8878301021f644b5896710b604a44b4821b12e9020624d877503de1ad4040412996a6154c1ed40ff818215543c1824a81a325c44bb80d112d6022c4bb845512ce1bdc31488ff038604a42af84d912ea125459c81f90875034610e802880ff) (ReplayFast.packedGroup 6 0x1c443b807e80e3003c4b8808112d6054404280930c5a01c40454093810a05444b8808109d625ac38c868311fe1e0c48c88b5159d022e38c837f160d007e216801e810b01fc47d800e8103003c05b897100fe075c3c1870b012625c447f8b1912e9015e4b9800f12ea17b402b40598e2a016203fc1cb001e25c4186878312ee114c47f89690c2601fc05c407192e223fc48d807080ff25c410d897480ef25cc4b788570fb21f241ad821300ee163a038c9710ff22c742758841068d018e275806b1072240202bc96f072e25cc39f892f07ba060c28c877302661db200dc5c50bf9003e00d862912e223fc3c18063001e006c4b880570fb21a44497878302a218a447f844701021a244ba888f05521d442d1872d11c225ac2848569034d018e58c897480af25c43c18151003618a447f84470152020403f800f06ea010c135897712e60e44038897502d2086c55b815f0ad2195c04d83c500ae018c3fe83c70f810206007801b0e7225a2016c5c70755006e042800f12e21e0c2c1802d12e2006c04040858902003c4b88085012225d410d896903961c5a042c97712e61972040c8ff0f06160c11588d280ef01dc2c5808480c725ac14280630116074c251406d89022b3404389c8801f01b4007897502d225c2036c97702a2003c31487150ad201fc0368391010225ac33e83c7103a25a44b884eb110206ac47f87830c36193429280fc80db003c4b9895f12e1006e4b8806d0f0611d2007c975017625c40688971018a25d400780bb003601fc13580a3049218bc25b828901ce2632068c31912d1006e4ba80e10036054407080d101c9039e2a989070b122712072c5530e3225c42ca878311020dfc11d8907129a16241288ae881a30384068896904d603140a880a912e2165447f82b905aa18bc25b80ed01e61224229897681c3031400780e080470424086802281c303444b4807f131a0312011c0230211035e4b884eb11fe1c6445c861b119a149410a854a81a302ec4ba831912e1033e337893281931e0c23a8a42818b03244b480bb018a25d2064c97100fe02ec4ba804304d625cc3c1888104920244063862f0c5a18942a985630cbe11e43e587c503fe1d6a062c31912e1028e4b58285015209ac25b89710c5e0922048c7830091008e01180a30641002e69e87a70d42024434680e5001502ee05d83bf078212041f781cb0cd502ee2408b690175030e2518056817725cc4b8848112ee1e0c0e5859f09360c4c4e4804904d2095a03fc07f12de25d406280c303ae01fc4b9848112ee150c05d40c58ef20a44473862d049e25c2061c0c312d601fc4b98971018a1f5c3ed812912e9031603f80ba818701fc4b980c30fb202ea061c97708a60ec424080c314ba151a061c07f017725d44b7897310ae1de45948291029e1522052c88100622a74471839481470524246402d8fbe05b401640818762031203fc96f12e201fc040802f12e902064bb88ff12de1de43658443021501fe4bb865c80d722045b5405f8e320f0a024c56d175500d653580a3057d008e32085e708e2043a00fc96d00920f82005c7bb08ca1e5405280bb086e0ba2003c977001625ac00384c312ee001c4b9801f004625b44b8862712bd008e4b3800712e625dc1d8800b12d6075c00f848109561f74011885b0aa62bac4b8402392ee002c4b580070762075c110801f80be25ca003c07f0c5225b40618483003e032400580811b1225d43098b1512ce001c4d18b2b00d60cfc6158419071e073406a8b9f0c4a18b46ce802307d625c42a98d3d069a345c2758783110227142988a2510ca21546598d0507521edc2db80e5006a11943ca87bd014a0ba421b82410175030e4bb80c9001625ac03f862912da020422a8b62810301fc314896d0102120c0614081803e03244b3807f0c52184c4b4896d12ee18bc32c8a27010225c2064c00b12d601fc314896d03ae184c4b4862f0c4a18b44bb845512ce25cc06480cf0aa60c8c42d8aeb12e1033e4b6830d0906289c21740c992ea25c400f80828187007c4b389710103154c016407f92e209244ba406d8c4a17d41a4401f803e18a44ba824912e1007e4b3897512da007c0408970803f259c003800b12d601b44ba8977003e25c427588ff018625c4005896b038601b44bb8455003e2c8403f8974818725b413383350386115459089730aa60dc442d87cf115e1134144862f02b20b8c114831710d2086203fc9690c2623a44b9800b12d6001c4bb896710b61f3c3c182fd03d609341de851705fe1e4414c85bf0185007e036800b12d6070c4ba897708aa259c34a8973001e0cbc4f083b9003e25a447482fd12e101b64ba8967111e01b403f848312da154405f897080ff25d4447807f136a25c2061c96911d200ea03fc06d12ea259c005896b12ee25c44b6845506321f44124896912e618bc1338b11147901b64b3822d12e100b649889130fbd002e005806d0d7625dc03f83b10cb200b203fc00b047a259a036c967000e25c4036800a80e725c447f84eb15ca0ce2036c5c9010625d202fc9670fa225c201dc969127e0c74161402d92e6002c4b387d112e1002e005806d12ee017c221802985f610e2005c96700fe154c4b8888100da017c240896d0d0227f43888029005a25dc22183b10016259c17c82fb094212a42588b9305b205bc13989690b1a)))) (q (q (ReplayFast.packedGroup 6 0x22040c385b302fe27bc257896f0ede1ba4462875e80af006c0258971000e011413480b703962a8c146827d02d6120c02b8059061a0b4c01b405989ba25ba02bc30d000e02dc022814304d2072c551828d04fa05ac0a0848307b20b4c01b404b861a001c0078269016e25cc2218381018901160228007016e120c0e5870a808b00ec02289691056033a022c00711f601140018971009606142b485fc809700ec4e040458036001c0e580b709060114186883312ee0ec432c859f12ea25cc36287d908f6264c452896f09be00ec4ba88e7114e1cfc465817b0cc206043a44045807625a441580ce8077001c05b848300ed006e00380b7090625c4440807712ea006c001897109c205140a180070ca615e42a884db11f61674267401b803625d201bc275073600dc5448304806f0fe42068a8907ed006e01d8969008a25c42418007016e0c0c001800f0dc601744ac854d00ea0e0422188fb0aa201dc0e58269168a006c0468a790e3e010c01b896f156e1822022c48312e60c3400381cb00b210c4022803b12d211ec00188fb0aa2216c02b82c31062012a02ec30300ee1fd44b88b8309d62204286404b92e6001c05b848310b6072c218896908f6000c47d855100ee25dc02e857f009625cc0468081104220a415087970e8e1534463807281031b343ec859e8097012c4b8405d92e618143ec859e80af25cc28e805703ea0bd202cc3b112ed015e2de821310761512022c30d007625a44bb89730762120c0038a73039610c40a3847b016e01dc3858831008a08fc4b788c7118a045c02b403b861a03042418007016e01dc4bb803b010219744b986fd0aa203ac0e584ad0fb2016402e82c310b60edc0f3869d16fd0306186848312ee072c2cf803b151a25aa040c14b00761bf400185510906001c05b807712ee03ac4b884eb110217f42bf858900e615441d881cb090602041818b6108fa13e44b540818396000c2418973061a10c441e85b88077001c47d8483000602dc03b8977076203ac32e805914e625cc49487d9007625cc42d8553053215fc040403b91d200ea03bc2890e2a12ea02cc05d000616f402c897080bb22044b840598aa6203a001c003000d011602e8974800703040e584830e1625d418683a110620114001830d12ea120c4188779173101164b782d70731000e18681cb09060114001859f12ed01160b2896f12ea01dc477830d001e09a44b9808508860e0403a881b055e0cac4b88533020e127c02c400382ca25bc3bc87d912ea24a40b2896f0afa1cfc03b88ef061a072c13480c10bfe03841cb837b07020e140dc831f01a2144c39187451326084c16685eb121e24543f986b7008a03740018977058e0664119824301f2127c0e086bd081e030a070c96f0e7e23bc07040c38c460acc1e8407792ee25a407689710f1a120c00781cb01820984144887f12d623ec0b2896f12ea09a431380c30cba00b43498279023a04644b9820f08f6039403b40ed8762120c0e580c104c20a3c0af827f061a0e84182856108160fec1fb40eb8c5e183c26d40e592d617dc11886c081c3281c496871281b325ac22a812e808b01142c585dc813325a420081da812f026404b82048083010400340d784e609a437340d1870e0e04068897281a725bc559876281a325d44b7873f0765030e16f82dd03921fd418580690eb9028e01e838100ea09bc29f88250146209c1b381750095013616f816f009902ee440801a814700f406940a180de03d406c406d92d209bc4b780430802076c04d80c303150166055838101b1008e5cf802312d100b6016878312e100b64b8890f000e00b402c882311fe028426d4059805a001c51b8059016e25b43148b3080b328dc02c81cb11d90166051802d12ea25bc4bb897100b2045c0364059800e028c4b7802d02ca25c4440891112ea250449d80bb0ad218a402c85e109f217f447c8246817725c440a821b12d101b610d8968805b001c4b8890f122225dc4a0893b11c6096c440896d1086072c134856d0176034435d82250cba26a412b828912e625d42ce83c310a2216430684eb0a6a255c333867100021cc4359806d005a16c2068c971121e250c3ef40c59036101205dc91112e22204421856d000e238c4b681cb121e250c4b4808b0fbd02e622780391649028e4ba897101462adc4b640a392e2243c4888943000e072c57d87df11fe1aec4ba870b15c5024e0e586bb0cba26a432d897281171aec38b408592e60e041ff4041801e01044b64081920e25c203fc00f06d101c642e838307b5007e4ab8412801f003c2418977003e18a4007897111fe01c403f83ed14e501fe00f897100e22adc4ba407182a2007c007862912e21e0c47f8447074225bc1cc82d302d225d200fc00f003e18bc26d401f801e0c340e5801e80af25c42758ace803f015c4b8896f001e02dc00f88ff00fe1c5c367845312ed015e00780b712e21e0c00f808112d623fc03f80570e2e2de40078add12ed015e00780b712e21e0c0a888ff00fe09ac0ef81e113560de4579854d0e3213ac1ce82d50c3612bc49a80d6803f003c05b80850e16077c03f826b003e078403883a106f225bc312862d12e223fc018808b001e02dc042870b03be01fc135801f03c201c41d0837912de18bc4b888c904be20dc334805681172d1c4ba408592e202141248974810b) (q (ReplayFast.packedGroup 6 0xc3404281070886156c15786e300361a4c016802104de055c3888079009606444ba8403006625dc23e83b108a612a445583cb117a25c423080a280af02ac07b404d809225cc020800700ea0e04007844304de12d404e809f012e10ac4f2404b84de055c32488ac809325d43ec802680430c3400382df016a029c026880d09da256c2b4801b0b820084016869313fe11242c3882512ea25cc49485f08043001c020826f12d6070c22b802100a6012c2da86c70091014e4b9838105610116022862712ed0116022896b0d26006c01681550caa1b7a025c2a70b35011602280070dc22342022c0e308fe25d44bb804b12ee0ec44bb89710ba610040228973156e2282025c96f022d011602284f6809325bc02185b500fe09bc20086e102ae064c40288d1131d0116022884112de20e42f9814f0ade18aa022c96d003500de00d856912d9009e494802d004d00d64b983070c0100be1c8802f12dd00ae08383fe803300ac1ff400f92e6110c17d832a801315b42b482568003001c004800b090225c400d80a9039609a4007803712e600ec4bb83b10a8600044b880350436003a000c96b0686006406c82370e82188c09c809502e60004188849b16de122c0fb8b0d141225bc03882d1008900d64b8800f007623fc01a877f009500d60058481001202a44bb81cb093627244c583b113e2110457e859f16f625c4007803b08962af4229860f006e25cc13484e300921f2c42b885b014225bc59180530762072c27684e9089e125c164811b141200d4380405389fe04e4029897702360ebc16081fd020203ec375405381720af2024c00b12ee12040e5849b00122dec4b8800f0076112c0548abd006e25cc1d88b650036150c1ed8a09059217e415e84ff09da113c4b7876f0091012e448881280931cfc0694045844e18e201dc00b001209a40e580a90902095c4e4803b12e2086c007403b893625da01bc00b0cba25da007c00b001e19744bb400f92ee002c004800f12d2057c04c84a3134e0484200804304ea25cc24081cb01520984147872d12d609fc43b826912e2006c1d883f7017a102c01b802d15ce1f6455d403795fa03ec1c680db0b761ccc443806c801f25cc24081cb015225a45bd872d12d621dc3878971003625bc42b873f12ee0ec42a18b651586084c4b783450e1623fc3d48960801325c401b800903960114005800f090200ec1448715082e086c4b4403b92e21e14098811509d622040f9894c806f001c4b8800b001e00dc01d821b12d100ee0e584810036057c3c180a4806f25c400484eb0016001c13481cb090204ec09f803712e2086c007403792d2057c3c18037007625ea022c00712e2002c0e5800f090215b42b48717043625a2004c977001e25c400d800b001204b4098865d12e61f642524009801612044b8801b1102001c0e5800912d6003c4bb80450d321a4c34b8777153a26a2022c48103962204004896b005a19744b987d912521d4201dc88110e607cc2b68256806f0a2438a830e804715b42b489a8801309a400489a0801f003c4b9800b12ee006c0e58481004625c40038269093627240488256804725c400d895e801f002c32e8976801700dc01d8005003625c43c18881018e158c2b38478800b001400d87cb12e21e0c124862d0c4a0c8c12d4005800e006c4b88a51008a01bc002801b0f06216c2814005800a0d44064400591ce32cc6158007001e23a458b89710b5e25bc4b4803f1a0621c4134801b0096026c178878300921d640c5805307ae072c25b8d89000a294400580e900961302005cb2b069e06744b88d1717d22e7c1b080ad06a6187c06a8cc700461f7c6ce800a809718bc1244045800e16bc00d8783009209a43ad885b0a0500fe00d87830092263442d8502807700dc003800f12e600ec43888e711d216bc4b7896907221b8c01f80b30c160c1c4df403f92e625a41068391001e09a440d80750396082c22180df00c2033417d852900fa0ffc3458a450226044408384770316260c0db82c0807725cc0e589710f060144332402b865600ac03389b2806f05a44b840278d261d4200dc9750036001c05b81cb09061c2c4b888ff0f062c62011cbb1173e2cbc1778be9011213ec0114003800e003c05b85db09b6006c1348a81070201d440d808f004e120c0e5800312ee2d843e88970804f1d6c013817d02ee05e409281228007001c00781cb04d202dc4b9830308862a041c0807510360214090832b055e019c08382c1005600dc003800f04d225cc40d81cb08860c0c1c080750656019c0428107058202dc01580030b8a120c2a9803b0006001c4b98381001e09a403a80b71036072c22183030656019c0428107058200ac2a980bb12e100ee25d8289120e25c201bca79007e00f44b78969097e136c0b084bd0b2e1de453f401b800e003c0e58269016e006c01d803712e100ee4b9830308860e041058075103612cc042807b0a0100de4ba8037008a120c001803b061a072c025843112ee19642cf87d900ae0e7416140579102018a025c3b112ed00de01b84eb0076012c0038483039602dc385404b91fe08a201bc30d000e09a405b81cb15460a3413e816b0906012c16980368097120c00380b712de0c340e589770126167a022c03b0036001c13480b70006050c0a280450bb6012c02b896912ea15a423d897109c2) (ReplayFast.packedGroup 5 0x25c200ec01d0f0625c200ec01912e621743ec8975111e24a45ad896f000e0e0c12d4019801200644b4801d0f0625c200ec9750c26063a00cc975003224a400f8007111e00744b68a8102422d6c4b7803f12e100764b8801f00321f644ba802712d6070c003826f0046110c00e805b111e24a4082812116b625bc021839100ea1b744af87d101c62094027849305d5007600f801912ea223c49480070fb2009c4b5810502422d6c4b7839104de110c0118075003a0cc2011c0190fb2007c0038075088625d45ca809d12da070c011401992ea0024003802f12e22204004878305f6007c0038075088625d400c80370056072c1f4402b803e0024003844305f601d4137809d005625c43c189750062007c004800700ea110c17d826f013a00ac4b88975111e006c05f4031878a020a00cc9690db6063c310861912da006c0188a9d039609a45ca8a1b003100de00489710f060bec00f800700ea110c4ba888f038a245c485896307fe0cac01b896904de0274103802b10e2239c498801b12da1a4c4b5896f00ea110c137809d0dba004c294806500860b04058805501bd00de4ba888f000e1b6c474896d04d2081a015c01f0ada154c00cc97300ea0062011c02712d5004e015832a801300244b6801312d61a4c1f44009801219744bb4009801225ca009c01312ed008638a8906803f01fc0034013802625c44ba8021043625a2009c007003e25b4004801304d225cc248847d02e602cc1f0401f92e20ec435d81c3068225cc3ec88e30f0625c2004c0090f0625c2009c013000225d2004c03d0076006c003826903961f6435d804112ea185c022807712e200042758b6d00d2021c06587a1084225ac04688830b62002401180370b9617442ce860d00be0b0c397801e808b006c01d856d018d010601d801b000e09a40e586bb06220c4c4e48009018d00f601d801b0fb225bc42b884c807722044b84037806e072c4b48975011602bc01d4037806e25cc32e8976806f006c4b887d912b900ce2b685690aa619cc4b64021800e00844b6815f046a072a010c0330e2a15a44b88037007a00cc01089710e2a15a403589070296010201ec78312e213ac4408a59091e09ec0c3403791fe25c2019c0330c4e25da019c0330d261c3c00d8629006e0fd2019c96b000e01fc18681c308fe00cc579803d12de25c432d84ad12ed010638a88ff0c52059a01ec0ab04de25cc02983810bc900ce4bb862712e20b4c4b78ab712e90086010862712ed00b606f85c50eb50086016896b0042001c3ce8252805b001c137804912e601d41c0804d00ae0104003804912e601d41c0804d0ad200f4022800f0346))) (q (ReplayFast.packedGroup 4 0x73c251897308d600cc0e1896b039625b43878039038a22dc06b80f1004a1b0a00bc02712ed004e0e1896b039625b43878971038a008406b802c802325d40b48970801725b45d68785002d000e4ba800312d20c644b8400392e6002c4b681cb12ea000c0288244801725cc001800b039625d40288244801725cc001856905f6110c4ba8245001618a438783f5038a0142005c96b03860ef40058976800700a44b98443000e09bc03a8031013a25c4003802912de00444b98443005e01d41c880030056127c17d8012806325bc0e58a8312da263431481dc800700a400389750dc609bc4b7800302d225b4305898d09820a24073400382d2000a017c62f12ea09244b8402b808609bc4b9801100ea0e4437185a4802f29ac03c4015815e00542e140118022005c01a40098762002426b4005800a25b2001c00312d900a603f8006804f00240144023801214ea00fc009094100760048626803300242cf400b971a0026004878312e100260048975111e002c47486648017002c3c18970801700244ba800b0c5e09244b8400b8012001c4ba888f12d209bc00581210f8a1992005c9750012002c4b6816912e1002e00d801d001200644b98975111e24a45ad896f000e002c4ba8007015e0002005c01f008625c400580471011007e4ba89690632) (q (ReplayFast.packedGroup 3 0x25dc00c83130001000e003800312da25d44b88005000209243c182c70c5a11e2003c01112ee0ec400b800712ea25c400680150c1e006c00589730012007c2b58571001e18ac4b7400b8026005c4b8800d002a183c00d8569170e04fc00540158c5225a40068971002225dc1d880170e1e25d400d80150ad2004c00b800d003625c438783f50d1e2e1a00ac9730886007c01381c5165a1d9450c898d0c5625ba006c971000e25d4000800d0626021c35680148037045409e856f04d9005e4b5897100260044011895f12e5004e00d896d002200744bb400f92e611ac019803900ea0e444ec800f064a0d2c009801703a2) (ReplayFast.packedGroup 0 0x975000e25b40e580030902))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400084008000000000080008000000000080010008040000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400084008000000000080008000000000080010008040000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400084008000000000080008000000000080010008040000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 78, 87, 100, 115, 159, 175, 219, 230, 235, 250] 0x400084008000000000080008000000000080010008040000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
