import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xd219431825) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x13e25c4781f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23a4738c9)) (.fork (leaf 0x12622c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc214426849) (leaf 0xd5da4346)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1be36c6985b)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xb6d66234)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x16e2644b893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xee5d5254)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d21a432849) (leaf 0x13583a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1be36c4f89b)) (.fork (leaf 0x16a2b452825) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1e634c59873)) (.fork (leaf 0x19e27c4788b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe25bd24e)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21dc39857) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc758723e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x19222424809)) (.fork (leaf 0x1762744d81b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xfcdf225c)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce19c31847) (leaf 0x10d613424))) (.fork (.fork (leaf 0x108139) (leaf 0x2023e440879)) (.fork (leaf 0x1422744c821) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x2023c4748d1)) (.fork (leaf 0x15623c45883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1e61d439853) (leaf 0x126645274))) (.fork (.fork (leaf 0xae12423843) (leaf 0xbfd782ee)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x6704e)) (.fork (leaf 0x1722644a889) (leaf 0x14a864))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf5de4258)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1b435865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ba36c6a8d3)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16625449883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xe75c7250)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xced96242)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ba2744a88d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xce19431823) (leaf 0x102dfe260)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 19 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a233c48851)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1a233c2884f)) (.fork (leaf 0x14227c4e891) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19224444809) (leaf 0x13d673282))) (.fork (.fork (leaf 0xae15429843) (leaf 0xd9dac248)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f636c6585b)) (.fork (leaf 0x10416f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xca13422843) (leaf 0xbbd702de)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x85)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf1ddc256)) (leaf 0x37c3f8600bf1742d84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x114e22442))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1722dc5a8b3)) (leaf 0x1ce2bc53827))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1a224447889) (leaf 0x148689510))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe45c1380)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x116a2b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xcad8e240)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1b627c4d81b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x10aa13) (leaf 0xffdf825e)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 11 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 3 3 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 18 6 (by decide))⟩,(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 14 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e636c69893)) (.fork (leaf 0xd219c32849) (leaf 0x110619268))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ba3544e895)) (.fork (leaf 0x15629451883) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f63dc798b3)) (.fork (leaf 0x15a2744888d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xdfdb824c)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba36c4e85d)) (.fork (leaf 0xf21d439865) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x10c147) (leaf 0xc357f2fc)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17627c4e89b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12e82c)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x10e1d9)) (.fork (leaf 0xfa1b43284d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb2d5e2ba)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14685c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xea5cd252)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xd259d338)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x620bc1682b)) (.fork (leaf 0x14227c4d897) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x105603262)) (leaf 0x1be33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(prev h 5 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 21 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 24 3 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c234467891)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xda19426845)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1d239c54869)) (.fork (leaf 0x18624c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd7da8248)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x1f636c698cb)) (.fork (leaf 0xde19c2782f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb8d6a236)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148860))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12b8a6)) (leaf 0x17e2dc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ae34c4b857)) (.fork (leaf 0xda1ac3182b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1de39c578a7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e2bc4780f) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe35bf37c)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe37c6789f)) (.fork (leaf 0xee1cc33837) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x120810)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17627c4d88b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xfedf625e)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 11 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 2 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1bc33827) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822844e821) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x12681c)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61ec39833) (leaf 0x128649276))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x11e80c)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x610a212422843084)) (.fork (leaf 0x1b22e44c889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xf7de825a)) (leaf 0x1aa324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b235464859)) (.fork (leaf 0xfa1b43584d) (leaf 0x13783e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb0d5a2b2)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16a2644a893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x129822)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ce38c63867)) (.fork (leaf 0x1f61ec3983b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xd0d9a244)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xda19416825)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x103e00260)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 23 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce1bc34867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xda1ac32863)) (.fork (leaf 0x1822844f891) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1de39c5786f)) (.fork (leaf 0x11e23445883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb615429843) (leaf 0xdbdb024a)) (leaf 0x1722dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1021c437831) (leaf 0x125643274))) (.fork (.fork (leaf 0xca15424845) (leaf 0xbdd742e6)) (leaf 0x17e2bc558a7))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x5602c)) (.fork (leaf 0x115197) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xf3de0258)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1368bc))) (.fork (.fork (leaf 0x10313d) (leaf 0x1be35c678c7)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16228448889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xe65c5250)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e42c839) (leaf 0x13466127c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x121892)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ba2844e895) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1308b0)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 3 7 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 19 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 15 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21c434865) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x14227c4e89b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f63cc71873)) (.fork (leaf 0x15e27c4888f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xe0dba24c)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xea1cc32855) (leaf 0x12c651278))) (.fork (.fork (leaf 0xb214424809) (leaf 0x11f80e)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x18620c21803)) (.fork (leaf 0x1b62744d893) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xfb5ef3dc)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f63746d8cb)) (.fork (leaf 0xe21bc3582f) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb4d62234)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x12a8a4)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021f42e83d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd45a1246)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x15e2ac1782b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x101163) (leaf 0x106e06262)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [21, 23, 85, 87] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(inc h 24 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e2344678c9)) (.fork (leaf 0xd219422825) (leaf 0x10960b264))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x20230440841)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23a473869)) (.fork (leaf 0x18622c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x124818)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1f637c6d89b)) (.fork (leaf 0xde1ac2782f) (leaf 0x139842))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xb7d68236)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x10ea1b)) (.fork (leaf 0x16e27c4c897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xeedd63aa)) (leaf 0x17e2ec5783f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1be3646b857)) (.fork (leaf 0xf61bc3686b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x146685286))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xe2dbe37a)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc2b837) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc7d8830e)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x13a2340e80d)) (.fork (leaf 0x17627c4d893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12f82e)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c22844e891) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee3d479873)) (.fork (leaf 0x19626c45883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdd5b324a)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13b846))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xc0d7a2f2)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x72064)) (.fork (leaf 0x1722844c889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12d8aa)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b235c4c859)) (.fork (leaf 0xda1ac3282d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63cc6d8d3)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xe7dc8250)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ee3a473867)) (.fork (leaf 0xf61cc3583b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x122814)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x1422741081d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1035ff260)) (leaf 0x1a233c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 23 6 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xde1a433847) (leaf 0x133836))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c22844f89d) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1de39c678af)) (.fork (leaf 0x19226444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12589a)) (leaf 0x17e2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1021c437869) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xbcd722e2)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x87)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x149862))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12c828)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x115623444))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x17e2ec5b8b3)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16224446889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1288a0)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023846f8a1)) (.fork (leaf 0x106a0b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xcbd9031e)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x13e25c0f817)) (.fork (leaf 0x1422744d895) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1005f93f0)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 3 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1d21a433865) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1c629c51883) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x13e2444788b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xe05b924c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1d439865) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb212423809) (leaf 0xc4581300)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x12620c09803)) (.fork (leaf 0x13e2744d81b) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfadee25c)) (leaf 0x1131c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f637c6e8db)) (.fork (leaf 0xe21bc35867) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x11a804)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1aa2744c895) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xeb5cf252)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x104a07) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x123816)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0xda1ac1682b)) (.fork (leaf 0x14227c4b81f) (leaf 0x1508f0))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x105e04406)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 21 3 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 24 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e234467891)) (.fork (leaf 0x390360680ca18822024) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xbe15c27847)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23bc738af)) (.fork (leaf 0x13224444809) (leaf 0x141852))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd8daa248)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b634c6585b)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x12263d272))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb9d6c236)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf0dda256)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae31c4b857)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x114621440))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1622bc568ab)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14224447889) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe3dc037e)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc9d8c240)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xff5f725e)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 11 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 2 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e635c69893)) (.fork (leaf 0xe21a433865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1de33c5788f)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15a2444688b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdf5b724c)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61cc29833) (leaf 0x12964b276))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xc2d7e23c)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x640a813024043084)) (.fork (leaf 0x13e2744d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf8dea25a)) (leaf 0x3883906a0cc18a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b23544c859)) (.fork (leaf 0x1da1b43584d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb1d5c2b6)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2744a893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe95cb252)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xd1d9c244)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7e0dc17827)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe619431823) (leaf 0x131832)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 5 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 20 6 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b635469893)) (.fork (leaf 0x1ce1a433847) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0xde1ac33863)) (.fork (leaf 0x1822844e899) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x114a27)) (.fork (leaf 0x15623445883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xb615429813) (leaf 0xdc5b124a)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x125e44274))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11d88a)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x5b036)) (.fork (leaf 0x1722644b889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xf4de2258)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c23646b859)) (.fork (leaf 0xe21b43584d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1ee39c6b8c7)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1a22c448889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xe6dc6250)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d239c718a7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xcdd94242)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1025fd260)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 19 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 15 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21a432829) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f63cc59873)) (.fork (leaf 0x19e2bc4888f) (leaf 0x145683286))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12781e)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfa1d432855) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc658523e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1322240c809)) (.fork (leaf 0x1b62744d88b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xfbdf03de)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f63746d85b)) (.fork (leaf 0xde1ac3384f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xb5d64234)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14785e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xed5d3254)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd55a3246)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1622b41882d)) (.fork (leaf 0x1be2844f81f) (leaf 0x151872))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x10760740c)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 6 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 1 5 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 24 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c2344678c9)) (.fork (leaf 0xca18c22825) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14622c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe214426849) (leaf 0xd65a5348)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403805409004) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x11b806)) (leaf 0x1622b44682d))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ae2644b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xee5d53a8)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d21a432829) (leaf 0x1358ba))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f636c5d89b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19e2bc4788b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xe2dbe24e)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf21dc39837) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc758730c)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62744d81b) (leaf 0x14c868))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xfcdf23e2)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 14, 2, 26, 42, 74] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 17 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 21 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e635469893)) (.fork (leaf 0x1ce19c31827) (leaf 0x10de14266))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x2023f44087d)) (.fork (leaf 0x1822844e891) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x19623c45883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xdcdb2362)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61d439833) (leaf 0x126e46274))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xc05792f0)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x6a054)) (.fork (leaf 0x1b22644a889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12d82a)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23646b859)) (.fork (leaf 0xda1ac3284d) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1a62cc49883) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xe75c738c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xcf597242)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0xf616c1d81b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x102dfe3fa)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 23 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xee1bc34867) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xb215c2a853)) (.fork (leaf 0x1822844f89d) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15226444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12581a)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b632c4d85b)) (.fork (leaf 0x108a0f) (leaf 0x13a844))) (.fork (.fork (leaf 0xca15422843) (leaf 0xbc5712e0)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x7)) (.fork (leaf 0x16e27c4b817) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf25dd256)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3cc5a8b3)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14224446889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x128820)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xcb58f240)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xbe15c0f817)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xffdf83ee)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 3 4 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 18 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b235462855)) (.fork (leaf 0xd219c32829) (leaf 0x110619430))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3545a895)) (.fork (leaf 0x16629c51883) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f63dc79873)) (.fork (leaf 0x15a2744680d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xdfdb836e)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21d439855) (leaf 0x13c848))) (.fork (.fork (leaf 0xa212423809) (leaf 0xc3d802fe)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x11620c05803)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12e8ac)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1be3746d8d3)) (.fork (leaf 0xda1942682d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb355f2bc)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16a2744c895) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xeadce252)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x102a03) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xd2d9e33a)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17e2844f897) (leaf 0x150870))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x105e04262)) (leaf 0x1be33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 21 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 24 4 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c234467851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xea1942a845)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23bc738cf)) (.fork (leaf 0x18628c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd85a9248)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb956b236)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16e27c4b893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf05d9256)) (leaf 0x1fe2fc5b8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee35c63857)) (.fork (leaf 0xf61bc35863) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c5b8a7)) (leaf 0x1ce2bc538a3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x12223c46889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe3dc024e)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be33c4f85f)) (.fork (leaf 0xee1cc2b837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x120890)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xfedf63ea)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 11 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 2 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce19c23827) (leaf 0x134838))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1c22844e821) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3cc71873)) (.fork (leaf 0x13a2444688b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xdedb624c)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e61cc31833) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x11e88c)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x2402803004003004)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf85e925a)) (leaf 0x3883906a0cc19031442044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1f23646a899)) (.fork (leaf 0xda1ac2682d) (leaf 0x1378be))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb155b2b4)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1aa2644a893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1298a2)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xd159b244)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x15a29416825)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe619431843) (leaf 0x103e003fe)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 20 5 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 23 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1dc34867) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xea1cc32863)) (.fork (leaf 0x1c22844f891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13623445883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdbdb035e)) (leaf 0x1ee2e45b837)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x125643484))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11d80a)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x5a034)) (.fork (leaf 0x1422644b889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xf45e1258)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c23646b899)) (.fork (leaf 0xe21b435865) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x10613d) (leaf 0x1de39c678c7)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1a228448889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe65c5388)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e639c718a3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xcd593242)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x101dfc260)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(prev h 15 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21a432849) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f63cc698b3)) (.fork (leaf 0x19e27c4888f) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xe0dba372)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21d432855) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11f88e)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x12222408809)) (.fork (leaf 0x1762744d88b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xfbdf025c)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfe1bc35867) (leaf 0x11de34270))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb5563234)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x16a2744a815) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xecdd2254)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd4da2246)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17e2844f81f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x107607262)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 24 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a233c64851)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xba15426845)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d239c64869)) (.fork (leaf 0x14624c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc214426811) (leaf 0x124898)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc611421803) (leaf 0xb8569236)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x110a1f)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12b826)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b235c63857)) (.fork (leaf 0xf61b435863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15e27c4780f) (leaf 0x146685508))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe35bf24e)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xee1cc33857) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc8589310)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xda1341680d)) (.fork (leaf 0x1b627c4d893) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xfe5f525e)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde19c23827) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x17a2b44e88d)) (.fork (leaf 0x14227448821) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f63d479873)) (.fork (leaf 0x1962ac45883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xdd5b3364)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61dc39833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xc157b2f4)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22844c889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf75e725a)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c23646a899)) (.fork (leaf 0x1da1b435865) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ee3cc738e3)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x13a2644a893) (leaf 0x14c691520))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xe7dc838e)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ce38c638a7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x122894)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x14227c1081f)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1035ff3fc)) (leaf 0x1a233c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 20 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 23 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae35469893)) (.fork (leaf 0xde1a433827) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x20238440861)) (.fork (leaf 0x14227c4e821) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1922a444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdb5af24a)) (leaf 0x1722dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1021c437851) (leaf 0x124e42274))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbd5732e4)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x4f01e)) (.fork (leaf 0x10d197) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12c8a8)) (leaf 0x2023045c8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b235c6a899)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13683c))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1f63cc5d8b3)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1a224446889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe5dc4250)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021e43a869) (leaf 0x133e604be))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x121812)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xee15c1b817)) (.fork (leaf 0x1ba2744d895) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x130830)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 3 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 15 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21a432829) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1c62cc51883) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f63cc718b3)) (.fork (leaf 0x15e2444788b) (leaf 0x144681286))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xe05b9370)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1d439855) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa212422809) (leaf 0xc4d82302)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x14620c11803)) (.fork (leaf 0x1762744d893) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xfb5ef25c)) (leaf 0x19e324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba36c698cb)) (.fork (leaf 0xe21bc3584f) (leaf 0x138840))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xb4561234)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12a824)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021f43d83d) (leaf 0x140850))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x123896)) (leaf 0x17a2e45a8b3))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xde1ac1782b)) (.fork (leaf 0x1be2844f88f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x106605262)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(inc h 24 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e234467851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xee19c2b847)) (.fork (leaf 0x14227c4e899) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e23bc678af)) (.fork (leaf 0x15224444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd95ab248)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f636c6589b)) (.fork (leaf 0x10116f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xba56d236)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf15db256)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x17e2ec578ab)) (leaf 0x1ce2dc578a7))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16224447889) (leaf 0x148689288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe45c124e)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1101df)) (.fork (leaf 0xee19c2b837) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xde14427847) (leaf 0xca58d240)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x13a2540e815)) (.fork (leaf 0x17627c4d81b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xff5f73ec)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 11 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 2 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e636c698c3)) (.fork (leaf 0xf21a433865) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1101a1) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1ea3cc59873)) (.fork (leaf 0x15a2744688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xdf5b736c)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xc357f23c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e2744d88b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf95eb25a)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3b03e0700d91ac3504c058)) (.fork (leaf 0xe21b43282d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb255d2b8)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1aa2744a893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe9dcc252)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1f61ec3583b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xd1d9c336)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xee19c1b827)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x1318b2)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 5 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 20 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b635469853)) (.fork (leaf 0x1ce1a433827) (leaf 0x10d613266))) (.fork (.fork (leaf 0x104139) (leaf 0x2023c440871)) (.fork (leaf 0x1c22844e899) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x2023c4778d1)) (.fork (leaf 0x19623445883) (leaf 0x142854))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdc5b1360)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e61d439863) (leaf 0x125e44486))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xbf57723a)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x5d03a)) (.fork (leaf 0x1422644a889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf55e3258)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b235c64859)) (.fork (leaf 0xe21b43582d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1be36c678cb)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1141f5)) (.fork (leaf 0x340580a012223846010) (leaf 0x14585a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xe6dc638a)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d239c71867)) (.fork (leaf 0xfa1ec3583b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xce595242)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1025fd3f8)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 19 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 23 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d21e434865) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e638c59873)) (.fork (leaf 0x15e27c4788b) (leaf 0x145683504))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x12789e)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ea1d432855) (leaf 0x12de54278))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc6d8623e)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x15222414809)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xfc5f13e0)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1be36c6989b)) (.fork (leaf 0xde1ac3382f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1021041e821) (leaf 0xb6565234)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x13e2644b893) (leaf 0x1478de))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xeddd4254)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e23a473869)) (.fork (leaf 0x2022043c861) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd5da4246)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1622bc1882f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd219431845) (leaf 0x132834)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 6 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b6a7dbcfb7159d3eae7db8acc9f832afc7e08fab156140167e08aaca00726443d7500193221eaa7ffc993055d3ff64c981549ff7263c0a14ff9931e05027fbc98f01093fd614e89a49fe7226452f889c9fe325542bc87109fdf22c445c889c9fdb25a43e388ec9fd7265c04d8fe9879204027f3c8271172225a7f2c6b5145a1aca7f1c5cd12fe1d727f0c3271ef93f7e32286b29fbb1ae431f868c9fb7186430d89b09d3b3a747be4fd99f0e15c440e85649faf04144cb4fd5994a329c7e9c7c9055a26827e8cc851f16321a7e7cb770c822de2734c997020239a40834fcd80f601d2739c2c31ce60b2a7e5c9990d1a289c3454fc995ca2b9c77cc57b13353e9e2c9809f13393e865b48f8916d53e8e5c3865117113ec65bb89eb16f13eb65d18ba51f5305f433789989f4b2e547c88b969f671704068899e9f8b2d545a989e516513efe59e80fb167d3f1e7e38b4f167a2cfc7dc8fc71f7a3ebc5a78fbf15fe2c3c5908fc71f5e3eec5a78fbf16a22cd459b8b29163a2c347e28afc9f732c4c4f08b149f7f2cfc59e8af513aa2bda7e3cfc71f7e3ebc5888fbd16063ee45798fb515c63ecc7d28fa91f5a3ec47d18fa11c8e39145394fa19f422a027d1cfa3151d3ec67d88a989f5b3eb45534fa99f522ada7d2cfa5158d3ece7d98ad49f7f3ebc7de8fbb1f6a3edc5928b2716262c545878aff16022bd457b8aef15ba2b3c7df8fab1f4e2abc5588aab153e3be454e4fbf957e2ae455d80fd1f7d3f1e7d78fbd1f762ce459d8b291f862c845878b011f8b2bb457289cf15cd3f0e5948b1313ba2c527e0cfc115363e1454e4fc19f4e2a7a7dfc5ff132d3ebe5828f8f160d3ef67dd8fb915e13eee7dd8fbd1f5e3eac7d38ac115862aec5578ab115562a7c77b8a9c9f7b3edc5684fbb9f6a2b7a7dccfb91f6e3ecc5694fb99f6a2b827dbcac91f1a2b2a7dacad71f0e2b627d9cfa51f5e2b127d2cfa91f4a2ad27d4cfad1f522a927d6cfb11f5a2a5a7d8cfb11f6639147218a709f673e8453f4fb19f462a327d7cfa51f562aca7d2cfa91f4a2a8a7d4cfad1f522a527d6cfad1f5e390c7208a6e9f5f3e8453e4fad9f462a2a7d5cfa51f4e2a827d2cfa91f4a2a4a7d4cfa91f56390471f8a6c9f573e8453d4fa99f462a227d3cfa515223e9c7d48e3d1c7629a27d4cfa114ed3e9e7d18a849f4b3e947d38e3f1c7a29aa7d3cfa114f13e965438fa393262a0a7d0c98f14e93e7e0048a2500153e760048a2300153e6e0048a2100153e660048a1f00153e5e0048a1700153e560048a0500153e4e00289c1000d3e4600289bf000d3e3e00289bd000d3e3600289bb000d3e2e00089b900053e2600089b700053e1e00089b500053e1600089b300053e0e4ca899113593e064c9898f13553dfe4c8899513513df64c78993134d3dee4c5800a9ef326240054f7792ea002a7bac92100153dce48f800a9ee323540054f6f91a6002a7b6c7dd000d3dae3ed80069ed31f640034f678fae001a7b2c7d5000d3d8e3e980069ec31f440034f5f8f9e001a7aec7cd000d3d6e3e580069eb31e940014f578f46000a7aac7a100053d4e3cf80029ea31e740014f4f8f36000a7a6c79700153d2e3ca800a9e9319940034f478cc6001a7a2c661000d3d0e32f80069e8319740034f3f8cb6001a79ec659000d3cee32b80069e7319540034f378ca6001a79ac63700053cce31a80029e6318cc0014f2f8c62000a796c5a9000d3cae2d380069e5316940034f278b46001a792c5a1000d3c8e2cf80069e4316740034f1f8b36001a78ec56300053c6e2b080029e3315740034f178ab6001a78ac559000d3c4e2ab80069e2315540034f0f8aa6001a786c551000d3c2e2a780069e1315340034f078a96001a782c52700053c0e29280029e03148c0014eff8a42000a77ec51f00053bee28e80029df3146c0014ef78a32000a77ac0070a2e0012779c0070a2a0012778c0070a260012777c0070a220012776c0070a1e0012775c0070a1a0012774c0030a160002773c0030a120002772c0030a0e0002771c0030a0a0002770c0030a06000276fc0030a02000276ec00909fe002a76dc4f900113b6627b80089daf13640044ed589ae0022769c49900113b4624b80089d9f12540044ecd87ae0022765c3d500113b261e980089d8f0af40024ec585760012761c2b900093b0615b80049d7f0ad40024ebd8566001275dc28900013ae614380009d6f0a0c0044eb585020022759c27f00113ac613e80089d5f05ac0024ead82d20012755c16700093aa60b280049d4f058c0024ea582c20012751c15f00093a860ae80049d3f056c0024e9d826a000274dc13300013a6609880009d2f02cc0024e9581620012749c0af00093a4605680049d1f02ac0024e8d81520012745c0a700093a2605280049d0f028c0024e8581420012741c07300013a0603880009cff01bc0004e7d80da000273dc06b000139e603480049cef019c0024e7580ca0012739c063000939c603080049cdf017c0024e6d80ba0012735c05b000939a602c80049ccf015c0024e6580520002731c027000139860028025000d397e0028023000d39760028021000d396e002801f000d3966002801d000d395e002801b000d395600080170005394e00080150005394600080130005393e000801100053936000800f0005392e000800d0005) (ReplayFast.packedGroup 6 0x2c7a806d00d2382470c7da8fb7237e3f028e1cfc915d547068d78afaa37f46fc4cb8abb0a8e2ae28dfcab922862aea8decc771f2a31e28ddccb31f2632d28dcd1b9132e35fc1e78d7ca37335f48708d7ea36f26946ef84671bc1430686089a4a01338a47ce8e2a9f5b38c47cf8e32a023403c5919011235e3ef457f500fa01e3eb47e490089f5b46bc57e51b5974646d45d18fad133e19d45d251b5933206045d251b383fe26728d8d0891efe1f8444b50ada15a42244a151af95ea3e9c57b51ad96a62d5431391ab8c423e0a8d4ccf11a0a341c67b8cf919d62844670508b933a193c3bd908aa34f268c188828f06a1469629785e4a3473e0c8d0cf8f1f01467e153828aa33b1f8c852519b8a621a3a8ccc6450d6146467c59190a32f20344d8519593421fd43ff853b23263e0c40289b0a327200c8c4519185220a2a8c7c70d1335463648388f6a2530ea41d091290bd1462e6e184391b8946264048f82a30f16bc2978528a30b19447d3871d03fd460e2d685af1efd46064cd89550e113c6635791791e323e0a8bfc837134545f6382899aa2f7077c4d751798d563ce43575177861a0c147c0517581263e028b9cc2b185a1d0c4cd4fe186463f828b8c209133945be23e84569d7f0dc475f8376a2db26640bd846b034d45ae3448998a2d33ea433a899e9e7f3cdc79f86aca2cf265c303915322cb18447c15163859639cc4d2841108123b147558f80a2c3117423489aea2bf267c0f4818f09d609ac11f515d82a207fa8adc9a10fea23ac3565159886210cc7c051578182030c7be515587ea0fcc7be5153932e181c78f8604a2a340dc162514f9072268a8a6c4b907c612ba8a5c61f136145268278373228f21a44368f82a28b2694219813d0819400e4d1903d10723fd4801514380aa15244d05041a082113a8a0c97f1062174c44b513f9856086c616513d8c5218ac4d850899062422289dc99d222e193c4b5905d11d944e648188fd136144de70784d31c2142c64cf8765216143067038e092182255c4d151358d6628a435851338eca1d4a898c86510be3e0a858c99f0cd616c43c090b0a25f1ef4866912d91f624044d850a7a14e250a895c60f0b66179a894c5751345449e17689a0a1b3230c86c512597ba2fca891c6130c2a435a887c64d221d44860848996a23f267c335875aa23b0fbc23e844ca23721044d151199232441a88bc99d0f12162c37890b2a15f258c85751158ace423a889c241133d444621f89aea21f25ac82e910d91e2296c47a510b932e09c408550d98f1e4362884c5d70bb2181a883c44d14321142882c96920ba23c2881cdf31f3237d2880ca01048143fe4cb826b021543f64cf8269215143ee6a483851a9543e66e18dc5120e24247c150f78216265a87ac99713a20412879c94714ae25327d3c09d1f4e265a878cd1b1a6143be6c48f971b15438e70990e2a1db1ca44ce50eb8f863d5447950e98f7a3e0a873ca65214943964d0848505d942ee85d8e1ca1c742ec70d50c9a192268a870c8cb0796268286fc5b30bcd437633490db8c9641ca86cc97b1319435e4b28961136143564cc86970d361a3a869c6091452182a868c97d12ca1e1c4c650cf8f7a3d9c866c8ef14ce23ca859d0b31339432e2d68564a1930d34505834ea18f1aec35f89b0a1873e6486150c59b8610d46e250c388b610b423a849aa183381c25f8e08a17f1ffc51687fca17b21844d850bb9c2e3e6c70c50b98c9e23b285bc789216542d682e8942a16725ac327871ea14f20b485350b18eaa295c3ad50af92ce26c2856c6f10dde3dfa855c5b90bc942a64cf81ed2121429e4158f7ea14b16cc460889a9e533ca47a08f82a1471aac52686aca143179451c85e2a13f1dac4cd509d9e563e0a84dc7c10fe942662068a0b081d425e615821118594256121899ea0a341444d15093a0ba3fb2848c23f133d423e41886f10b721592846c82711722282845c99d0dda25ac38f5089905e3dfa843c2f1134142167cd84daa107267c1388248a10309244cf507f87d23fb283ec3db08a53fde77c89991c9a392c4cd8ff70c8202247fd8019029141ee03f857d134541e64d2840908223aac2188f80a0ef25544d15075933a25b438f50739f121b9c31e8638a0e31b9c837c955128941b632586aaa0d70e0c1bf8f80a0d30e042628374a0cf3e7c4bd891112ca2632832c95112c2417a831c7670eda26c2830c7f914b61ff282fc94b14ca251a82ec8d911b63dfa82dc6e714a63dfc46c894ca0b3267c27281f1031e08fa82bc3dd095d413e429904ea0ab22a445289b0a0a70cb41978f7ca0a340f441e904f90ae3e0a826c64b11b618e2825c6b514921aba824c10f02223e02823c99d099602640ff504586560ca47be5043933a08244f78204a0830fa44d2503f8ff6268281ec9a310723d9441e503b863a0c647be503986420c7c7be503785ee0bf47c050359c7239227e8cfd1192140ce7e88c8ea0633f44646502f9fa2322a816cfd119113e967d28ba0a0573e945cf50299f4a2e72813cfa5173540967d28b989f473e8c5c950239f462e42810cfa3171d407e7d18b8ca03b3e8c5c54fa19f422dd280dcfa116e540667d08b70a02f3e845b750159f422db2809cfc716c940467d78b0ea01f3ebc586500d9f5e2c2a805cfaf161140267dd8aec9f6b3ed456e50079f6a)) (q (ReplayFast.packedGroup 6 0x2e9a8dbcb4120132c5c595500b9556402a7d6caa9201540d681a8fad201238ba7d6cfad1c6d40d681a91b7201238b28dbcfad1c69440e8818df1236e379a881d1031bf546fe8df8def236e37928dfd1031bf140168028ded236e378a802d1031bed3eae7d591b91b0d3eae8778d92a00f401c8dc8d84a00f43bc6c84fc99f9246e46c04fc9a1de363280bd0171f923f546584fc9a37632fa80bccc11995407e80f90171faa32ba80bd1bb1979407e6608cc8a043408480f8fd51959407e8dd8cbaa04333046635029a05240847ea8caaa04346ec65c5029998233127e8cfd12052478c63a5029a37a320a819d0332052478c6395029a37a3202818d0312052478c6385029a37a31fa817d02f2052478c6375029a37a31f2813d027205240645bf9020a04f46d45d551afa35e409c80f901716f946be8da8ba8a017402c8d78fc9200e3eac80291bea59b0fa44d251979bd247646f551939ae635c48c98d71076635ca8c9c8ad1345438687083cf132d465639689a10e621ccc39791950f7a3e0c29d87f92326465a74ec97f1302267c228845703223a72965cf89030a053c09b518d8f7a4632964cf8b0fc21f0c3d352c79f0e15ac2b251998d7246628e9c9a512b225548e98410a33f3e2c8cf52c59f120f8409d8136a337266435e919aa30f3e148c352c39f0e026403a52c19f160a441ef828aa1b33e1c03d831500e93e7e7cf90d8a21344244cb52bf9f0e432a83fc3db20fd423e7c3908ea1a33e7c8684fdd9fba266295ec99d084a10a40ff52bba0261e42826cf8920994ae65aa861716a54ade1bb8a0f06f14ad64cb8e751cd6042a959c37b13a60dd2958c5e7146217b2957c89914822282956c99b0e1e28cc38652ab8f1e3e7c48d88c9131943d687a9120a13342644d250dd91b6437285fd0bf13414aa67c780b4a54f1c9c4ce52a58e462672951c70b13354a86384899aa53f1c3c4cd529d8e4a267294dc72113394a667ca8798a52f1a3c4cc52958692268a949cf8b0f4d3e6e7cd8976a5233e4c3ef528f8fea2682946cf9d09f54a2e3ab899ea5131d4c4cf52879f1e16aa942c83f13454a0e41d89a2a0cf22fc8334ffd8ca23ff2940cf8b051549fe7d389950b2949f641e89a2a4f73e342af4f979f2e235a830d061134149e63ff89a0a4ef1ff44d052758fee2682939c7f9134149c620489a4a4df3e2409b526d868e268a935c34b134549a61a689a2a4cf0d444d152659f2e0f62931c34f134549867c88666a4bf3e1c03a525d9f0a00aa92dcf93057d496620889a4a4af101c4d25255881a2692929c40b134949467cc849aa49f06b44cc524d834e2662925c1a3133149260d48998a48f06ac4cc52459f1218e2921c20313394906102899ca47f08044ce523d9f2a0a1291dc207133948e617989a0a46f0bac4d052359f3e2632919c759133d48c6383899aa45f040c4cb522d8202265a915c245133d48a6123899ea44f3e1c2b252258c1a265a911c605132d48863058996a43f181c4cb521d8eaa267a7dcc751133d470e7cf84fca3f71bdc3808944a03340648fd8b5d1f8a2d4c5aa8b5f0c2e265c59f8b43165a470c5898fb316293ed658985d1162947ee8fd8fb5167e2cf47dc8fb5167a47ec90e91c3165e2c5c80591af1f92401c7d591bf200a2aa44e28aaa9f732ca45968fb92385487658980bf1629486e135824aa26335248988d4aa433267c3a98a4f0ead485e4cd857912aa19043835215834a2662909c8ab0b7e3fca908c0cd01923df2907c7630af217a2906c6d3209d482e4cb8277009a0402904cbd70d822f62903c3e71ef948167cf84e109f9480e08389969fbf1ae47ef5201a09645e435e8f82a3ff219c43589b0a37f46fc55e4fb59f6a2d1a860d0c11c1947f68608e0aa3f73ed45a44fc99f922ba28d7d1af15f147e64ce809b04ee46ca8fbc99b0e621c2a8faccf705fe33e28f9cc2b0e6a30b28f8c99b0e5e18fc38751ef933626c48e787330e1547b66a488591a9547ae44c8f51229d47a67348f809d830b0c76082c4a3cf1b2c0ee8f8323cb3e4c7c051e398d6404c63451e1987230ec6158c2d183e280c60b51df8e3e26728eec8ad0585476e3b08752a3b3121c48b89a0a3af0b2c4e182c6a3ab0a6c1a45053a0a612ba8e9c29b134547464d1906b13460c3c1d08350a39f254c4a889b0a39b26944aa895913460a6c20450afa15e26c44a88948a397215442889b0a393269414b84310819471e4d2829b097210228e2c99d01363f0626791b2a0271e144cf826f04ea26743c689969f87267c12891129f5f07cc0f88f7c9f7b193c3554fbb85de26827e3c9a507c6118c204500f9f0a14a2808c99d0c8e1cbc39150b7a16e26727d0c81d10323dfa7d1c9971fae274c0854fa587020df44d74fb19136298444b51c1a3823ec47d28fa320362e147d09011201e3f1c7dd8fbd1f5e2d945a98b6716263f0c8098b1516aa1754573501395da2c048098b1516262d545a98af515ee03e42f88996a0272c3c57e8b0d16462cd47df8b4aa01f403c58e90131f8a2cc2808d0131f8a404459a8b4d1f8e2d9a7d8d1b5175d47065e18bc123822ec47d88bb2a383406c5c0902320563ede8da8baca037406c7db8fb5169a47048088b369f6f2d8c7da8b47167a2cfc5b08b5513ce2d4a7dad1c116662cc47e191c3a01a2c628e0d00d201e) (q (ReplayFast.packedGroup 6 0x26ba785cf0b0d65502e29e864f122a1af435653ff8e5a4ffaa04c545132d4eae4ce872f2755501e9228f7ea80b3d0c8c75401a802265aa01d16913315006138922ca7ff1ccc4d853fd9a82355a9fdc07724bd4fe66ab8d68a7ef324c7fa8c94a7eb062484853f388fa115a854c26b21514fc676789aea7df36ac9f6cdbb1b954fae99391b921764bb481590e320314fa621689aea7cf1cc47c153e584d6265a9f1c6690cda3dfa9f0cc09183d4f7e398929ca7bb18fc91853db8ada489a9ecc99f212227cc91553d79e923cf495353d582f64f4e232844ea7a3163491353cf88ee11629e6c5790ed617929e5c5390d5e3c5490f53c983124f1e242844ca78b267c127825f24554f0e3b293a6a7832674267815323f14efe4cb80cf04d648b29b0c95b26c2268a9decf171e26179a9ddd2311e4a463a9dcc80f101626c29dbc60f0ae617a29c3d387133944a61d3860f2251447e3b0911ea7231d849c8875ca76b47642285189a3121cfc3a093b4a3131cec3a087430e7e46244d853b5901a3e0a9d9d1d9090a4a3a9d8c46b00760b0a9d7d24313da49029d6c4c709a2250a9d5c647254d4ea63b093a78cd61d729bdc4b926f5493e4cc924d13d2493a9d2c9a305320dfc93353a393323b049b5924ca743063c0c88fe0a73f19ec0bd8fb8a73b24547de539b8cf219dc7bf53998cf6113a9cbc1771ef94e561e180bd073d4e4e48786bf0d5d3c6694792731eba3c629c8c6730ce23dfa9c7c2c514120b229c6c5750c1e17a29c5c9a30aee4a8c796927ca713118c9bc53878b0a1cc4876d0ed14964a729c2d361097225229b1c0c526c54e0e26584d312854b2e0f492caa26706240b9899922d244ca9c0c3db13494dfe24f937aa3a3268c4d2829b24e2496475591d0a6fb267491d89d722e14dee9b08944a6f3113c4fb8456a40f0f949035377851e4a029bac13d248d4dce0199366a6e30a4c940536f838e072c835536d829e49ba925d24b13e248529b5c1c703963e029b4c0cf07860e7a9b3c29b08e60b0a9b2c3ed097212ba9b1c26904a205bc1255361897e2692820d04126bf118c4d2535d8062062c92e535b8b8a489a9acc8ad0766268a7accf571eb223b29abcd571ab243ec69e8d1f1a514d564cf866b0ec248ca8b7c46307b645ba8dec46308a540c696c92fd186e4d147e88c4b206246ec9818c23237a335c9a3930b18724084681934921e2313c68b8d2b2066407c66c8cef1a0a346469693131a864c646ab931b1ad24c7c80393271b3a42ec6d590231b7640d46e590e323724bb29a9cda51b714d466d28db49f9336646ba8fc8a69f353c6b0534d9a4a34fa9a5cd251a714d2667e8d12a68f3344673502199a233b28ded1bd204146ee8de91baa68b30c4623534398623132968d2cf18354b666028c1aa05b30146105015a02a2fca8dad1b5179d40a65db8bcea05f46d45e452e3976e2f22974d2e725d2358a973d2e525ce3542972d2e125ca34ea970d2e125c6349a970d2df25c2345296fd2dd25be33fa96ed2db25ba33a296dd2db205e40a48168c9aa5b74b6c669502fa5ae40bc96c8c5ea5af4b5496b8c48a5ab4b4c96a8c32a5a74b3c9698c1ca59f4b3c9688c06a59f40549678bf4a02b407480a8bdea03b46d480e8bca9f9b3e1c72890391f9946d681291b51771476e0c4899f02e606348ed8998a6833e14027802aa67f4384466533d9f0e030403d81eb00e9468e186880710220c148d151e78d8a07548f350cb905a15b47c386e90b1a432a887cee51dc2443a88acf870b02445299dc8d10b314ce648e87b4a66f261c4675335930e18ba999c98510e14cc64c287b0a65f09ec0ac532d87a204ba995c49303cd4ca626a8156a1831354043500989ea12428dbc4f5043d40362798144a037406c80651afa0362d0c8d791b716b5409680d902520122d12881d10321814bae97590c0a5df440c9775327a5d64bba992cdc11ba14c8e6df8dd0a64337046e7531f9b7e373a98ecd9f1b614c6e6cf8daea63335b47d553179a8e357298acd451ab94c4e6a38d5aa62335146ad530f9a3634ca986cd1d1a614c2e6798d08a61333d4684530799e6342a982ccf51a154c0e80b8cdc9fa3314c7e8530198aa3f4297fcc2918794bf66138c3ca5f730a461f52f997f6304297bcbfd182547068e08beaa5eb47045f4500d9686409280dd01b201a2c6a80dcb17165d40d67109034a033387c81a50239c423892815ce1f1c494bce9798bd29f6f4bcc5e851c1a5e647045ea5027a04e2eea979d2f31f6e40ac811901920362e0a979d027177d4bc68138bbca06b388c81a50bb9c2a42ea860ce0521814bbe70190c0a3fb38048fe52ed9bfe47f2881cddd22054bae6ed9102a37f37648df51b99bae46fa802cdd520093eae6bd8faaa00f35e480350ef9aee43bc8dc8d82a1df43bc6c752e99a9a4b9e69b92e59a464b8e68892e199f64b7e67292dda5b6333a80bcca3202d407e650901ea043327c8104fd5993a40828ddcc9920514b6e81692db2376325c7ea8ca8a37746ec65b52db9982330a7e8cc671fa140ce6329032a063318c81851e398c240c28decc5d205d40b696c902d237a316c8f18c6ca37b46f463d52d9988a4b5e61792d598324b4e60192d197e24b3e5ed9015978e40768da8bb4a04b2d648d751b5a36e46d4812901d16f62d5c80a51b5a36a) (ReplayFast.packedGroup 6 0x48b44ec922eaabb3f4c959555b86ee28341ba555982762692aabc7e129e955564d19267139a49aaaa9c9a32aa60a6c4d2555393460ec4933555180a64392aa7d359113155367e982ab2a9723dc52488f0aa93012487a55478136265aaa2c7630af21792a9dc99908d654eaaa1c6e312aa253aaa0c6ed12d6253aa9fcf8d071a3e02a9ec6e3133554ee01d9214aa732554918508b9f4e026c84555379f1a3e0aa9ac9a50536458aa99c7e3236145068a091b0aa630ec49d8552f87625432a96c99f0dc61d8490c552b83ae076c7d255299cce3e8aa93c9151fd9548ea91899eaa4b404c95355238ef64d52a90c9992492547e09f89a4aa3b33846818ccd268d4f462e393d0a937526c0f7899caa3725ac4a15519932e043c0489202aa2f267c27580c528a951163bc9444a79f116c9e75485861e03141df9484aa2b2f5c5ec81d503ba3e02a89c3c92a23026c1b851658c1e4592a87c29b1349543614d84630585542e90a8ea7249948864cb921f146a4882a84c2950595541e2a2921eaa0b044c08a89aeaa070c441549376aa03118c4d254ff8f024ea2a7ec09921b153ee27784e5128953e60198179242942d64b590b4a9ef268c9368a13252953d646085cd112d3f266ab931b1ad24c7c803932729de42ec6d594971b76438c6e591b925d94c667c88f82a8f7268c4aa947aa8ef268ca3b9282a7d7267c2df897f2431465e8cb93eaa5d7465c9755193a3264c627e7cfcf23263f22802d197200943be8c990eea5e3402c97851bba7ee46ea96dd00b27ee526496d8cec9fab4fdc7ea52d5a016526496a8c4ca03f4fdc80f5303a7ee4c0a7dbd00b1f6d409e8059026a36b526480591b4a5e7402c97952e1a9324fdc80592e11a714b7680593f729324b72968d00b29324b42969d00b29324b4a972d49927ee402c97252dfa932402c9fb92df1a2540bea4c900b205d4b5e805949925ad53cea4c900b25aa311a80ad00b2932405280ed00b29324072812d00b2932409280dd00b2932406a818cfcf27ee465c8c99030a59f402ca4c92cf18414be697a92f8a5ef4bd497b5327a32e4c9a881d19722054bbe8cb92eea37f465c8df51b9a32e46e298ecfcf26394c6e7e7931aa00f464c8034faba32635bc7d554f19f9e366aa77cfcf1b3953b62db85bb1efd53ae2e38831112d53a60c181871ef9539e4d1829b07420c3c94a54e5933e13ac2319113089e034c06a9206a9c745a40bd8998a9c3063c0c88f7ca9bf1b8c4cf86db133a09a4a5189e32451537622989fb08ad536e8f08bff181153664cb8eef0a72459aa6bc87510e62532a6ac7410e7e3e0aa69c9970792480c7eb8097009e3df2a68d4a924ca26baa67c99904a205ec90a54cd9042208c7bf54cb93460c3c83590c8a99333dc8d18cf8a8f322aca3c54c780624e3aa62c9a10a8a245494754c3a0261e2492054c1870e0e3c4d753ada75a133c376899ca97f26744b5864f254d52f65aa861716a546be4d18d2121f646baa5dc4eb09de2272a5cc99f031209a491454b7933e09ac05d922aa96b5264805901d24124492a59c8ab0b7a2262a58c46b02f652be2278a1d08a152b64cf825102f64202a55c2c529530be417d89aea94f14d4296900ea94b11ac0b98452a9471b6c371899d03de52861349080a93f26848fa8d04a93b47d46805443a32e36f4a21932525de46e48e0d0bb25da438ca4b5495a53629448ef549b8dba266a97ad00b25ea526c5e28fad292a4702a4dcfb723813eb6a168bb09f9f36549668d96a01726945bb8b7920163f3c4cd500b827e2662a4cd499201614cc7d6549993323eb401f900aa92f389c81a5495a04e4bcaa49c5c70b16489aa09c99f017609c4a09549182f6523e23e8458a91b48245d9548b808a00b492e5375838e4dd2a44c3b9073d521e2e5853f201d516ea2d88f4a90b0e8c1cf54838b8e172c7bf5481809e00bc92e547f945e179a9efc99d0b0a4f7aa3ec6130c2a26c2a3dc9a31fea51e62bc914ea8ef28c488d54759df215e48645473932e3e0c29d9166a8e300b4021925ca57f162c95f546f8c261da42f6546d82f22662a35c99f0ee21dac84a816f13313d069188f4125454f764cd876b27b951a61d988b31345519e019925ca8cb3c5c78985e2a8c7026499e54618d721914356545f9e761ab2a2ec64f0d594fee04693faa8b73d8447654598982515e25884aea8ab267c128817b2129514e0bd945188ca113aa27c99d12d64eaaa26d05d128d512e22d89aea7eb267c13493f4a893255495154478d723e0aa22c6bb0d5d510e6e58dcd218a36cc6db54418f524a4aa1fc30d058150f66158737185950ee9048be0a86f11c4a1b508589764212a1cc99b0e6215dc9505437897a4a328d7cd291f8b34f46a952a193364a8452292a2a037406c7e291aea86b3404a19ccd519d550c65eb86d117b13fc631f876b1fe150be4d1807d07064322a16cbd7039e2f62a15cd490726352aa14c64511ea3d1c35954279b4e36daa12c997013648b2785cfbd0c9e3c2aa11cbd70d962f62a10cc011811507e13890949e4b30ac39c8c2ca28f35248a38d4a9e5b3cb4792927c9e4f446c793914ea83b07a40f58f7ca837098c84a5419811e4aa2a0bc9a124e6296481f54158c7a3dfaa09c99f04a205bc84a54119e763d24866540f97ae1b145ec53e9885e4fa2a06c255049e)))) (q (q (ReplayFast.packedGroup 6 0x5ab604795d69fb31ba47ec52c78b064b1ab55c6e70dd23dfab54c63f0e5e1ae493056a7934212240299236aad70edcab556a58c9a4912b51d3e527b15a86b2d8942ad3f4d8425c894aad3b594c513938cad37026c1e18370ad33187431190f8a5e73164b228c56a63b4c74979969717994bce9798be4ad2f2f5c5ec89ff17895a56687965b1a195a4e6e195371b895a46a719399133d5a3e2bc93cd0bca26643b1817b133d5a369b0849d12955a2e8ec847d11e95a26231829105855a1e4d0890f101a49d29f9c3ef27e552060bf9480aadb55b47e656858dca266ab41c5c50b923dfab40c9a100a60f1491b567f839a07244d7567d9336255436d92a0acf7265c1e18e68acf30e8414d8e72acef266c4aa876b0dce5822b3acbe1241259c2b39cd2d1b9635046dd8d572bfa5592b38cbb3205226645f08be3285a2f14971566f933e03141289100acdb404c13594090d5d44064cf9101212959ae4d188ad24f9561e7d09586a15342a44cf56699e823e0ab33c973098e23b2b32c99d12d61b6c9d593e7254d55ee7c58ee71f5e5074abd899cacc716c43ae56619aa635548f68d35269542f642d90bca287151c8a18996acbf3be42f6565d807e403ab2dc3171036268ab2ccf2b0bc5595e7fa82caacab1e247de56538aea183c2f55651904e22f444b564f933e444c4ef9228a5f7476488352ffa5fe4bec6158c2d1846305c5018c149e47179c79185e4a96f07b4a5b4fd59c9e39547f082a7077e0dc2a50c99f03125282a77c997167a3ed480d54aba2c252aa8f4c9971fc20f0c75f91e8a327464ca774fab9f5653ba98dcfab2635478e8f18fd49f6f3edc5f2531da5e62f9aa77d4ef26395936a778daca02f43bc6a78d66a5d33f3c9fb949920164ba280fd01f27ee405c66f564ba03e336aa78d01f19b143be87794f0a00f35ac80355f581a657d2b24cfb30b6a265ab23cfb30ba2265ab22c7711335590e7d985cf132d590688689a111ea23c448c8fd305d5506672f9418ab2b3df49039594a7174e2c4cd563f877e43841e49625132d4f46409857127a1550e40d9542abdb57b44cd5553a6c2554a9bad3751331536677694d8a90302e4a40546b8ec651aaa36c763133e1dc43b5946d212958f62d887750c26487ab1dc463134958e6371899a9f9b392c7e65637a6c22572a81c3f12a05560e29f9582ac6b20a49e85633900e45dc4089318aa6f110ca9b563187ca0c44149919ea24f449c4cf562f83d6034c19392c2a86f0ebca1b562d87be0c8c15491909f53526c7d48747212140067fa9000ac573fd44c887acac533be44c78080ac4f3be44c78082a87750ec814d2f12051423e2b7858f211d589645585b31139588e2778948ac43265c0479202a087410c4ce561fa02609aca4ad49513395876328864f22e2586e135899cac3325a44a65617932e44844ef922eac2b25544a456139da226bab08c6e31289583e3bd939b0eb9550e4bf9542ac1b2554373905eac17455494056098c7a48c2b03c5bf2c0b1dec37693c2ac071204a06560188c6113aaffc5311f0557f66b49006abf7151435555f980a24972afbc9a508de10b492c55f581aa3df2af9c533058557c6a2d8f82abdf1af4358504384d6410aaf6c63b0e5e4a7aaf5c3eb07da3df2ad6c99b2b5a48c2885c997009a442aaf4c3c5073d579e069925eabcb265c13580cf078a480aaf1c0c701963df2af0c9972406272489055dfa3264c6aaeed5c72b9226baaedd01d202a4494a168bc4abb322ac44e55d7932e480c4e590f6abab354cae9d4f11aca43baae8c11d0c2e265a9d7d3af1339573e2f48a270bd5511e35e9446a41b2f5c5ec9431241957369ac88ab13460a6c93655cb96aa2d4c08e94bd132d4fe69fc9006ab9333dc1858cf8ab8f33e41848cf6ab8b33dc5088cf8a69f4d3c7e755c3933e19ac3bd9232ab8311ac33d8452ab7f2684460854524e556f62748983133d56ee4cb88c1244556e646088ab114556de4cf8fb9147648ca94ed29d148e4a929b0d361133556d636c858f27b556ce2e18b1520362cfc59e94bd01762ca481255b1932e09ac901559d8b7215b436c959cab5f05d40bc8f7cab5b29448be55ab9d863e02ad4c99d182a47ccad3cc1f18694fbea7793ee9f9343c468c93111a5a464c6a08fc8a35346a4a4f508d9fce28f484655a5914228f444b547992aa51e2ad1d4791345568689f9097135d50668249418a0eb26742c786f120e9567e41288291efd5676414858f244d56460c88e4b00625642acdc0310585512e230944aa3c330ec8f08c15183d56664cd89550aee45f2acbc31309964532893d22913b642427ddc9a11f76283489350d3a1a6265aacac2a706224dc2ac9c0cb24b956467be915724b9563e2a1958d8cda562e297900e9e4b43844608e68a87b50f47928f82ab13206cac3c8ab113156169ac82c8ab0719b48c35581933a133c8ae557f818e55baabecc43047a3102abdc6db216944466e18dc523164442abccc2b29aa30b2abbc99904a24932a99d533112d55d61638a07058955ce2319150a3ab4d6445591d5134555c60eb81db135d547ea8f8641133155be04b925eaadb02dc05c8f7caa6f11047c089072a6d55ae1d689aeaaa72554aa95569a6b22272ab3cd571b9635a46dd90072acb53bc6d55269940e49a2ab1c5751f05558624291bcaabf) (ReplayFast.packedGroup 6 0x5e0c371899aaf07596c0bd826b08ca526cbc18465018e032c9039099027656544cd89a12d5624542a2977eaf0742040cc899b21325aac1f283e71f0a5e067be80792afd5dfe46087e310013b660bd84651db15df60bd8465129a51dc2778a571db34f6491480c7019606649039098adff05ec135949b1fa61efc3de8f5f13420f24b7f965b129a51dc2778a572c624f64af183e727a55bfe04796ff06f21334a6082531336023ca4d86e3133e09ac0bd922909c2137c27794c1129a596c1bc4fb393421ef47d954df933e13acb6f521d827a4922b20d16108b15a0681292e3178a5dec97d977b204a4b8c5e296811fa61ef44d083c900a6590297dd2fb1fa61ef44d083c900a6590297dc9a507c6118c7d992fb0d461a744d2846307c63ecc242845729ba529490e52fb890a46f4a2d845729ba52944fc86a924393efe1f184e327114876ade899f133216fc90e559f9efe567c94956419342121491b5681ad02357c6fe977b204a4b8c5e28e111de63bbc87c8db32a963db47b589a51b46352c67c93092c82338c6778d051f7e374c7e4894d14ae26044cf818925f53efe7d989a52ece516c328864f07923efa7e4d65b1276209c40d8d0d1a6a34847e44fbf84ee526c9be91f9098a133404d805304ee526c242846321ca48dc1b3899b0dc6267c0c481c51d5a3ad481b94a91d263a3c26f810d2afe11640659206ac833ed481292e3178a5dec7d980532a96269447d89071ed63db4480976704ee526cb428f93122a516c3288f310c9e1a9435190672c8243844608b3f01364df48fc84cd098a3fac80e848508c648bc5aa95cb1f7e3adc093913d1f023e7475694a929bd590640087e30fc2118c8448f7f28ee25347c384852c623a727d9d54b1ed626847d9891514be516c3529274ad035dec1e19767204a4b8c5e2977b2d02552c7b696852c82267c371899a9f7f3ed47df812316aa4072a6fd251135d590606784eb2dfa268c40d9476ad0309dca4d8fd30f7a3d844d083bf00a65a0484396410372122c0df864f26fa47e4262899b0dc6537c4cf8eb1019e52a476c9090aef73ed44cb8b3d297a40727d9d54b1ed6268448a945b0d4a40fa812d0251f6b2c4c58a8fb51f66265abbccc0b183e4e62b42cf5b1ece552aa4dd49b2d0a267abbbc545118a2002b5ac09b2d695dd668297332ee753c4677577198861d2c620576f81320dc2bb6c6df0dc23dfabb5d143132e0f24b205769934645fc5309282aecf267436d899aa04b409480d94bd167d5d961f184e527a948763b2921caec757d41df96fc9f372404aa58f5f1f355d8623183e329b95d7e0bd975d88d61142badc9a1234642fabacc8f314ba23d2babcff5053651e2baac121060e4992ba9ce6f1cee0b1a736ce6d1cce0b1a90ac5eb0bd2573c01f964524294c661c68869263154462679510aea30e0c04892b6a433267c3b19218ae9f547c94f574d99ee45dc67c574b81365cfaba4d1e3186a312a735ccf72c6633e273ac9990072493473a8e6b245d5d1eb23935907323fcaba2c3111ef95d0e3bc921eae83574c6d3573f86e2284c1b95727ae4e250ab9ec6c725315cee16d82c6a06722ac8195479a8f2268ab34d1f72cd15ce609d9270ae6f450c027903eae6b4a547489266a06715e442152c582a24b12877d2f321de402c9fb949925ce359a8f1d2f323c54ba697992e89fa34bcc97f8c251fa230e49818c4f261640cc87894f1262233bcaef8d05263e3464b399196a3774bcc8dd5733a5e640ca980d2f326015cc69798fd0a5bb4bcc96e52dfa5e64b7a818d2f320615cbe04d92b71cd241aab96c9a509720f7492c572b92da1b6c4a15729934625548a7572794a62532adcc5b32b715c96ac081e913394c6698c8f80ae473be491386e913355c864cb80bb022e480ab8fd71f29aa1cbc9be571f9f065354398937cae3b0a84940571ba40e118c22c5719877a048408657179d423a7c9235677933615e4b3b5715933e09a48485713819a013492e57119342230478c570f933a1e24327858529295c364898f9eae173f4c15394c4ae13265cb83c09b2b615c1618b881f13455c0e1ed970188ca114ab7fc37b1d160dc2b7ec3a1061e0e7ab7dc96b0c9a516ab7cd0891f1256529f7c955102a251a986c485220d46a666a8cf123524c1468c930d1a5a4c446a095df1aae4c7cafe93ef232d46a667891a8adef18f4a9056f5861e0c5c7f9506f903641baa00c99700a65002b79d3592a195bc64bf882712855bbe4cc803b299d5bb62d887630eb95bae8f68d34a84330e48f091f328415ba64cb80531f455b9e23392cd24e15b9640d89a2abdf14f4af756e3a9aa266ab70c46b02f6113ab6fc99f2972276c9fa56dd97ae1b4c5ec56db99ee204467c5399986e2ffc96c56b38cd65acc9cc511f8fc6150c94755238daa267c3bd95231486447ab6cc53d102249d2b6bc4191b655b563c4864f0e555b4e6e48da326a15b466e18dc512125a4ab67d2712a3f547c4cd56cd933615c43749230ad9714f435e86aeaac7558c4d156c99f263e0ab63c97f0dc653fab62c99d04d6490475191b2ad8726947e384632d833aac92c56bfad22113ab5ed645202648a2ab1d56320a15aeeb229230ad7314fcb2a56b788d605ec22756b584d646cab59c46b13315ac64cb899d011e09ac87f96af9d264902aa0c97f2a81)) (q (ReplayFast.packedGroup 6 0x5e46b22899f132e09ac7ae9559104e0f2404d817b08d6206c4d1965b29364f648408e691fd656c427084df1d665e4401f957505a241a4a545791813616f47ae95591036268ca4d8f930bca17b49ac811d1f025b1426289a529525e2284cc13b21315e3e01f85e4af1b26640bd846b1f2650ee126943b0ca25c5ca2d903723b248e2818d4a9135e11dc91c543b9332097c126937d041a3ad47c0803924995dfe29f89150f7a5dfa86ac4771f495dd64cc8f1d04d60f2404d817b08d65dd4235847705f6074c9289239122a4632bbad2232c3a4df4a2d971723b208a4baf522393323aa4756820d248e094c7d24f1d88d6553415389072bc626941f3813b05364952bc4c29b05955e2e4178f5d13365aacaac8f850dc6267c40d89a32cb65d9ca4d89a508c658c4a3185bd0ed614bcbc591d929ba0f9c90397892ece526cb2d882f13365aac371899f10363c747c28f5d2ab22694a31876b199a2ca481292f1263a2fb45fc92f71346488c6af95e719c614bc2de8dd327c61b6c60b8c43128237f467c96e51a9638447798eef21f236cca4388770bca1bec6168bff25fa3034b988c231b464c0c61c930b189e5dd47e45789932e09acaf1957f1fd63be48a185e510ee5632bc5c82f1eba266cb5595591036268c4d296311f0a1b8c4cf949b28b61944bc58fb528b65d9ca4d965b103624ec417899b0dc6267cb558f851eba55644d294631652409497889a32446357c297876b0b7a58c4231829b0db6305c6218d0d128237f45f68f932f12547ca2d8b29204a4bc498e949b17da2fe497b95e719c614bc3b585bd1ba626949048f5d2ab2348467c96e51a9638447798eef21f236cc0c783e7027655845ff8bb121aa2f14606943b25c656345fb912510ee30248168ccd0bca1bec6168da320615e26aca8fcb2f1221dc5fb85e52cea3be4abf8997167a52f48da578baf163ed4bb3949b2cb6206c417899b0dc6267cb558f851eba55644d2946316524094978852f0ed616f44d1963108c60a6c5f68f931f9621dc2f28ef92afe5e244cb8b3d17ee52f48da9674af17481c7be94e124dd5e267ae8cf9105e266cb5597672936596c40d86e3133e3e14aac89a528c6579c6718c4316524094978931d17da2fe497b8c0f25fe5cc436d8c171846536c6279733203e4c2c4d192231abe374c4a08dfd2dca352c7088ef31dde43e46d98ccd29e233bc6828da31f91518e4d1963108c60a6c7c983b128c650bc9038f7d29c246f48ec945b0ca249bc09c8f81206e461e01b82cc9f9719442de95832b1a265c8a1809b079209acb0e96171fd63a4cba995e31f02063c1f38ea924dd579e2de87e32b1d5e0690394e1089d488e44683a109d6560c9b489969f3b4d2c9a75559934224543de87e30a8640fab86c37913ae0dea798c99928c6533c4cd813b2d563e14aca4f5d9eba3dacaa550e5a5f624544d096852dca5df4aa690e4a5f748244cc96852dca5df497d86e3133e05ecbb3949b28b61944798970d1fa61efc3de87b913425aac7c290e506220c547be955924de0f9c4d2570d97b2516c34b869517ae48244cc81dd03aa41acb8681df03b23e4ca8a86cd0d925b94aa589011ed6241c4d284651f3a16cc45e9223243e3ecc4a64f9d9ce23e744578979129a206c8448f852cb60a6cbc384bb2f02024c03c95e724c646741d589a1135e1334aad5781a40e426409d95951342230493a50e597ae2f64904899903ba075483597671f26545404986e3133e077c0ec906906f20eec1e389af09be094ca1b89a4af0f269492c920700f249aa738cf6b120244b4a3e88a7116e3e5a7d9c97928f94bee5eb8bd9241226640ee81d51f265454bb392fb0f7e1ef44d0809320d6132c189955aa5f711acaa58907134a4ae625c829b07c64962bbec9a30af25da2b40d027263a5d9ca4d8bed17f24bdc60792ff2e62308ca6d8c4f2e66407c812968123c6312c4cd97852efa4ae497d977aa5734ae4892577d9f6a5d9ca4d8bed204a3e4c4cb8b3f2efa4494971901d178a2d545a995cb04ee3ecc09180531f02053437186db133e12140c481c51d5a4df2911c8bd1092488a97dd02525c62f1497d976713361b9c7d9848507921b8c4cf805329365a147c98e710ca205340a7945b122a5e1c1e480531f26596c40d908913463e14872923705fa0a9cbc08f80af0f25344c093f52f0e578a738c99b0dc6267c0c486e7090a0f2436d805304ee526c0e289ff26fa5bfc756936b1f02266473c8e711f96422429f91870fc643927e5c99b28f22ffc6048c1f186a30b437c8fcb08da55d2bc3c2a7246d4bee81292e325f62f12bbecfb524122664a8a95cb2bb55e16bc28bd9224a4b8c5e286a10d3a516a95ccfb529362fb47c98bd717b248244cc951525725df459e95da9db330ac10a8c2cadff08645ff8c2d1812569ab40cfb529362fb47c9964b2d0244945eb8bd9241227fc4cc8bc52a2a572c80a8b3f167a5df64cc89a503b2077cbbe86e313355df6bbe89072dca5d9ca4d9685133e09acb7f894109ca3b64a3b57858d261a44a2d578384d605ec12880bb09ca092abbed767011e5b94b42954b1fa61efc3de89a10792266c371899f2dfe132c4a0973f28ed5b967af8f6d2a955bfebb3949b2d0a09acb7f96e52a9620bc7b689072ef95b96bb3826b29365a14b7f954b1eda3dac483977d2dca) (q (ReplayFast.packedGroup 6 0x2694231943b28ee5aac3dc978b2d0a552c4d2846311f624046e992c919c626849498ccd1f161b6c60b86e31886267c68796e52ece526c5f6897912f6260449e8891110621e44478dfd1abe446c78e90331a424bdca3e9547227a51f44cb83c92b62032c0639780a5ef3ed4594902525e24c745fc92f71eba33e4b728d4b16aa3e5c89687690bd21bec6168bff25fa3034b988c23260630e49858c4f21e25ccca788cef1a0a346469693132eea34a468b8d0119d633548f18c4b186a307c6048bf72ce259d435d91b525321de459f543b929a0f8ca1d89a49e63269414d8f309f3714cc01f89989e3b118c1d8950d00623c72a3bc6e32f165d9ca4d947713023e6c7ae95591f0a267cb7296852efa40cc4d284632c625e0418a94629f3751dc4c0897b12f23d74aac8f851dc61b8c4cf86e92f165b94bb3949b2d0a3e4cbbe85bd1f365a14b72978b20663484bb3949b0dc651dc4bc89812efa16f47ae893d1bfa374c4bd95591f0a1b6c60b8c43133e343cba1954b2a9a1efc3de97852d0a3d74aac96e52efa58c44d25785af0a4384a6b8883110e357c7e4954b0f7e34d4aa6963b16524094978931d2ece526c5f68bf925ee374c7c28c172dca352c7088ef31dde43e46d9852f1df63bdc4cc8bb32ce25974666975f17ee55d4240968b181e5a0432892ff18465de4bc68383133205ec235949b05f640dc911937d04be3e9426f8253286e2692bc6d73129b6314462593032e66478ca7891a91b42481c04c831506f13f267e48ef9134a481c04c83152afe41a4b9f8379132e13341c1837d2b065e344cc8e7120613f262f585e5134a0f9c9038fc901320c548345785af0a0f9c4d25785af161b8ca3b89812d0a5b94bbe8f5d2ab216f44cf97632f0a3ed47ae95592ece526cbc586e328ee25e44c096852dca5df468786db182e25ec49e8dd32e8655347c28f7d062a552c3df809920d2267cbb18d5f0f7a338c69a90331a422ca481292f1263a2fb45fc92f70b7a37f46218cf91a9638447798eef21f236cc7e4977f28ee3d74bc58d0f0dc61b6c60b897912f6260449e8dd32ece526cba1963b2ab216f44cf8f9310f2176c97d8999134a5634ac197571f965daabbfd77f1df21bec666957f185a2ffc4cb8b3d21ca3034a5e91b517c22fdc6048da31fa15e16bc28879213251dc43c949b0dc65a14b72977d1f0a3df418a899f1df21784abf92fb132e560c4cc5099a13214bc77d8ef713325974b7989a4a13316f42f692fb0ed626627cdd6b713324f8c4d2876b0a5e118cbab96312f02115c728831523b25d8ca2d8fcb110621e4bbf97851df21bec37f957f1f364a5c84c8996aeeb5b946a58e111de63bbc87c8db31a86355cafe8fab263e465c6e58dbb1b46559278ed781267b026418a933ca1331afca3e4e7184a650dabc2c89f1dfa179c37e85eaa5f73ed4666976729365e2c371947712f22604b4296e52efa3d74aac899f2ec6357c68786db182e25ec49e8dd32e86552c3df8d3520663484594902525e24c745f68bf925ee37f46218d4b1c223bcc77790f91b665d7ca4b91d9132e2cf497d94bd2b06521c8da8be117665e145fb8c0b2ef2303c61291e118a2312c97f93012e66478c98194f11b4646a2bbfc89f1dfa17927e4c99f293659143b58999134a05ecbaf9497286e48a423b8481132e097c4d7861729523e941dd83ab24c95d0e7ae95592d0a16f4b72977d1f0a267cbb3949b120223ec4d2963107ce481cbb183151abe5d0cb4296e52efa0c547798eef1b4623ec4808b29204a4bc498e976729362fb45fc92f70b7a37f47ae9559188633e46a58e1121f236cca6b88831f92560cbbf8e7128fa22f45d9967119c61da42f48d3517ee15e437d8c0f2d0233346908c2d18163f427e4c99f132e09acaf1957f29a64f6477c913d2b9e2662ba1d74304d6578cabf949724563be44cc96450a5e17b489e947d29a55d0e47d89010b7a265c29f8e7128fa5d0aa4bc99f04d6578c9ec5477ad0a5e2c4a686e3133e1394b72976729362694acb9476a8775df4bab8f3189724962bc8cf7d22ae4114961578b9eba5d9cb2d881b105e268c4cd86e32d56267caac978b133211acbc8803b1e622692bc8d78b1766409c98e976729362fb45fc92f7127620bc4cc846b1eba266cb5595590db6305c3718c43133e209c69a881b1a42268cb2d8d0d128237f467c96e51a9638447798eef21f236cc59490252ce22fdc607968125fe308cbbc973129b63144625973323c6407cb25930921e24c44bc8977f19c633bc6828d191a5a35046ab943b077e357cafe8fab263e333466a8ceb1a02345c8d795d32c9a36ec6e592ef2176525c87192ed1ba646e2a1dd43b2a9a0a9c48389a51b463f246af84eb2ec60f9c84c4fc9928237f46e98fc8a877267c4d1949b2876024c4eb837b07020df4bc68f1d133e266426f8253286e269278ed031090209b4902543b933e26640bd846b1346526c7c9906906f25cfc1c1837d099a50ec4cf89991346137c1299437134950eea1d9030af235d9ca4d978b13361b6c371899f105e26640bd846b1eba5aacaac8f85104e206c4d1965b132e09acbc8899704d60f2404d899902f611ac7c98f1d06f2544c1c184cd2eea3e0481b8e750092094c12690d505e95e46840979102f6526c77c957f134a481caca813b24de1944a2d91d929b9) (ReplayFast.packedGroup 6 0xcacbb7583f8ae260fac25cd012f5161264aa86e91289611e01d9576b08b09dc7f5554faffe553c161584385b6475ac20d2e3224960fe36c9492b07b35246a597cf07220e24ab8525b85ee496ac1dc09706e160e6c068dc4b06f44946054fff9fa63ffac1ad12525b145d68359174b06735246a5942b2631438e3238909221947f68fe90e2a6934d1c7359348a487335c675531990da4c62bc6d78d248560c6ae98cd51aa633acc17cd3d305b3404bd48d28a93b5274bd4582b8a721ab2af8cf0b2be160a674a8378b04f2f5c5ec95151f1e4892a7cd4f91331609669e95d4a2eb0dec1bb82a322e9608e62591e2b0433e0481b925ab03f44946058c1eb03b0a9c1b8581b80720bf4163581981365b12c0bd6ab20dd605609389aeb027026c9055811854e4a02a1ad4352f51603e16589c705914b5e96b91baabe350a4af853eda63e55949f69196b01b11042218f80af5734ac69e96612f56354a9aec04d01724d72b41d6831efe1504807580b8c7e4ab29a0c0312681602619283a7018a0e7aaafc09b2abd39de4cb90e11172480c8248e771d7a0dcac03d11b269560167d39202a2374d1c9a44f5b9ebe3d6c88d5803933615dc79692a0b0031b5c36c8f7eafff0e9c161561192aa5842bfecc2b2a9a30b2bf4c7bf2fd1586e4cf949b0db6586c8484f159e2a178a9eec99b0ed64f749c58f82ab87267c37695c2aff715e44aa903caff309ac0679090afef48047c18a2923315ad6b5a899cafeb105c8e254418f6e5102bf9d1991f055fc667b93b919f14ac6298861125615fbe3dc9440afdb0c941d39394afd7192492252019fbe3e0c29c9200a1cb496492a936121c95fa648388eeafcf1ef44039274a2ff3d8c8bf57e58e7626c2bf1c9990d7218fc94b57e193321af4298916aa523241c94857dfa622577abeec5bf0b6642a44cb57cb978a5f2abedc8c1113d3c3e78785e89d873af4761543599c6268466691f528695f6645585e4afaf00cca3381b324915f2e81797caafab150c8074f1b9e363dfabe9d1bf23815f46aa68f80af9f50ac7c097cd9a920e346a557cba24a5234bbe549d99c6268466b8ceb29395f264639234af6f3bbca39553f9a92352ca15953f228d3b0e76183729ec33d84bdb52258d8a1b2c7c154d9a2ca536429c8a3724495f1e6158c34af8b45942f457c3af8617ac7838f110d5d5f0e7848f150d5d517e7c78f829e8b25544cd4f3f9e7e45f47a2945e9e6f3cdc2f457c18ede1da44d857bfa07a3cb47c1519f9fc2467abded7bd133d515e2619456af2b00b4bca57bd849a097c91457bb9e12178abdcc8ff120a26c2bdbc9a1207e28ac93c52bf8db24afabdac9071f055ece4038f82af63098484a57af902622e444f541b933e0934a0d57ad8066497416c82c6a5e74d3c97997aba1f6347a973d12d2521402e398872f27fe20147c154998ed64f349fbc68724615b4e6d98db72da54bb697690e29d970b0c1638ecb2c253f3e45588132351576e24094a89f6b12c425a89aea35316cc45e889ea26f204c45e9624ad2b5a5489b91a8aefb5df47da95daa1df5a54bbe8fb521dd4ba6b4a8fb52efa4ba2979d6951f6a5df49798fcf27ee526480592e71ac1510e89b9442a96b5df47da94b4a32f44dc8cb5349ad2a4d2296dd77d1f6a4bcc96d52d59f6a5df496a530fad2a4c3a878d69521e146d67da91b4a5c35a547da977d25e64b82968cfb52efa4b42969cfb52efa4b4a972d6952efa3ed497992e4a05f3ed481752d79f6a5df496b54f39f6a5df4a7950159f6a5df480a501d9f6a407280dcfb520354496bbe9124a59f5df47da92cea5f35df497c52f5aefa4bd45fd8c12a17744dc85d50e3a26e438abd4d6951a2d5e9ebbe8bf8af4b5df45fb57a3ad2a3462bd0c08f247d5e3ebc782caaf3f1934476579da8ca49d2bcdc541251d5e66a32904f1f063d8c94257978f8e23dabcac04124b95e4e81e9742af1f51a4bc750d5859e0b2a73ac6451e925d62b43c53d2d0d4f9e39793e6ade700cc9a05099811e48ba7e8c5790ec616c48b285ed241e3e6c79bd469058549be09d926e9e8700cc0669340ad9f4a8c95693612d9d3cee79d917d1e863cdcbac50e5aa3e48c2bb5c14b24dd3b563228f3b11e63d0c8be4f3b9e763d2447953f1a4aa4fc49388ed524a93f2e1d393b0a5bf591488052ddaefa5a547da92dd26923f2496f51c1a26e4bbc8e052fb9f2a26babbfcff523ad50de18996a0aedb5db4a7f5223a5b24d0e9a191e2af1b19443555681a1c222f41b9565dae0a206c93155ab932e2304a834e779d2a39dcad54ef7878e470ab88d1532e213bee23982c0ac2b206cb0a4fc999c257146715137a26e383c4b98e10a26f44dc4ce51e1984a4782aa8d5511341535e9cd87810eb95e1625c936126f6299c4a454059e925012aa6c73504322672a0ac52f28295d0e9188f2925454db609d936ca8c7268c40988ab24f95df65f6949b17dd55662359378a9b7267460b8c2329b55afe96696beae83354cba0529980720bf4aba515180724542b3ac88910f2446abbad5651b75551e3f087e31efd4ae648389a508c64ae297bcf9b05855d9e82a911aab370ec4acd5293933e09acaf1922aa30f0ec48c3543b934a0a6c7e3539782fe4e5abc5d78b133551de9a291baaae73e0401b9572af175e2cb72968528ee5aac3dc954b120e))))) (q (q (q (ReplayFast.packedGroup 6 0x4824c2b56ad932e043cb56555f932e0f24aaf58b1b162370ac7ec04b05fa3eeac7dc1851ef950f61df839eb19f2ffc60498cf13355b6e4a48a67128948ce9448a3f24653ffe3b185bf25113aee75d8ffea60f33844d0930b260e33dc67c96db19de201ca78943d31f330d4b9958b396aa2d4c09195cb31664eaac7bc8f7149623cac62d4f1318963d60918f80a1db43b44ce50359a7a335c81a58f392fe5852c78cd052f4563bea3b91f313354bce97092f2a5a3266c96891f328ed611ec238998b1db572cc1c56bba49e5484b5d53d787c64f4ac73c81b31cd4a9e1f196009e43477c79092a69e17267c0f980c727b142ce4ce896b0c9e42cca5f8f0b1e433c849eb58eb933a193c7859664b1d3200c80558e59dd6451aad4cc092b51618e4d08ce323ea618a91ac8bb12de1e2c91a572d886a5cb27a2c6db27dd639e4ce95bd31ce3d144c098e49e8b639cade899d133e25ac7a296230db6266ac73d5bd133a639c4bf98e4a7af23d4a2d93d71f05639eade899d1332267c0bd896b1336255436d9041128d6396376896b1e8a2522c71c3e5089d5026a0495baa06b33acc1650bba17640d2890c091224163862659045095d637e82e9540ab7b26644cd95bd02f64faaadec9992b7a26941f18465089d637645597daa7574eac5aa58db93421f1c46294c4b1134d0cc4492d4a2a715148a958d99fa6211c1bd56559e023c14b2a54d99dda5362c6bcd53200d5c464d089970f022304b8858a38f02628ab37c99f02f659bac6ad64b19dd634e6aa9006aadf4114ab758d18ef619e429f8fbca80f4e6ca0358ab8aea62aabedc5b32fb5633e8169898b19b0cc419d8376b197193ca2d579792d25e5a80cd6ab2e8540ae8159018a7d7267c371876327d55f1e32288eeaedf132cbb75867b0ce5f1ac64c589250d631e80d92e2b18b33bcc61cd052f4d630604a925eb137626c69458bf8daa5bb29ccd84b2f525b6c9a3957928ed56f6272899f2b7a266c37193989d8f3b1c1518372b17b450c3565399933e16fc90c520b9a86355a908d21124155bfe5eb81d917b15e86aa697a11339619e60b899d30ce5bfc9cc55639de23bacab1584db09a2f5ac5dcbd7244a2f62987c5390d5d407eaf19137132d5f5e4cc81712fad55b67288e532ad956467278e4d2b214c06980901eae635cc480f5303a6024c0a811d731260542ee85d9022a05742ec81557a3af464c3aa24d7a31a5d5e9ebd18d2c9f6f3edcbd3531da63a5e9ab99cc512e655e965f197a4a0f725cc269899caf0f5e1c4d150d99336497c86c907b2892268a73bc8c11ced4f7681e93dca06340c44d05799af32268abc8d41d2f213d867b089a0b007600c4d1557b9dc655ea7dccfb9133d586e371961aafbb591cbee578383da5e0ab6cd6d91341447e88f89a0ad8f1734b6354b7a96e267ab36c2692cd9506672e9418a6ff4b349bf58b9ac8a095a8ddd2cd07ed4a2e945899eb07f2074c1f52bf8ada4afa9a0c0b92681548ea91899eac7b58f44cb4ff9aa3e3fe27fdd51f1ff55eaebd591aeade705e4b7958a5b14a46eac5bc1b3249d62d621d843d209161bec3789a4aa93265c0889548af735ee46e2543f807250faa79d4f3237562ce21e843b1f0160e6c1c8dc2b16323fc6e25099932e574484c51e38ef659ce36a875c9f731dec36a8fb8af1f5e3c1635779986a4d0a9fccd4327f1452e6e18dc5120a371487c969911fe452ac4cd8992ef143d6736975321e9465e98f8d05232e5e8cb3954d9932e3bbca6c52d5a5aa478ac57cf8b315b16e42de8f7eafcb268481b8f81053e421a8b9cc2b185a45ccbf257c98f1e5f22c55c85725094496892902cb1534b64c139124b14f267c13581ed27b162965ff94f2b14714fc35558a1ad564fbabacc61322ca185432291392eb152564ce89710b221e243279494b13f08cc11c91b29f8b3f14803589d838607047d15671ace25e92bd4cd032f514a2e2d8877d251561de2739876b1373354c315899b11230d2c4bd49b0db64f02c4ac2d90599624e59f901ab12340dc1665183a2ca460c2f5573d8eee5cf2a77d4ef204a504c59456ffa24a3e4cb7f9514b11f2d540918b52a4a7269492c89e924a55bce06596f2a6db05b49b653ab96a660560929814a70f4e1c9d58f82b11b28d4808588b91fa3e0ac22d845132d62268f98c16a343370c6e290f9088611048d0555faabe265a7b0c7bd1ec223dac43cf912f9d46266159189185962166158c2d2fa30854be8533f96522ecc4cc8997167a52f4bbe4f7b9b465a529a2d1bb2b424d1293fcf1f24fd3dc67b88f7b0bf24cfac41c033058d619e60b8c352732619cabc588188824962c3fd1bb268a61f66158c2d2af2086410a91e4a887510c6d18da6b0f730ac6168219042a40dac3cd64d1b7561de1df9808b0eb3e6c2f25873849a092ac38ccf7101633e2c37d2551436495ac36cccd1342338c8fa911ab0d7503ca6457b399ee33e4b6d97b2b0d31f0ca625867a8464492c32c8fd28f93c3e78785e4aa3b3f4cb9f5537921254da7e1c99f22ae3f0aae2d7a92b8a5472c31cceb309560ee1e1983ab0c335246a5985f87120e444d74f619ed63d82c2ecf911f01616e1319080b0b3313cb99528b8daa1d8c945531987264c62c2bcbe12f4961560ba92c4b0a70bdca84585184d64202c27c32b307561368f38bd8aedf) (ReplayFast.packedGroup 6 0x27f45ec59d393460e1443752cf93321b040f15767aece268ac44d889133563d630b98f4a5ab405496a59a3b346267a80ad015259d53a672794e8ad4b3b84b52580989ce602275fc9691d7d5f8ebf18998a48b1bcc9225239a4722682c84c47f321164962d899249fff3ffc4cf58fdb1fa2682c55d8ab13455f9ebf389a0b17f1df4c5f55639de6558a80fd5f5203d67468ec848cb39f252c5318944a53b4a744ce504d8cee4132caac07d32a94fee19581f301824feaa49c8312925654eca98998b1ff63fcb3859cd87424dca853cee31dd225a485359cb9cb6395ca8a59c99cc23974a8a59c7899e0dca919c99f0dc61d8c91959c58ca206dc35859c390624f6ace0c735041566fe7d29266b027604c4cb59bd933e50749fa59bb899a1314b3f59b9a0d65c32cdbcff52e513cd64cb809b2cf542b64b590acb08300e4c20537ba6ce2692c9fc567327d5e4e7879792b36b11344fa8456a497492c4cc4e7388c639ca944c46329b954b6a9680c5251266d4b238399134a21ecb448f9b0bca1dac4cd529587ca4e22944d52d01a603541ce89a521ab118cbc0552d9122591c4cf952d21aa4a243b0899aa1ab267c371899aaa5b19ac4cf584185fa4e3abe5d7cb308166d644899b52c8e54b44cd59b5933666d44d0857921aa034c06a9207134943564d180d307360e741cc950108ae113ca70828f21aa4ddacdacef911220e6c44683990fc21f8ccda89a3133615b4aa38f892bea0a3c94a936126f63cd4b6d84b913494deeb55937b134966d62bc899ab3670f94b004f1b88c64de279acf351e3566c6b228765245566be89f95dcafa7371c6fe97d2acdf267c275966e9d0b3a3c742923e9d173a5c745923eb35b26843dd9275100e0b2acd5cf9b058966a68ac90e4b34f0e841479294a3ef47dc4cd59a5a7ce4a72c95c3db09d664aa8fbc57323ed668e135941d2121668614d9964b33f11acaba523d84ce046491e4fb191823ec2ccec07b2afd4b0615492c0b08f266423598469ed362e4860825aad07118c1f19378ac17582c7be596f92fe65bacbdc5b132f614bc8d8597bb2f6551c4179682a45f265c1e4922eaf13118cbc4539f88d64e7ca574f5f9ebe3da493a599b9306267accccd43262e577c98f932721764bb48dc8dcb1b765594afe90fb1aad498e4d18311051e498a72ace551c9e41142658370b32f5b147c05995b0ae4824b38599382f619ec4cf5691ad22113a7e1c3f307ea12ac7e15841978a26645d892093081664642e886313615f8e3b597e2b31f4764bb054938de2524acc6d0dd1efd662ea4d81ed20bd66267e987c706e9661e36d896b20bd542675e9508b30b0d546a45983932e04541de9202a48b19c4922504d8de64132a20d5472881660687088b906ed65fe4d282911f8d426e45c909ab2fb3554ae9597baa8e53d2cbcc99d01364eba9aad3591fe5570e4cf87610dc6570c9aa901324815b0e4d2829b2d8565de79194469ccf39bc733922eaa7354e44cd596bb2d6266acbacf0f21395e3e8eb978eac4b206cb12515188d6395c72c9150b2e7054c13b820ab2e341747bf9089259165be40d9212b2db0534c8c595382e6654aa52c485294951e64d1881b28f165ae27293eab2d326942329739ae722692890c997021e4482ab6c0972ad9659e94a82c31df261d2cb2d73522c55c062429700a83350641078217135d658e3bf9066aecf472cbb353bba77650147c155138996544acb0c4e52dc1657eb2282510bc93a467488e8506ed65767be94e9a9d257e2934c9a324d249aaa10cc0929b63094a10595b8ca2193c8d94e959cba395c048906b06ed60a64cb80913052585acacd9592c2e3a54746926ab2b33a14745926ab2af15e445585e8b2ab0e0c048810f2551654e2329374b2a30a6c1a955bb932e1e242d985452b7562662729622a59f40949788bcd30ae302c96798991335653e6e591c1a3724702ca6c8e51b65652e0b984793293117c228594788f21142ca2c577254562269699888a9e7305ca7957b9af72370aca1c8c50b0e213aca0d2cd07c6251a8e0d2ef23824bb44c1902ab27f160c9135515aa2a48244cc4ea583f207dc9164eaf9d5e3a9491f551b8dda546ac9ec3a12a193afe4b5907b133a026c75f593b92d25bc2c9ccf85240d64de1bb90e1251d64d67508ead247d64ce4cf95f5283a5c5290ec99920d64dbc90e593192d61614395592f933e09aca0e93d8b25b2494495910cb2571194a48592992aa637ab39c5cd2ce544ce899899b32524b34c8b592993361b8c4d2897f090a16fc8ed91bcb22b0624c8a5927adba4682c92c781278544ce89986e3133544ce4d283e312fe44ccab056c1ad8249c2c91d9232aa15a9682e96a4a48b236c92259239d7a48da899c5bf226559ce3be9672b2434594ae7591f8646604291cc2f7247164768789310b23715bcae7591982e64dac0e25481a9023df291cc2a32471645e371897f20dd645627584509def133477b59138dc664464aa96dab1eb265c84c98f4acc71d94b31590faa8e56e2c86c18909d61162c85d5d3305e354ac84c1732e05641e10694a8b20b2304aa38fb0ae0305ccb8056098dbe5822c7dc18b31f5494621b9250aabf265c02982772abd4a966e991b8a5374a6c9528a551339529ea538f7eb20751dcc36575d82e65d72c80cc092b4f569cc1158ffa052)) (q (ReplayFast.packedGroup 6 0x53e2cdad1d933694e9e3bd93a6af1b3e0c4089788a4b7398472d925aa75f4ebcbc64f399e723d1c8865a3d92d220544a75a3b82f6033cb0d899aa1bf459486f5a3984be09b44d75a3787ca2692d1ad1d92ebd68ce27594b0ae0f265c1e19706b013266c37196fd3012483abd7c8ab2f5d68c635e927ab45f308c61c4e978ef21e3c4d856a98c865aa2744ce891d2e0ddad16cbd717b21b2436689b09ef7191448686c30d6d39e623580391cf245b2a95d52b1ef5517eb6e945eb4570ef4ccb59b9861e66e296ac999039600e48b656959cd6612abdbceeb2f6d3dee4cc846b22da3ab401c906aa6fb22ac2bc85eea92715b4a4957178762268c9ac881b11395ede77697b69d5b3ab4b8b937ca67f1214bae55d990365762d14c99d09965ad2a7cc9a320d63e047489268a4b741ac14a925aa03f25acb5a59cf8c8a4332a9ec2a726ed39ee83d84cb1295491e01c81cb24993ab67548ead248d6866671964b19de4c14a4f90f12f4e350498b95df263e355cafe95651b76372c8dc9103205647f48028dc71b6e369cae98d53343234f2741d93f1f053c3678692789ccb3e0c9f385890e5549de17b9276b4333354d0c4e799cf255d2b21cbff31116866c318d28ab6756ccd0c92cd2c86399474180d31cf6031c4cb897f104e22f489b889d13464754a9e99ce9ccb686473280d5240d3996d0c8e652b66209c4bf9a192c8622f444e9359203d39964cb80cb240d407e1f283e7240e407c732950d134556cead986e313355a3683d968ca41f266c4d1881b12aa483a9bac99908e64dd2d12ced923ca55e2ad9da19259a08f411d964304560f8c1f283db14320f9c6d995f522ae578c5948997167a56cc4bf94bd25e246d498e999525ea303c97f9a2517fe5084a7c899b322e268c87d8d210ec62ffc4cb94bd167a2ca46af8dfd1ba634d4b218e831cf6475493493b707060dfcb68951534522ecc99f98cf2e664c049ba8bc53112592c6668f7aa9f3481c7329107324a3e1496683e31336645c4d190fb132e2cf41ed8db31432374c69a8bb3267e53e492798cf2a3e1004b998da31b864c040da899b322e34845ff94bd12fe2ca46af8dfd178a4134844951b182e3334a7896952686508c96a5375a6ea2662d14c97f3249689e4d1906b24d168961f1897f26c25b6c4cd8831105e1d8ca6b536faf8e49629bad37526de41ac01c924eae2326842a29710b447476422a50578972415aa47c463291d673e9b084b9339d68861d8803b26cd573677c95cca4db268c25d839724d9687e1659469343d3cdeceb8f36b43f0b1c7cd91d70bcd687681b9788b4374174cf25a19847a08ecb005a17841e4aa2bf2d0992fc94d0ea5a8bff25b24094c7f98cf13364d0c96a97fd2af23e4ca8a5609ac12266ab8ec28d2e395dae09c976ab42b3e9c04d89970f021734a045403aa8e22e494751e797b22f5c6158c2d2ffa1d048f359b5b36a500c226529988d64a62d09c13d1f0162064d28299310155de7c0936b006a55dabf5d3e32fd56766cb599d8aa1f268c9b0950f29ed684614d89a4b41f5b24a3b5a0d833e4732d05d3eb1335682673e9206a73333acc25939919f1681e97f9022ad935ff4b64594f9b764c84ca75277852a0b2283ec46320f93dce9478f7324ed426e3f0909ab40b1e04809877b1fd62672d01d5eb1efa4114d00c2913021415e2639056b3ff05fca3359fd83124c32b64d1f32af226747c68ed91f0167a681d83a133d13c8e9ac82ca9d5749649388eab22c64d647c08f232d9167ee35e99f98a6e1ac2cfbc5390d7a412abe3c9092f8d53a6061803129d13a1e74399f59d2648faa2fd43128be5452cf7cfaf095d67c641399e4b16b62d4a8255a983da266c5ff95a8a137426c4d0528d84aa4a32cf9c99b12aa15e49515223933a30548f992229dff0c4c4a258aba0ba42ca92fc0790116497acd5c0471f45403e1e69204b32f11e424189ae9d7f41ec4b58ebf1d2a665a7f6cf7d240e49baac6c46b00763b02b53c9a107920aacb535569874255a2cf6c9a50a861f8c45c87c7122a200494785bd104e67b4451897f133e227c27689691f0a118c8b7958d2f2e3fb47ae8f3d0c9e267480781930cda5a4434c98e313320f9cafa992f22cd403e400928f05fe227c80799ab1f363c4c1d082c71f063fd4c5559ed8fc61f1c45c99ed1dfe67cc3f199ed1dfe67c4cf789a4b3e7245494759f18f8e22e448a8800b3df4d6417f97891156268acf6d3590b7a1f8c3e388b90a862454807928f10023e6c17f938f134967ae74393aeb3d3033caf459aba51e200480782ff335558dea4d9636ab1b13ac3f192cd2dc226642a1958cb3cf678c8de59e592d258645298942a733612c9cc880719ed678e17499e2a9fb53f4aca59e385ce48b2cf0d5d321f6354ab6fc99f283a5b7a99cd2cd27aa2692b1bc4ab1285400680096372672257acefd6470e924202ceed0a323b2114acc8d1cb332249a2cedd6992f71676623f83ef08a9483e4d185bf11561d8c2bc9793241d41b62a2891520d9434648888c921a1675e7cd85ecb3ab42249c1577d8782470ab08d4cd2c21489e2b4857f244d5f2e81297caa96b52d4bbe8998a7d311ec9f4566bacd63fd4161550b933200cca8553e5a28615149f2922c9fff578c7ff514db2d64532889d6450ec6444a7dbcfb717ae4c748138bb31762) (q (ReplayFast.packedGroup 6 0x4bd4c309a0725e24c7497a8e4b188253a45e28bcd332a303c97f930317fe5082c30d02325fe52065ff8c0cb40f681c80d8b3d1c9e39347259480b40f406c59e9341009e2ec4813931d25ea26647278e4b31f65644d318c41181e681ac1ed83d03a2074cc3058efacfe4932836c6770f0241b2a9cc99b0af254e2969d2d331dd66d61ed99b520fd3b0e14b8ec3058d4f2e50c93cb240d3c0e48a95eeb36b3cf4bcb53c78c96549abddcf072f754f4e335867b27a62662d24da4913415d3e77c974ead972454b658fdf1f0553ce4d289a305360c6ccb258efb1de53ca9e5c29b2b3554f6328926ea3cb572cc4791e523593ef69f3929eb03b2694d1188f911da3fb621a9258a72f4e5c7f655c387464e52c22c99700a66112845c99d0136422cae15a058d661ac48a19a04a1172674135908b24814afecb589833225486627383e32dc154a6b5593d0ad5b265c05d826b2d5955264cb80bb2a913c36786928eab8b4b342265863b0c65714c255597b2d6565ab08c99b2cee5842737ce6f2a515acebaf846b33fe00cc16c9574afd73dfc31e97eaa68f65ac1f784aeaf53612cbd48fc9268d604620c91d2a467129ca4d923330222674b598f870b7220c490c81f1133656749ed92bf1f4e265c1e4981d009e02ec9169617045e0384ac95219a7d6266ab59d49b095612a4c08899d2d66486491996b7032226649a08fbd132d5ace4cf897f0ef65accadb581183da4fac4cd5219a43212b42558faf3022266a90cc99f12fe16fc90c5233933648cca9e93cb0952129c255949b27d607cc0f893c70b7220c4ace93db1f4e0f24c0e80cb009e48b4117960113494f1e9e393eb03e648cca9e84a9095a12ac25199b527d612accb059b593324374cda864f13321dac9f58235032608bca708f8b1efe3bf478197e32a025a3c51897d8aa0354044d194dd26ee0a3c8ec82e105be67ec7d199592ea63aaacdad60113494f1e25484ab279212a4255949b133e25fc2df93c6a46726740f693eb133554f6a9e923310624afc4cd5233a46612ac7de9961133154f64ce81ed24656046c08953d31573fd4a3c4fbd895612a491987891f7a62ac25584a903da064c9f199b5223a3d5c89d58abb156118c4d258ab895612a49e481ed293653749f991d931553ef69e48f051e025404a6e91d91f794f2ea4d8997246607b485b8997279648cc0f6899d0b2234d4594902525e24c7497a8b3d297a46d4cca8c0f25fe2ffca1095a92602266c8f98c151f72357c25484ab1ba64f245e297cb319e592c982949f13362694bb290dd1331527eaa38ce3293e50d466697a3289247d4b5b8d4113322ec498b93572d8e4824afe8c4325e63eac96e97ab2ba659346d48dbd264a5b4c8b789a4ada736ccb698db7200a37348dc910323fa69dad05c6772dd948ce25484ab133e25fcb599232a797265c9e5858b133a07b4d0553cb9062265c2d9949b27b6266a919d233133550a64cb942927963e0a90cd49b2432266a7dcd49b112622447dc899d03da48644cd53c7a3b64f1a7dcc99b1122223444984a9094e12aca4d8fb903e607c4c4595b527b63e9c1df981d35122692c45c87b112612a425684ab094607cc0f896b71332622c7c28efd1efa61dccd3588bad6e266486e988b2c022692d44c1912c013ee64cf96b31f71669e3b593cd0bca268c77c99a6b1173dfc7c594e0b2bb3df4019995cad175a2ca2d988ab50f4c747db902725e22f14a778bb0b50b6954a1e5a83a77255d2d40d20727a555162df9544b253206cc945a7fb22e299cc795a7da6c212e482e9986a58b50749628f7cacc71bcc3c09662a90b13aca42547fa8fe17aac48c46313325bbc01d813d312169eeb658a472bdd69e6b228761245569de81584ef217569d65aa8b532b9618847355a739e0a3c048255a719cba395c4d183a1299541ce3249072b3eb3bd4b71549f99c6527ab10c9972c42023ccfa58c1a83a6302744cce3134247d4985549fac9633bca4f54c183be5302ca7d565329d652623b9948a2bb2674264915caa2702ec4ce826b03da544c04d84cb07920a8cb628e8934e23e028e1c279238569c60888049021969beb8089a4b4db422485a5a6b9fea453abaec99902e600ec235975d036a4932d27c96b31955c16b82881b349e5c32d34d70510360de41c189a2b4cf4174cc3523793420a9c91b5a65a04a2ca480d9a4316795f6e0bd9100a1cf439cbed51df86f24acc7d3907b23bd698e5e2920924456986a109858b4bf13ac40d9212b4bb16fcbec516ba0f612944a14f479e8e3cf43585977b2ee45aad2dd03d1e5a511aca1c857328561ce1319872b4b311d423d89aea28b26941ed9144a9d72304a755a579062489ad2ad5b31349694ebe592d8b4a347ac7bf5a4f86fe268a744c99d01263a249205247a48e266280fd07b203d567e3e2959eb49b26843e38915223d692e60b8c1ea6130c4c7be8faf33394c1698293091f9233baa83d507132d69260298485246d691e3e1928eb48b268446087c32a8e4a3ac0ecf7d208a607272ac3c901360a9c72a52e3a04a4b8ab4dc3252d35690e08780910219619ec339822b0bb572cc47985d235961a6c3489a0a4472f34c2b55a9b0b25cccad48c40b19f266c5ff98cf3046488c0f68c40b483370c1ff89a4b47f268c7d29554b23722ac2dc991ab03360644ce54f98626) (ReplayFast.packedGroup 6 0x573aba9c3e507ce57d41f192cd223a268c27583bf132e5c1cba9826b283a481c7f0962f073e0374746899b322e64bc9158eb31db63da67b496289eaf3e0ca23853128ca189c93d5285adca5a14942511d88c658c427583bf2dfa03540699780a247191489188f51f3e240ca3e5753877e265c04d804f277d3f8e75f9726b21b1214c8653638f0219ac90058ffa0261e048485713a2664fd2a45c1912915565e0f69596a5130f6c23e9288a40b0954a069a39078e4812a1dd51f134a12e4a1d59ab932e0444cd54fbb9d8a495ad37d2cd34dd53be14b980ead2f15e4bd2cf9b214167f627599fcaf6b23bcbe397b4a04b4094c2b97a52d2e4b8acbdcbff13365d24c1191f3182e60d2b5dc99908e65aeab31d4d50e761d0c40189b0a887530c9d755d3aba6510a9bdc997167a52f481759b9b0ae3eb480d5443ac9a510c4d24e5b877e396c15199b8a1af473c86b894ab50f611c753953aa34b014c35558a38cf2628abcdcedf1342551cbcd54eda9da1d948d251ffa3fe511ac49d2c529b5545e132820f011e4902b1bd2e33069470e1e691c29fd3014c7f458e9b1d24f9ac68c8b91052213aa2ec9150f8e2002ad3cccd31865e9ca648ceb33923b6466a98372b4d45064d0897f0b7e4502836c8c12e155c464cb85cd2e21406e80d98572f4a5a5cc63558db32a2f34bd29a631766631a982d029306e48245d95a61a5f26982b98d02d258a4bfca6d97309d7f25a475f54f9a9f2268a8dad99523695e9e68397a6a893341ca2457a39a0e5e8ab25d64b26095d76b258cf0a9e353c49825a25a9e233c2b99cc372e65608e61b98229f6f3edc60655779f6e303a97acfb725e94c7698e8c0ca58b4c74607502da63a4bd2a5ad4b520594b66a5a92d8a05352d46055025a04a40a2978d02525e1406e80d9028a3bf5c348ef564389d64e84a1e5015a02a590acdad2cd3369682e36f9a0aab5f56bc96258c19c966302bf5d8012fd569167749a44b1134054c44560792fe581a755c66b0ee61d7c3ae53c791b64f1a839c66920e569a64139a68b17f267404d9042b4bf260cd2f5705904e5c12d1dc4eb3475695e2e39a56ab870c3cae1550f92aa543a82bc31320ad5c5e1d39716a01f09cc80759dfa936677accec315333965e683d9978ad4b1bbcb5252c7902e4b1abcac0cb03225e5292dc2a324b54d6e2c586eb26b567d677699f4ae235c444cb539d89c65fb2c30cccd30c159c60c49040a1632f34b6e9856b233260499f5a61a5fe6982bedc2512fb55cc6c2c9730b40f481cb005a61b4c25cc2c30d861340e26645d9803b204e4c74c8c899b2162408c6208c432606681c5d99027263a61845ff8c0d28426244b38901b167e16c459e877b0daa2664128803b22da4e744c184eb317e682c33c8eaab233267460b991920464c0c6208251133655dc5d99027263a2ffc6065577a9b6308cb388c3920363b64bfe91e7167e615c5e68bc502de11ac8b692d52aee6894bae958d0b66230436586110a8a0ec49ac80d72e2e03d4532897f130241b44cf817b28aa5d7c880901303624764a2e899ca0db2664298927b1022475ca3d899aaebb266412884eb2eb94e760bd80bb0a8a1dec128921b2dc24b34baf91d9036a4e7483698d112d61d348449636a163681c5d99027263a4bd497f8bff18193aae4608eab2361681ed03931d25e2406c59f90b12a2e681cc30899b31266a1c4c0931d25e2406c59f88c10b6657644d19717204e2ec401d937ab24b649433588c12cc61bd4cbd5517b40e4c74978901b167a3edc5e28271204e2ec44cd951729de406c7dd8b3ea9df13c44bf94ee9d57406ca498b3eb1274c74978901b2d8e2cfad03d86125ea2ffc60692ff20464c0c6218c412842681cc49897f1885624ec4986ed0eca16fc9d35893933a266c371989313361b8c755899b2e2613ac3719925167e406cc7f9363176207acb7092071349624ed31992531264bc2755d925132d5c4e01881872e25681e6219a071886266cb638b3eb40f406cc7f8bb132de268c01d952f1349665680d92f09f771b8c2df94fea72b0c8c9ca5363a5e263fcd31936317616186c308c412046646498e902725e22ecc80d90b1167d6186c309027263a3eeccca9861204e4c7497a89a1340e266c5ff8c0d25fe4c0ca1098ff20362cfc75596c71fc53eee59e901b31fe3eec607930317fe5082c48c99d182a47ccd174fe38dc625fc3b19a55133200ec12887811fc6682c33c908934fe26944d19757076262449e4c10f00fa03da755ceab34c6139489993c9134645540f9956c9d57266475591f32ea630e2b6ed7fd33965b74d124eab933a5e0c4cc5753af063054611568f8b2225c4b6a55018daa3b94338863d2d49557e4bf96058ec21b542df93a6b4cb0a5c8eb5995b0c2409c98e92f51886408c97f8bff181961865d9986125e24c7497a999517662684d328bb10b7e4cfc4c19605133a557c371899aaabf2ecc4d099252abd6656d318c0f25fe4c0c5ff9420b2334bd497f8bff1819648e98e8fbba5ea303c97f5a65b0c24bc498e92f51886408c97f8bff1819520690389a4b0c32ec4128803b1342406c59e80bb30c211aca40901b167e2eccb63899aa90352047db8bc504e2014c24283c934ca3eecc91903726d6646474f81aea903310c81192f529024bfac30c17b1761681ed0392f1263a)))) (q (q (ReplayFast.packedGroup 6 0x68143558f810d7a1d147c996e3328a511ab89d77d13466954b895a3d93365df44d1991707c6206c265895534aa25fc3719541347a483caa496c7133205ec9eb5549932e5524b5683c9013609ac72a95132d8a3e04cc1832b054653841b993cf24360e2cb019204aefb16fc5ff92f92efa2cfccca931d25fe6954c228bc52b1a508466693030536118c8fa8c09132e0f24135809b245a013caeb8e692c52266c371959734fe34846fe897f2c62357c6e990d51e3a4a247c3831524be36cc96198390ec63be479b8627024e0494c3e9999132e09acd2a922d02f64ce4baf921b32761204cf182e104a641a4818599993322ec4aaf90dd2412631c60b8da3224a60d4c7c977929e23354878975d31866664694943505ca579caa3908d06e24174cea577dac52266c371959734fe34844bf90fb17fe4be4d2a8d5f2efa3e1c18a933d25862ca477c80790ec64bc498e92ff199a118c14d8f370c22183c87c96c70f02535c4cc8bb3273e374c99f88d9105e555c853984d253240946d98bc52a3634d46d1987d181250849718c1726064494c1a98f92ef26862bbed6312efa59bcb63899aacdf2664b59cf7d34aa5acabbec99b2d8e3934b1894e135022662aa4c99707925522d32c2f734c964ae8ec94dcac5358a41df992b34aa13acb7e5629933613acb14899902f64ce4c9589a32c020f8cc8b592b89d658a44cc9339325605ecbbe8463077e59bc7a197bd2ff2265cb3d91012c8a094c4cd911931b213acb3d83bf2df963664d1881b115625542bc947b207a428493e8f9b31b2268c40d88ab0af2255481e911920f6132cb459726b1b3448c1c898d91346206c455947b064e580490397ad220d6366c6c85b332ae3b548b25123a9520b1ab45c5790b66655c4bc93b71e1e459422886452d16448ab3dc4eb2c5226640bd80d501a66a02c8fc093098a085c9204f43ac522664275817b03d63d0c06a9a809e873d0c4cb81e9293658a44cc966f09d605ec23191012c8a647cb189762b23f266c4cc817b134625542bc881b115654e47a0903d2a3e45942d99214b157084c21e90849e87266c0f581e92c5226640bd84eb019e3d0c90399a32b2a62acc8f562988c613acb14844f2c5259ec9d0818f2bea0a9c8c8567b82f606442319629321a538cb3d9753223a268c275881b1156590c7b491d913362554a3d876b0af240f4c8f94e1283a58bc76d901304d6265c2d9938d24013b6e9158edb0b665a5c9c697f69db73b6c75997069ed3118cb1494dc9d673a347598f68aefb13ac266826d09025df2b3dc3a708c658a427580c52c86113aba9c4632c5213acd2a97532c86113aba9c4eb2c52118c22783a70eca0efcba9899701364efc8a1826b34aa59ecb839469223a268c40d84632c524e8411b897f0b7e581cd0094e11f0e58bc77c8e8d34ba17a42978f9b0c424174c018f811f2260647ab93ad250a4e0ac01c2f7052e0b1aba9d6c7133558a61f283e72bea58a4b179207223a268cba994e1300657e484884eb2232206c1f1899b13462554c89874f0ec251a44d18579207a44a49b1509187ca58a4b1794e109d644744d183e72bea5d4c90398032bf24464a34881b22024244809959922565fec4cd559981ea59144d19461228649747cd90a10af2266a895d10101ea59144d1912b22025a5c2bc899aa2573e0c8958f9b24ba450c4cd89551e5a5664340867d2095424688e89a3133615e427583e507ce57d4b14962f29c24244a4d911d1346206c4cd8955300651a4880964527165d4c81e8f411f065a5eb2280f5226714c485055f9a8d213acafc91332202266cb2280f12d2d531e1519086b00744744d197532c5258bc27588ab1036118cc01920707ca5384a63959105b2441ac01c5b3300657cc9e6899aac4f531c16c9590b00751ec4cd5629a23a268c45583e709d60f94afa9629287a3f84b218ef92ea644744d1881b07c64b34231899b2e52645c7fa91012c8a0b0c97b8031214158a677c9753223a268c27583e507ce57d440d846328d258a4a4d8a0103d6266ca708955207a600cb138ef92c8a03ac8508f412bfd589e84a91332c4e4d8ab14d4691df25d4c88e89a310360f6c23183bf2c52097c13680ef213e16ccae7861113361dac4aa972928f64f3481e93dd0a5e3e6c1d291650dd25aac1638f910c8a18fc7a794a9206e45f42628f49220a3a42b13d1d908a1427eb14826901de5d4c12f901328d23be488e89a309d60f941f395f51036118c19393a11fc2427c88c90a11f3649741d2914328c23be484f90a10a62268c4cd962712aa51ec860903d2f7e096c7c18fd12b32440434398b8ac5344744d184eb07ca0f9cafa881b07c658a4075922b12fe644c4cd562987ca0f9cafa97532c522d4ca348ef9223a268c275881b07c637f41ed8db3259a2ca4cd890a10a6214bc2d9969d0bd243e4b088c4327ea42449ec94e329c2374c7bb903d12aa266a7bbcbb11a3e268c8b294471b463ddc66692f1205a698c5e2957725fe408c90492e3306e4784c2c94f121e21e2451485fb182e466459e98a5202a245466b949d204261b4bae94491a524d34b308d431ab2401c98b931b27d93dde900904b121a244c7c385b31df2268c2fb899b2cee2554b94863f1efe49f47a8917d11463ddc7d95611934625fcb085285a07a248c9425629a8d23be406e86170b66) (q (ReplayFast.packedGroup 6 0x51a43b185e4b1bf3944726817735014d1e809877b248167ae74999eaa9832f5c5ec96ff29825452bc9d89118025082d12ccd5344946968a191a4ad5f5abcaeb56e9932e09c4b744ee9933a40dcc8f94a8a29b0c4c8a655878c4215cc2f156e3adc64a827dfc1f329c15506971983528ee33844d0911b34ea4b72937d26f2a823efc4d254f3934a268c25c83a129e5444e77c8e7d2226428287ed4772dba62928edd4690742453a810ccd7204155064d2926f2a82476c4cf996b031243f4b2389a12b0e65ac93791db133e06247748ee32112550487e826903da449c4cd94b92c8a591c493893d2b2e268c45585792f25561e3f08ee31dd2561cacb89a2af275e4ccab51dba4de25fc2df899b0dc6476c4d283e332d65802aa0d26f133a55042df897f0dda4d1c4d08ee31dce3ba4cb88ff5133a4224aa098df0b7e25fc7f9883526c24d644d183132e6a53dc376992912d623643e1996b134a0f8c77c88351ef24d847fa84631f8e688c92c951f31ee4634482953720021cc43b1929ea68f476c4cd5541a4de65ac4cf8189134a0f8cb005929933a3b8c774908924de2364cb583ef08fe64a49b09541133e06242265929933a49bcc94926f08fe0fbc4d08ee31dce3ba4cb88ff5211265ac7c5934708fe0fbccb5818908994d1e4cf85bf12fe637c7f9883526b2131c18994f7268e39f4c7d844cb253268c4d2846313363b8c773992933b268a60c4899ea4df49bc9f5899aa4df268448a8ee724de265c2a29a44a4df49bc4ce826b03da68a426498a31ea63d441f7996b13423e2c8ae893312d25ad4c5f809b2b0210ac21495e32d36403cad290e1118256c4ce3984f1d9a3adc76b94e12c8145769379a29133a132413581ed3146268404d92411f164574af18f5107de656c8d9842b303a61a43e18915251e450c87f8eb727ca3b2485f96c52d6245dc46c88f91ece3c34b7192bd1fea65ac7718ee9134a3fb480783c31f6a12c48a090c3043a629c95a822126564b3ac0ec8d932d63e2c87088b906e2613c25094e1303949bec518f531ea23fd4d1483ef1342245446c87c332d63e2c4b5864f11f23d9c937899b0db626947f68463086a5cb49b084a1093a61bc4d1894f2a3e266c36d864f134224544b588f92a8625ec4bc98e913361b6c4d0891521c222e445a8f75133609ac04d99932a22591421599c125593dd67ba96452c9e45a4a7098eb018e49227bac99b13424ab49dd93ff0a7a3dd481f58e9a17e3c34c7485792301492680990809fdb26942318feca4df2684cb588d934520fbcc51896b0c9e128c7c581f329c26072b96cff508c65cb2c0ecff50f862694231981cb14726847718ee71dd265c2d14da29314649bc9249212b45326847718ee71dd265c2909cf8b13421f0c46c8915217226740f6996b2426664c4d284632c8a3d4c7fa899d03da09ac46c87c33452026c26595970ca249044d188ed219a22ac49a89251346266ccf9938b0af25534a9b90e4a4273d4c4d087c311b226944d0891521722674ad9996b2b2e25fc4d1921307866022c51d3eb133542e64b590b8a4df268448a8ee7132e1514d22524987c6269274fc3b12a1d67be25c99eeae8b0c54ba24ea19d423a7c92454ffa6b20e8444f541f933e02eca0f522ba5b260d4ae5984ca4a3074c9285081933e42044fd922ab157038c06f82cca14f13348075993933e4a4c0c7964ea2d345a4cc98998af675ecc8fa89a0aba34094d318bb2ae970aac26783c92e9556365e2958c9f93517cc1a57a7b1865e9c7e48ceaa9fb4b64a3b57ada9d23df2d1eda3d09de1394bd689a31036644c4cd56b3932e026c73457adb47a139411c823309be13842779a552f5a265c7f597130792026c02495d72d6653f414d8463347a27ec11c97ad132e026c1199a551fd601244cd83e72ed641acaeb84df09c216fc3b191bd08ee0b8416c9a1f2ba260547c0843b304153f6aca94fd062a4b0c92f8ebf13363be42df876331e6429c231829b1e6e0494c3a82fb315652a2853c5bf1f020a8cb829785274a4d6485385e4b1573e9426298aab0eb118cbc4957526b261d2853cf9b30055ace371899aaf5b5eb42428781347a112c22291d92d661734272823913f613bcd2a829b214e1b8c4cd50a7a14e17347c4899b29fe266409d926f239a1944b6d98a32111429eaca8f8701320c54961899b00f2682c3b196ed29ae19e446c882f214e6754bc2950b2ab55eb6d1e84ef2f5a20c441785cd2c72266c3b194d6af5b5accd1e84e5047208cc2779a552f5a4b34903951b01320c54b1c92c332764e0c03c91b32482556c751833934395eb6d1e89fb2379542e19c9162a9173df4cb4d20732d15aceb59899ab007118cc0156b3ad6668f43719a552916173411689fb09de1d8c3c096c70eba266423293730536519ca8595692f5a620c83595c105a240dc966809327065a02b59da3d0dc617342778831105e1d8ca6b5a3db4aa266cd1e949b03d228040f581ed34fe268cb1895952e265b1cb598998ab9b3e6cceb95cd28fd5c4e4cb804f1fd568f6d1e92cd2e264f4cbbe89a31036266cd2a897f3226132c4aa9945031e06440bd823131c2266425886e32abe483cb638997340a026c84591d92bae660c77b94dd1d6e512aca2da3d259a5802d02c76134aa265c1e4809b04d65b149168e692bae656c92091431d26) (ReplayFast.packedGroup 6 0x16fcd0e556793460a4c9b8835524cd5f7e6d1930329e25dcc87897df2acd56e640d95b8b43b269478d93eb134a6874d1e89a1241e13ac4bf9925241e4fac4d29a1d347a2684d2f89a309d6118c3b1897f0dc62664a7a87e1334220c4a6b54f5934225fc37184eb0ec653d4a75882f29ad483e4d28f1b241e268ccb58ea2a41f483c76293eaac13120c8534ec5934a0624b00526b88c212f41da928ca83301f41c19418a41f4fac4d29a1d347a2684d2f84eb2b2e483c13495b3335625fc371926b1d8a43749c8526b934a483cd1089989d8b2694b6d8ff32f0a118c14d980f23a65b04762520f8dc6483c93593eb08fe269423194dcb3770a6c4cc846527d668f43718189337549ae4d28f1b134a68749f595970dc669fc4cb809b12fe68f44d082692b6613ac11c84e109be118c935960908f24e9c14d93910c7a540446d92450ca2407c8fc91712d3e1314a3a96c124594e9e9f589a508c66874acb86e334fe1d8c4cb809b12fe68f44d082692b665e14b6d8ff326b25434a9a93a70706603cae68e8d1d1e58e47d183630376082a935d3eb134a13ac23184df09c208b46d99a1d2b2e1b8cd3f8dfd21f6265c04d897f347a268413489991766654ca16926b08f26684418882f199a39e414d8bff313a62cc9d584bb24a5627659f9995205a406c96292ff28424c0c6048dd327d613ac6af82391a421d8c5948ce1134a56cc6d18d35203a52d4b2094f12ee643c4988939b23c662740df95df22e23a4cab3526ba7d6269423194dca8eb18f414d965b0ec61b8ca3a926b075626bc77c8211253d4e46418897f2a8e4e42b04d3eb134a118ca6e53a7934a0a6ccb259a192fe2694bc28ff326b24604cd059bba6ea64dcb4692672aaa0eac7cd99bb249968762df897f343a1d844ce86e3274d51d6b2d876128ea58249335673b2d613bc4ce950112d61d84371877d2ce619cc84490b531324d6c2c5870321d93b1603e80e91f023b14ac253918b7e1b8c418882f21124e4435386732b15653e6708da3134643ec69a8d2129e243c498895df134a4ad4ca78cd51a8246846758d57259e612c8d755679b462694ba698392acd3fa64cb8fe9012e6572d0eda1d134a2664a2993eab43b26644d2990927d6137c270822d343a25fc4cc85bf134a119473789a3133a1b8c0c494a505364dd44d091811e5e297c3f19a7d2f0a55a49335a7d9346269414d899910624224d3e910f2aaa499c929843f1f360eacc774f2f93460a6c3b1897f0dc6478c33b867922824d647975a1d934a4fac27593889cdf39bc751c6e334fd39be4d2996b27114dae4cc8f8126d639bab1cc997012204749015931a7ce64c2ae9d2cf234146be8d795d2aa173334a194fc99f9251dac03d5c7300d4d16ae395c9268960268c49476b01f4d84a7393552a1d69c644089a3053626841d094e734e2603cbc29633111a4182909da7531494606b2d831506225bd4bc2946929154926c4798ebb32661f2956d11b33ea3b64a6459c19fd2265ac83d907206d493e1df96fc9cdf39bc927599396aa189c5a953578f7a5d0aca7d64b256a43c4ca75399982e33844d08d351f8e60d466a939919d651246a09356a423265c04d83c3242153f6b6494fc9eeb265c02381231f4563a65aa8b53311e189cc19522d932e41ac023922ca08f411cd01554381260e0caad572d8c1e15cc79b593793426624c9b551da0c240fc870951ca78350749e04effacb63bfac31ccd719d6618acfacc2d33ea30aa72fce611cbe5d32967ceeb1dda5eca995cef31dea5eca72cce571cb25d3295acccd309d3e764d18d2121f63e72c53c4c3095d430e39f863f22f945064bf908911314fbe4b493ee9f47265c13895b31f453ed6a0e814f272d3fb67cd924ea24b4494cbd51979b665eccb6891969ecf5ea469459b9979a66e2b58cdc3348260e41fe97349f8f305c7e34ec987c65802ce3cb3d2036265ca5e977b332a624ca18942d13322ec481499c6a01f403ca3b50ff8d4e1d8c2df86e312fe1a7c3ae4f2f9e5e268ac0ed0e111825092797d0c91e5e499ab20d43123e663e2cb6d96d1f0150c6c1b94309daf41ac9334eb7b09651228eac4bb24b140163f39004acbf597c8ea5431982e307c8079732af4f5d24b6e997ab24f672cc93569b982e5a6c4ce584f99aa613aad3cc17133a3334bb995a72f4e50c4cbd8cd49f8f60dc7e34f07b06e4492784cf091e0d675e01d99d69d9b403cbbc584faeba5e9ab4dcbff27c25a6ace3cc17183e2674c7c97332dba403e5ff9834ad3765ecb6e9748ab0313ac9c4515da1c20f0cad24f5387424da2916c35706be48b2b04d3612c1151461f19450a917269414d93732915559e98f98c32acd628eba4989aaf3f20c44b5908920ba5e7a802c7ef19f23384c624e8787da5ce2ae9d5fd2ba53c1e78385ecaa9b2674049954d1d0e4aa2a90d521253d47f68fe8dd320093cbe77c93612f0a48c47979088b3b3310cd2a8c40b1f72cfc80d8bff1812307c4cd899726865de4800d88f30f953b67708ee329d9463640d894eb497266c5ff86db1812692ac7bcc2d0df2266ad11d11b1db25ff4ba65699ad3243e431297b8a38347d4c6155679a82559c8e04fc7983e65eaca7cd412626355caef95fd329d3de688d886d1cd55abe4cb899d011e5abac94c29b059964ee966993aaaab499caaa926b1df2))) (q (ReplayFast.packedGroup 6 0x3c964cb809b04d24574ad29813283a3c92c9cc99d2ce73a8ca809a1d07c6557c96693eb031225fca8d9391261a2682aafc9a52abe4facd0e8ea32ce64cf49e556738472139427792cd133a59cca80951b132e4224cce9938aabf269475196c72abd3b5e14d935910ee39cc9bf8ed6aabf4fac751955f346e2674d0e83e70b7e1b8c96684e534fe111c11e823909de265c04d829b21ea596c77f96f52e8a4dfc9c1980f26b25e548859a5f33d660647fb97891f763e0287acea32abe4facd1b899d09de1b8cd0e92cd09ca0a6c4cb85bf34fe08e487a90e1274a3a8caaf90dd27214e969bf93832ad25cd49d298191ce63e0287acea32abe4facd1b899d047a687414d844721ea3a8caaf9a37133a265c04d93eb343a08e427284ef259a3afcb9390dd272168de9f584e509de687496695012722546aaafd3eb047a3a8c4d0955f2d8e6112aafd55f13393a8e7518999343a4fac0c49a3704a2653ca9d9a871d363fe480683f923763ae4a98594fb4422662d1bc6e312fe4fac4cc85bf346e2674ca789a5347a46044d0594f934a68dc4ce93eb13323a8c14d9a1d07ca56cc23582690dc669fc4bf8189329e39c486884513296120cc5b824b049a3e94d2a935910ee4dfc9335a5593324facad98189329e68dc4ce826921f62ecc751902716524094c499a55343a0f942359a3d08a262dc125824d0906652c6e98e710b7e1b8c87f8ccd19c20a6c1f3902d258a4bfc3b19a7f1a4237f46d98d352e5a671ca389a3727d616fc3b1899d34aa68f4371994f21a226843f0897f1f0e535aa38cf7d339a00cca3897d71abe3b2c09e991f2fbd62dead989990312089ca0e99ff006662dab96c48308d60a6cb9689a103124ed473888c107ca026cd2f9207283a4b0c92f911330e63be47cd8fa530ea3b2cb1984c5331249d2868d3eb13323a8cd1b899d34aa16fc3719a1d259a43fcd1e89a111824344ad9876334fe25fc0c490a526b2229c457925126e658f490390d71f0e242cd2294d6a14b268446093b7214a228cc9e9a71339a3e6c8899206b29f4fac4cc85bf0dc668749668ea321fe695487d8bb3346e26748138b29204a624cd1e8ccd134256cc2358269205a4b1497f9a7f12fe37f4a16818909d608b411c84df1abe3ab496a8dd3329e5dec04d9a5f240e1e04d0589151f0e551ccdd594fa606338460b8d211b6634d4a1898372fbe653c60f97fd1d9969564d2899927d668dc4ce9a55132e43fc3b186e31d4669fc4bf85bf343a56cc9b59251132e68741f3899927d656ccd2f974526d63d4c6af818907ca68dc4ce941d30e639c460b8bb3165240949038bff1812307c9618ef924be3e1c813902d258a4bfcc498ccd08d6695467089a12c1209a487f87630dc63a8cd3f8d21259a41944bf8dfd0b7e43ec6d98d350bca17a47878ff31f363dd4c3e882f243a63e49cd875d0f061a8ca0389a1132e026ccc0937512a639eaa03c89b1ba61f8caa397df280e071cb7b58fbb32663ea928c18907ca2674d2f941d30e60f9cba28f531ce2481c92f92c30536268404d960904d24b349ac88a7115e3c94928887732964dfccdf52519df20a6c23589a1133a026c92893612d3e5a3419f92a312ca65e4cc4873b1ee6435a792d0e110e63c9475f8942a6d768dc60b8bb3165240944ce9a1d07ca4fac4cc89972b66697ca0e920717fe302460f83e72e8a4b0c77c925f08d63334d2a8ce12c1209a48139893205a4b1497f87630dc63a8cd3f8d211bfa16fc87d8db3031234d4275822d09be357c75692d51ba661d49b5830306025684c7c97deb4ab6954c225a378ec61b8c7519a1d259a25fc2df951b106220bca6b9a1d1d4625fc4d283e714324facad986e312d668dc9669437330e254c9b0951b21fe1d8c8329a7f133216fc0c4899704e2654c7f48f530536697c73889a11efa658c04b8e7d30e655fc92f8ef933ae58249ba92510fc621dc9da9967220e5e7c1d58339332e1314aae59d78dc66874966897f12d650dc4cb93eb1d4626941f39a37133256ccd2f8f7d031269fccc393611cfa55fc77c925f32a62ecc594902504e22ffc6049027258a50847a98d5f1fd233844d0829b1432546c4188da323e640b497f87631a4237f42df90fb1a6a305460f98f92602675c3719a1d259a25fc4b59437132e4fac75189a507ce68dc4cc95b334be3df40c49a7f330e4d8473e957f1df2654c13880971fd226847a98a192a361d8c2df8a5f10e63c942f28f9b243a3cbacebcccd29e25dcc87893112bbe675caa38877276a3cdc6e996fb0c9a57b4787919727ce3c7c94d59d793421b8cd0e92cd12fe25aca1b93eb1d4626941f39a37133256ccd2f8f7d031269fccc393611cfa55fc77c9963053628644a990ff0ec616fc44d906126b2229c933943f243a675c78b900b0ef652fa928c89b20c24d649d29267287e3e041c0837d1f4a665c1859250a6eb26844cb90e114be21cc79295e10bca17a489e8f9b024e3e64485921d135e1314c9b4e7d844e39f49ba9268b2a74fac4cb8271343a3a8c4bf89a507ce2864ad986e312d668dc9669437330e4d843b19a7f133216fc0c4822d32a64dd414d9a5f24d2499caaa8f7d1df201e4a348f9b1e1e4dac9258f932a3e3ef2751da1d07c62692cd0cf2520d540fe4d0927514be40faa7ad25f1ef9697e02699fea41f116c23c8454b43b) (q (ReplayFast.packedGroup 6 0x630cc278e5f2656609c7e35125903625544a3962326716136c05984d224969c660b8b29204a2cf4bbd902934e13d267a4917ca2eb0f24c0c9174af175e2c82f5649933e59242d996a2b2633bcc36d9930a43b61948864f75a8ee479cc52536b9b865a641fd84012429602e892920923ce2eccc054ecd8dc61d8c2d890cb29ad513e4ce85890e624a72c46c99d0db625acc46944eab6f05ecadb4fc59a6a43ec7e25845ac9216ccc2255b7a2d256dacddd291231961365aa8b532b961884c2659318c9e1e24c985a71983e619a86bd0a52bf9629e25998a6a15715b4855563d9f3651facf0d34d33c1429687d920ab31367d48d64f95a2223e54bdc5865a2ca240cc32563387ca5802c32d86522c95e7e770979ea07740ec1d0839eb0e72cfc96c511387b65582d14d99b12fe68a4986599b89de666a8cfc0d52bea481c8cf57df890a062488357d7a5623e0a970d2e525c2347c87d9016a4cf370c6e2918b307210fc08f92669fef406c6048b29183e5d24c1199f51fed5c161519704a7af65ac9eb5471a35a52d2b89c0cb2e25586640a9618a5ff4c7497f5251a4a257f2ce3c463052e0bdc165512d96aa2d4c8d686292259695617e9a549e4326743c4864f214614e479050b9a1723dfa7aec2fd2da2183cd0f56e5adca5a147ae52918b7a4a42869c58721a55cb6b5c905c9ccf399caba522f932e0124091922ea52316e482e50b98f8a42e2cf1c09b33c557c6b5c905d2be13f5683d8fd4b0571b2cc15522baa2a48aa7aec7bf1eba4a42933c121135d58de5e29636b16f2ca4c5b548d978a2ca44cc8bb325c652327a3cf471f0548ae594922ab4ab00e4c94522b932e2cf4915537b96524deaa96d52d249d46eea1591baa81f397cc54548db06a5234a0758b7932e2cf4a5e9a52b29733844d098592ee64ad4c61974933ea5322b1bc99917624824b1b50d191ba37128c0cf8729c154c6b4c8b54b0c7618c6944eb9922a193c8515461922a51828ddd7cd2a293cd64cb826b019e3cd2c74cb3f132e2ca49fe92fd1a7a34a4c3198e925a53a6eb2489e32bb2297cac4594fa78e551a9d2d88f25a5503e594940f30695f4e6e597d29ea70c3c2758f52a45752f496e540fa81e4b649158ef323594aae4b392aa9cb736a472d4f179e2e17b28dcd64d23713eee66692dc9fef46b496c59eb8f864174c07c91521714d26aea997d28564d249a550f58c9e24542a28789214568de4b689150f8e193c82e88f8a25b18ac8964ed78b1e4a72ba0cd3d2e81574697895d0afd7579cbf5572b904e5caa792c82712da588a831c96d20c54e46abb94daa0c720544a455258e6a5492be9d5652fa546364aa86db12d64632aa6c07b2a1d461e17e91869d174bb4d3b4e859d0a3a2caa6587199ee33e4407987120c65eca7e4d6c91f915ec612797b0ab9b520cb28528d896a4a32ca3c45d328d3f662e38fd8b027517c911580ba96a5d22831d06330153eb67d69024b20f084cc8350b1982e624c8589a2ea94f520ca535251b0664ff29bfd93b133e13949bf92a713494dfec9d8189133d62d6c5a9202b0171cbcc0550c981b6038c864554193460a6c1d89540acc7598c40294d4b2776874c9d881326fe25fcc89537fb2764dfcd0e8813257d4dfe4d283e31e353bfe38c92a2b2a312e4ca853838b1a5c8ac9dda1d104e268c4bf89a50dc65e1414d83b13276118ca9a807d29ed557e23191d2a3734c9c8dc4fad9f5a488a87fd01b1f5a46d2ab7d20727115d06ba0956eb0af4bb481556a5a6465594bcdd0c51b654c866d3956ea1df3334a7851b9a176372c8dc92eca5cb4b946aa90eea02f354c80b5351a6a23722b26d64d2641396eb268dbcaacb5594990556faaca36f2a8ecd431ab14c566a09314a5fb35046ac502da05a4bf297cd2f925f94bfe81692fea5eb4bd497f53279bfa4c9a977cdfd25dd4bb66fe92eca82f505ca8e5937aab664daacfd59f1efd392e725956eac4358844ce4ea38fc23a8a908ce4f2421430e861899aad375a6c4cd593b87c664eace1c5b9338539867308e5aaff35fe44cf4eb381b63aca770cee12f35682e3c09a0ab183031cc605a459dce6912a47c3db291d49ae26f926ab23f647c4ce51c3899a470aa8bd517133952d681494b4ab8b45a4ae25a578dd2695aa74ce4b29d13b9677296a4a05340948144f619e1a3d847c158c9a17a63228dad1b530ad403e807986cb27343c49895695ad2a34a2c94c4733251500ea0189a09d4722e43e08800aa8340dca54807d24d93a1e74389a4a55b33844d08b3f255a5502b39da75203955164559544ad33676c30f9698b43b68749c09672a2ff49d47af917eace759cc4d186e3343a69fc1f189a4ace72694d0e8a192ce64fac751933d240e540614d959a9d473a8c4ce95012ce668741f192cd12fe661ca8d90891f0a481c03d8e9eace73a8cb6386e3343a0f8cd3f96730b7e4b34832897f27d664e4d1e89a121fe0f9c50c95b32abe3a8c3b08189132e026c14d93832cb63bfc50994372dea5d149bf895312ca4d64928981322164ed4af9950d2f124384ae697e70c42189c89e8f830d9e18fc3359296a7074fac7519939347a26849c190dd27214e0eaaf93eb343a64e44bf89971ea60a6c04d96730b7e1b8c1f19a7f347a268413483e5143256cc966937f27063fcc7928ed71d5e053492b8ea9247d) (ReplayFast.packedGroup 6 0x44e4aea522b9a6a635c91598d2af775eec78a86b0a0173bb4bdd8f569e2f2ffc97f589396524bc4ae8989330b25cc466694f0af3b5eecbce56ddadba51da789cb292ba2305c4ce93e12e92608c76c91e534a53c2678492751e263c5ad26c9a111726932b89c26b2e254a6e2de962caa431cc49f387bd2f69491e4cc84732da260e42b987310072072c92396452a41631667089a116524bc481292c5284252d4c2c9a75318940a667089a116524bc481292c521de4c2cc2c9a75205148ee6709449199a50ca9b2cce124863cba743c5b31156655c7d085fd113d3c2e4cf8f0b1d0d597eb2f947e9f5f493c06a8faf26c9641e4ce9037029a641c91d5901b20250ca8cbc6113462687a9ecc3a12be560ee96993a530753d767ae9838a6cb680418984e7249e4d94afa53539b664d4c86297d2a8bf305c75b945f1e5d60264d0982d30c633e49959808b393512498894332b8e5724ad09748ac9f06840cb964ea273612c69e50d3932e183c86956eb9f3617aa7b3d0211ecd68061f58329340164862d99920a3c34784b7597a29ef333844d08d1f1346635cc698d4928563de49a5522ba8565f34915934aadf734d4aea997d1a92352cbe6934b10d25b247dd54ef832a0674b27521393422ca4c3192133059646e4d188ab0af2207493e903d323559663b5863f0d0a59647c1591b8ed615e436c99750c7e1cbc3885975915616e4cba991aa69307c40f99a02b1cb63947789348b0c73384c31566d8a8a59b4cad86b0a4c31cf44819260b39f4594c3299ceb0836104c3d94ef310947ee616987b23f65e9416358e59a3e268caea98e5269333849a489a0a2ff26843de917ea2cf45948b385e920265beca36941caf8b40f4be24fed933211cc455857932ae48547f687692a3e1b1489c92609fdb22accab947f2c8a3fb27efd19914523f7ad11cce113422ca4d1199c9223547f6975942734ee371c8fe5a0f9cbe4cacd075a39b4724f6280ad01d21fe3f1c80a8c43343a2f12b8fcf8d2e3d57b689993dcadf7404c3c093d8a5631dac9584f2f999a5ea2aaecccd2ae5665e87d91e0afaf268c2bc89550b6622ac81e97d6b2cf4f9c7c186430e555f5e3b58ff12fad626e666989ab1830ca496059eb9cf657f296dd88925a6335c96d59319dd664c2d18c53134613b9e7718ee733d53eb69788fad2ba166e6ac6999533714bbe6e692eea54b373495251bf9b9a46fa908cdcb25dd392e6e592a4a62b36a46db53539b4e4d4abaeccd72eb94c9e6e99326a5d7374c97558f1b1e24c52bd1d7a3262943c68789314a62363c49885449af464c42989d8f126254786bd19312a05340a48f05837b06e4782bd4d7a9289155cebd48d2ab097612c695580ba59a113a982d305301545d68ba899cb2ef65dc4cc5871b0e2266ace3d9c72ae5616ec2d899eac9316fcb244e9bb3363a6a858d0b1133939467288e4ab0ab07a4c2a4e4d9c9a4842ce1c6e9338545aeccd916a9ca7394cc605305a1fe4c12cebd30121dd39f6c2c9a6121dd3a1e4d296f308e63a1c7be585b849a616acb1d86d33c161365ff8b29176640946048999309a266a751c76b233614f4a328f0f0c7a3a8cc564f159e223c52cd4d7bf22f945ee5eb8bd92dfe45eac47c9a516aa572cc4785d53351517ea2f98a4aaff06440c795032e8a5074abf94e09fd32674135809b2a065c94af14ff18db61cbc7f855a796522ec481292f13126616466697731332630cb3995a6b4473384c529a231f753f764d185791fba5f848285287a97a2ca49434e63a9c2523a831c9550db6418ab5ad8ad2c5959aeb359282b1d7267459492f1312663acc4790fea94307aca5051b5aa8e4232c75cc1716524bc4c499a2f31d646d2b54da7b2d523e0ac1dd8eb28ed68c629c9a30ac5b14bc9e651ff8d761afc8ff58499046612287fd0ff2ba151a6a3489a5133a133c275846307b658b4a57845729c24e840f5983b084e5ad2a34da33133213ac40d83c3134a266c23183db2c5a5d5c2bc86db0ed652bc22b94e121ca4e8404b841508260dc2a12d41d21015cbeb9794252dea5d14a348e630585697e0659a5eb0d758b423183db08fa13ac22c818f2ec56726ce4986ab2a761ecc42987d052a1844d0f5287999a4b728f7c47f03120f6c22653c1a782267285ec5730e62162485e91ef0c3e4a1a849d9ed21253dceb3b98acb37766ec7f952539db25d2291ec20f24794ade594902518122cf4bbd980a9d2b4444c1c84cd1d29544604d9511256e1074210833724a561fe59f948d178a2ecc4cc8b2930fe664c7ba5979abce67ac7bf568d94025c4ca0e8f8b315957ae9489986ae275c4c4cb4faf862607cc7d795eb054e4dc2cdfcfd32f69494e19a9252b0ff2ecc59f8b29178a52349d2987eadef5a147c1549188ca0f6ca484e7b9a6a43ec9fe51dfa026098c7d291dea6eb2ca44cb8b3d297a4b627cecd351f396606865905d27dd4d0e9a194232029470e24091c2b2e7026c2679972a003305c5948bb3204a302460f899d13325d24c338ff7203a3bbc8005249965240946048c1f31f25ccc92492d8b1f72cfc60b8b2925c62ffcc1a899d31f662228dccdd32371517e72f932b28bd68c630882ff34615b564b486db0c9e1644b6a98cb0e5e399285cd05d2171501e2bc97d8a74b2cfc4cb99cb27496136594984ca73715cc31085e8ad47)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x634c8c9931f264e40ac9768e4b1b465dd28b3c17b0af222acade95590b664cfc6af8ccd296236cc4d2936b1a6a347c6d19694a60b05ec4cb95bd2cfa666c4cd895508d64c140bd95bd2cfa666c4cd895508d6602ccc3967d333605ec4cb899b133a16ccbaf9167077e0b8c16d92dea2cf265c4cd899d2b7a59f4ccd846b02f6602cc8b96e1112223042d988ab0a8a24544aa8579298a1ef44d298e307ce57d48b391012c8a3d0479f949b31fd4c16455881b12f625e42d990e729625d7c3f187e1301636ccb55998720be267483d930505ce0b8c16d87ed2e765cfcaba809900666a044d2573b922a25542bc947b207a5cec7cd99cf0bd54c165ff89972b7a65bc6218ccd13362f144aa967d333611ac455980b330e267460b98b70b66439c3f087e32d5652645d9844f12f225ec6af8545122a15e498297ef26d62692982cbff316e265ca5e8b3d13362ca45e2937b260a4bc498e90ff28426164d3094f11156357cade8d351a3e533495a8bb321e23dd4cdd5499933615e4a4c57ef96524bc45ff931d167a265ca5e90ff28426164d3094f113364dec9829a2531a643ec67094332b7a34d47ba9365344639ecaae95fd1a7a464caea931f30f24912aadd2ed1cf6556acddcd1f30c634f4a8e95fd23266394adcd87926464c9c81599a9a5da4a946d19426a5bf56f4235980b322e5e3c18783a12e1a0cf4165578f903622ac2bc947b05965e3c1cc92dea99b266c4aa85790ed659dc85085310a5e19fc34394cd233266a2b4acce12ee650cc95a97a32bbe4c7c993902b25da392cbba96952bf947de4cd89550af21ba441185ad1e825f12b3ec99b27d62454b3e899b2b7a25542bc846b02f647dc455881b2b723fccb6d99bb0b7216f4b23929129361b9c4ce981720b6407caa3809b04d61f0cbf7907b22ba39a490199df134a5b149208e931f023b0cb22846b13363e6c0cd85e32b0e189c7c18ed508464722c70d8e125d947ded1d881b2db559f64cd95bd2b72265ac72cd1f30c634f4c7255b992aa206cadc96db2a471f8c3f096aaa48b4c9cc2bce4b30ad4e269039600a3772ffc8dd899aa6a34c54977902b237f4bb48df8da326a153b64bf85bf1fe653b4844563d8c2258f2c92cccd1ece51dc621897f324956f64cd95bd343a267c4d284e507c64e22aded96b133656f49229523134a0f8c231967d23ee4d849aa907b142a131ccdf943b05363cc4b6194f3098e285483d89a508c60f8c0f981f12d22663ca4d899b0ed643d4d3d899724b2548494f8ef924d2689c1ad97952c1553ce4d09a011f7e58029aad5bd248a59f48fb9361134a266ca9181f3331e07b4a4d846307c6193c9aa831305363cc4b618925125a2554495892729e668049a48faf2466398cad288f51e42438422089972f2a53e29aac99b12aa268aa90c64f2a4149664d2998f29360f8cb0092591f7d66fe4d2846307c6266ca919691331e526c327876b134622ac2bc97bb24b23efcb005259933615e44d284630c9e0a4492c96cf25021cc4cdf54f3a1ba269423183e3134249bcc5694f326aa65928fbd49b13361dac8fb89a508c60f8ca9181f32d22663c327929328760c4c25c8f312b5a25aca9c8ef90ada49a41c19537331a68047df8e63301623d2949c64f13361dac4d188ab0af2206cbdd93dcb31b2684af3998cacfb269423183e32b7a266c92295230c9e1dacb3e907b0996131c9499a01331e5a44b339361125e474c8e696071256547c202945b11ea42cc79089092026265c785919b2829599e4d2846307c64a4cb48899b2a46663c2638a1520f6193c3b59667287612e414d8f312d8656b436d8ef90af215cc8c79269344e1cbc1ab835b1f1a0bf47c197b50f7a39b4843567d934a118c1f195bd13364914a91864f0ed645344d188ab0af2206c4aa903d331e5a44bdd93e72cf950569f38f831f4315cc94f56679336548ccc7864f0ed6268cc8d88ab0af25eecad6863d2cce5d947d095a3207a49f47aa9659315a5054cbb566793361dac4d185792b5a18f445584c720f6599ca2d96691e9e5ad4c004fa191562064b5a8fa09e9f268c40c8f4f2b4564b64cd89a30af21b6c40d93dca527131c23183e31336193c3b589a12bce4a4c497895523a64734cc6992d1346547c88a856d33864ae44848f8328164a7a949c9a12bce2454327899b0ed64a4ca1d95ad0ada6632a05c71328154a4e4cd876b1346646c2bc95ad0c7a3e847bf95a31eaa1f0cb335245933649149f5555babfa6386bba8e4aa4a74ad4929994aa48b2674265899b2b7a1dac0f689a507c6118c8a689a3115615e44aa881b24fa47e4d009a3d089e663cbb08191031e5384922848108ee63848228099132e12d4aad826b2526617c7589240a3f3268c455899b0af226740f684cb12aa206c81e927d0ed6268448a95e7248a265c04d826b2482430ccba998ca48b268c45585b32f8a5a447ef53a78ed6501c1a095f2a49714c4925598da4de6632762d14333fd479ec2f9768a91b305c5ff8b3f291a2ca4ae893e1176626645e2899b2ef2479cc7d56fbb44669d488d51bbabaa46ecb7d4ea19d423ff297ad2f51f7b3eb4abb59b9b37255dab4ad3fd25fa35246a5942b1a7a21b4b4a524b8c2217b281ad5d5306a40d2aaacf0732f53c56c2e92dca06b51dc81a58d39a6a43ec91d91f52621639668f98e4a273) (ReplayFast.packedGroup 6 0x348469a89a321f639f4c8e8c1727c22f147a98d5f04d611ac3f196e12d560f9c1f294972bc65074019946d26e655d49ac97e7276e62ec74a8a6512f24d447bf90dd17664b8cc339835273250ccc0495fd1a7a3eac7944e959182151448a846b2cfa268cade899b27d626744d296e107ca68cc1f39497283a00ccaba97e72bc609aca3685b326e64d649db98bb075667fc07f979502f6506cd2287e318862ca49788bff263a6454ae8942130b2348469a90fb1cfa647460b93e12f4236cc5e28e712dea5ac474a90dd17664b8cc1a8da3348d64ceadf94c521ce1ef44579359231250fcba492b5286639ecafe8fab2b72575469e982d259e468498f93271b465566c70902ab39b392c9765351a7b615b42fa85e8b46724544cb8545348a23042d9899b27d62694b3e89a3346625fc3b186e33416535c76f96b0b4673334ade8915132e68e459492f117fe4c7459e94bd21fe50844608ce113364fac4d28c17133a59f44d190fb1a4234d46219a3326a239f4c2c942d23de579c3f18ee1323a5dcc6d98bb32b7e3f4cbbd937534e267349cc94331abe439cafe88af1f563a5a9a8c915132e1514d2288c113364fac4d2899d2cfa268c9a88915132e1514d2295bd13365aacd1988c10b664fac4d2817b133a59f44d1846b2ab2602c1f383e520ca64cc6af96bb17661dac86e8f7f21125ac4d2b93db0ada25ec4bc88790bca573cc3a867f28fa17ccbf38f7b28e54d46adf94c51fa667346af90e72d764d645d9937321ba3dfc7c392072dc13a5eadc9809304968e64b28f9eb39b6734d1c56bbb46650b46668ce116524bc45ff931d167a265ca5e90ff2842310cc2c97732cfa348469a89a321f639f4c8e8c1727c2266c4d2899d2ef64dd4d389399286657f47d596bb1e5164cece69932b46733346708b2925e22ffc98e8b3d132e52f487f942118866164bb9967d1a4234d44d190fb1cfa647460b93e1133626944ce8bc5316e4decc1196a3286639ecd19897b12f2602469e8fc51f563ca2d19d67d1346310c6668ce116524bc45ff931d167a265ca5e90ff28426164bb98d21178a4decb518e7b182e4f84c5b98231a6a43ec73e991d118216cc48a95bd13364fac4d2829b133a11acd198f852bce1f8c7708bb32b7e3f4c7ba9863344634f47e2934b1f56405cd1c8d5f233a3e7445788a726b2396ca1f93051b863714c5891a1120a3a5cbdb5a33acfa268c6668ce116524bc45ff931d167a265ca5e90ff28426164bb98d21178a4decb518e7b1a6a43ec73e991d13362674ade93eb134a305c9f098b73466357cafe8fab304624542a29a45118216cca588db32d6243745d98f751b46618cd1197751f3a6784b529350af375e6c9824f29ab7a4fac4d190fb3466357caea95b9296236cad1cce7102f611ac18783a131c65e24bc0941d06160c2404c80d320d268e2b58d6e107ca11ac7bf90891f0e55a49b99780b46756f49f589a308d60c3c1d096e1346659e4b588db31b46691ac9ad20706226592a9cd32326a15aee69e9863341e60b280ed01d281f618cc16940f28ed691e6708d211346608c95a8e7b26364c7c993902b25da392cbba8fc530c651dccfa8ed92992626a982d64d248959f64cd89552cfa666c982896b0db6269440d897f32825b844cf516788d605ec40d980b128d4c16982967d3336266c4ce9167134a25fc9f5909582f65bccb5b9a8107ca031ccd15167933a4c14b3e999b133625548b3996f1156267c4d289152dc242541f383e52cee525caf1949b283a5264cff888f110a62b48a19a46a12b56f4b3e999b260a26748b3996f134a425448a899f04d605ec4bc897b0136266c4aa857908d65b84c0583e707ca525caf1949b33165074832907b2f2a00cccff946d2d76450ca9c92a3326a41ac794888f326e0cc49b94f29915615e478799571e523d343de9a83207d42568b388ab133615e440d895524fa40f44d2967d33364c14cb797a1133a2454c8a90950ed6579ca32949b126e5aacb2487c32b9e3c3c76a909ca8cb266c3b58915115615e49ee949928ca14f4447888524e542568b3996f134a59f4ccd93051abe368c6218b2925e22ffc98e8bb3204a5084c2c8e7d182e4f8440d899b12aa22ac2bc903d1a3e5e844ce899f04d605ec235975f2dc2602c1f383e52bc6525cb0d9095283664bccc596452f2a00cc83d8f4125464e2cb5d9225265164564cf9a5f2ab2267c1f383e52bc666f2bd0d4b1133d3a86a0e9496a2cf266c9f58915260a0f0c4ce809b2b7a59f4ccd899b12aa15e4235817b04d668ec7a980cf1036602c45593e5128e49f483d99171122221c84a9061251e5914a329166a65336cc59495d1178a267404d95bd12aa15e42358d3517665aec9718ed3326a0784c33953f03ca4ad4c8e93fd2652577cafe8ea12eea5e84b5296d12489459e7e98f4122914c16b3e930512fe267a982d5bd13364c14b3e999b02f62554235980b330d4c1659492f117fe4bfc98e8b3d132e52f487f942113364c14d0e8c4330b256f4b3e999b267e675c670942d02f625542bc9167260a2674134899b343a05ec4cb967d333625542bc846b2ab264544d2929507ce57d4c9988ab28d64fd401994672142526c0d993f72d75459e6af88ab12f625e42d98ccd21ce52c4bb995590fc61f846d996ab29322eccbbd9015273257f44d2936b22ce)) (q (ReplayFast.packedGroup 6 0x4076d2f901cab932ffc60b93e119c226744cd986728665722c3cda33133659f44d195bd33364fac275817b122a269414d846b132e16cc4608545348a5434c3c8c430ec61b8c11682390466535c7568f8710625e14ab48ec51ce641ac8d35879ab7a266cb3e89a33466666c4d293eb09d6265c2d988c1122a1514d22950d17662ffc60b8b29167a52f487f93e125e24c74a108ccd1abe137c270899d21f6348469a8e7d24a6647473d95fd1f5661e4c848997297a2cf46708c17133a2ffc4cd8b2925b269c49a259099a7a5754cd499091b6561e6b3e89a31a4226745ff8c1716522cf44cb94bd21fe4f84978931d284233349298e7b1a6a43ec73e991d3466266cade999b27d613ac6af95fd1f5626945e298b726f6608cc3c967d134634844ce8bff182e2ca459e8997297a43fc9f092f1263a508466692531cf634d487d8e7d323a68cc4cd95bd33364fac2758d5f2bfa3eacc2c89a5118216cc26f84e105361dac86e95e7211246c46d195690ada5a8c73997a0b0f32ecc7ba987930c6688c6d98f9d33c243148dc587997fe2ca487f93e13046268c69092f1263a50849298e7b1a6a43ec73e991d2bfa3eac4cd95bd1eea618cd118f9d33c24c54c3c92a526464bb4975550d88d64374af3908923625aacab48f872db64dcca86920734194d16a199344b35361e49919327335242ea9a2d82d268a618a8dcce5b23715e8692591a0a5d74bac85d5883a63e5dd49939882aa5754ac835581d837a578cc0e5883b39a42ea929d85924a55a8e670977317fe305c9f0899d21f6266c69a96a330ce39eca1995fd2aca4c9c85d92ed1c964c84aea8d3d2b9360b4ae395c926565684a07501daa064f02d3acc17133a2ca4c1695c72b924cacd3a95a120395bee5e28b3f1766338460b899d17fe266cc3f96faaa73396ca9c5a3393364fac4d2899d2cfa268cd19975f05c60b6cc415a33933a56f44cd93eb346609acb3e89a31ea6026c48a89a502f65e844bf9a1d0dc656cc2df8e9521ba4f0c33595e721121e0c7f996db115e229c9ac89512d62431c9b98f8b11b21f84a0e99d522ba656cc994e95ab7a266cb3e89a327d62694d198f532f42682c59f8ccd16524bc45ff92ff263a6874ae8942126062f14a588db31abe338460b899d21f6348469a8bb3291a492495a964b286643c473d96ed1d29620ebaf848102f66524b1898df347a39c414d846b31065e24d40941d2e8a0eac04c97bd20d226bac99d3e50d615ac6af3899b21ba42247bf8f8733663b1274ad5fd1a7a3a52b76cc17133a2ffc4cd8b2930c660b472f8e59265669d4c13988525ad682e2df86e312fe2454460854534161e04d2296ed0cf25ac2bd0c99b27d659f44d19a331ea6357c4ce826b013624544d2829b02f611ac62199152f4236ccc99935121ba579c844980921c23c7cb239291110a5924c56961b22024f940f487c32f0a67540d0819d207e580492b973f1d8655d47578ebb22ee0ac4b10932f1ff93c7eb3e89a3133a266c9f589a534663d4cbd08d5f188664546d9993326a2602448a817b1e3e3e2c46c87c32c9e5fcca4d8931292e23b41f3953cafe756f4b3e89a3133a266c9f589a534663d4cbd08d5f188664546d9993326a26024b27887512f23c7c3e188d9117e43843b5891521ba5fcc59f8ccd013611ac83292c9019600cccff97372aea56c49f293bd100e203c9cd913d1f0651fc33f9198a593579cade899b21ba422446c92c91f161dacb3e8d211a6a268c87d8b2925e22ffc98e9a33133a4fac4d299152ba250846218e7d323a305c9f097a11b663d4c6af8ce1122a05ec23599a3283a031caf1939729de481cbb58651239a652c8758e7b280a57f478994c91f5660c4adc564facfa56f44cd93eb134668cc7a98d5f188626744d299152f4236ccc9993512bce437484498091e3e23649648f8b117e438459f8d211a6a43ec59492f117fe4c74ae894211cfa647460b93e1199a09ac04d8ce1122a0a6c7f99727115e4d6483d93732e7e5074b27995b2d8a5614867994b1d7a5b2473d985d1b465d24afe9a532bbe50cc74b4f1f917e22d4af3899b21ba42243b593eb134a05ecb3e89a31efe5aac7c393db0ada66cc762897910ea42ac2f486870cfe1a0c78f927f24624a7c2cb933b12a23d3499893330f2658acce992bb20965b2c3f887eb25cd3b167f9978526b2522ac04d5e7133643748448915322a5fccad298092c8e5924c5681e903d63e2c3e18f7d1d8a4a3ac04d5e713364374844876b122a6454bf9829b02f611aca7f937330123e2c46c87c3259264bca0e9279018e578cb27939729de481cbb58efb0ca247348d190eb11da24c4a025809933643747bf8f87240e5b82bf9c26b08d61f8c3f08a5f2dc25aac1f383e5292e578ca0e803333fe51b49b9957522864d64bf398ad1efe42249ed856d21563c3c2f4867f1e3e5fca9a8cd211a6a268c87d8b2925e22ffc98e95d1284239f4c8e9859182e26744cd95bd291a61fc95a98631cf634f47e28e95abaa4ede7d595b8b26759f46908d35134643ec59492f117fe4c74d19899d2b7a266c9f589a5322a5744a108c431cfa6474c2c8c1727c25e846d98ccd1ea6357c6708915053611ac4609a39326624542a29a45347223042d98ccd19c2310c59492f117fe4c74d19899d13364fac4d299152ba25084c2c97732cfa) (q (ReplayFast.packedGroup 6 0x16cc46094932f6e4e1cc3c89970f1256f4b3e899b0db64a2c46085b32f6e56ac48a8545348a524c6668b2925e22ffc97f931d167a52f487f94212606368c4d28ce1134643ec6908d352ab2138427584df1abe54345d994b5260e6474aef95bb11b64174a99919d223e24a42ee85d926ad56ee4cd987923e62ca49788bff263a2cf44cb94bd21fe50845d994b531f25dccade99310f1223042d997b721f256ac30a86132b763e9c955928b2cfa268c4d2829b1b461b6c4b590fb1a4211ac69a998720ca5a844a991cf345a5fc47cc98c31cf657f4ab2932721764bb47259775264236ccaea84cf07b6451469e91d3305a1074a198375311241ac7d28bc5049a4b52aacd8792b7a266c4cb99310f1259f494588c10b665edc87c89150a8a691459492f117fe4c7459e94bd21fe50846d189a5199a268c87d8d211a6a5564c3c89970f1256f4b3e896b13361b6c94595b70b6656ac46092ab0a8a26943278915134611ac1d0980b2f1252c4cc397e7221a254cc3255599abe682c62194b12a1a39f46d98bb3323a52d4aef92532ab14e1e9c387bd223e40fc82e8f6b11f1556698f8e7b264e57f4aac5879b0f259f44d19299134a58c4ade9a33333626744cd93eb09d65bac86e95e725b24224ad290e11182265cb89809b04d65074c9a88d92e4e3f8c83d901f25de5cfc920964705ca3a92b75d8792cfa268c4cd9a3333364fac0bd9299134a0a6c4ce846b2dd6026c13596f307925c0481185b32c8e679c7f583e7240e0b9416e97451ca60de419c82caa0472674b3e89a330f25bacba58db3133656f4d19999b27d65bcc6908d3521f6333459492f117fe4bfc4d29a3d1886408c98e8bb3204a5084c2c94f1323a305c9f084eb1abe05ec14d846b178a4b8cc33984f1cf657f47d599a92baa34f47b3987f22ea4b3446c88db237a64d416d8f23233945d64ce967d13462694c3c96312de650741e4809b347a310cd1984df09c24a64ade999b182e2ffc4cd92ef1d7e45d4b9384c52e0a6214a3b983517ae2f64b7f9515298245ec0ef83ab02365342b80d6312de650741e4826b013656f4b809a6f090a014c7da83e7240e3afcaf1972724be5c14cb652efacb65bd4b93935920f65e24169973eadd759f46908d35134643ec6668b2925e22ffc97f899d134a61e44cd95bd3466666c9f59a3d1886408c98e8bb3204a5084c2c94f1323a305c9f084eb1abe4a6423589972ef64dd42d99867256a39ecafe8fab251236cccd495d51a7a3d9ca3b987b32a66104c3e9575145e4d6430896ea9f6b0c4418a8fb52e893f8eade915d1fc560ee59f8bff13362ca4c1d58a39b863714221890712121104a6496c931454c5698a932325de46fc85d5879b466266cb3e89a32b7a666c9f584df09c205ec4d2899d08d661e41359a75188655f4371822d04726424d19899b2cfa268cade999b27d608e42df86e3343a2674135809b09d624544d290dd2bce4b649e1866b228242243c188af114e4d64b6d915d26e625449f29935218e1ac446c99d532b5642675699091b66133c1ed91c50856107c8e996db2cb654ac9595909999a2ca49788bff25fe4c744cd9a7518866874ae8942126062f14c848b3f30f268ccb3e89a32b7a666c9f584eb1abe338460b899d21f6348469a8bb3291a4924b259433256a6474b7694d6b4eb642459f899d133659f44d195bd3466666c9f5987904d6026c66684eb1abe137c2708915134a0a6c60b90fb1a4211ac59492f117fe4c7469a9a751b663fa426790c530aa40745e295d128424f8473e985924a6647473d95fd1f56400486e95e725b242246d1914522ba5a8cb9793e52e7e40bc2dc9417054a65c47b1985ca003268c690899d16524bc45ff931d2ba2508460b93e124a639ec69a90fb1cfa6474afe8fab167e266cade900130fe5becc318f9d33c246e2d3ad909167e26744cd967d134656f4d19999b27d661e41358ccd09d6357c26f84e1134a348459492f117fe4c74d3a920921ba579cc7590891b465724d2f92d92b4a64d47c588d92af65c9c80f814f3039572669a90fb16524bc45ff92ff30b2675cc8e95df182e2674ade8bc52ba24f849298e7b2bfa66a4bba95d5264634f499395c9217640bc9768b532b96499c7255a75999a2ca49788bff25fe408cc848b3f30f268cc4cd967d134656f4ccd93eb09d6357c26f84e119c2305c4ce90fb1a424c7469a8bb320024094814943328424f84c8e9a7524a6535ac9ad08913460a6c23598ad2d563dfc7f997851f0e4d64c9a8ec4a5b343743f08a5f315a5432a6bcd3d214a3f14aea8fab33516426c3c9a33133659f44d1999b122a269414d846b0b661514d22990918861d8c37194d71062469c9ed5909933659f44d1899d34662694c3c8bff182e2ca4ade999b27d613ac2d988c1122a1514d22950d176640949f092f1263a50846668d5f09be138487d8d211a6a616473e9253323a39ecafe8fab321236cc8628da32d464b8c80e8bc4b21359f44d18d21133a2ffc60b8b292b7a266cd19999b134a4fac27585b3118224542a29a452a1a2ecc81293e125e24c74a108ccd24a639ec69a90fb1cfa64746af95fd1f563384cd495d51a7a6424ade8e59259e468498f932721764bb47258da32ee96426c1694332e9230ac61697fd0e825b4498f932721764bb47258da32ee9469e2b685f51e6d) (ReplayFast.packedGroup 6 0x2f1494099a09dbf3054c488edf20ba583caf38c431766616481299d727c26474ba495df256a50cc73d95fd314636cca8191452cb60c547625145ab7a269414d8da321f611ac69a90c5228a23a4ab2911f264e438485d97512e9a4bb2c51cda3134a268c87d8d212b7a34d4c51574dae9a392cc1697409dbf26944d18f871dbe20c47628e4f32696686135899b0db65074cd090812c8a4db49518f7d1df2394ac62cd211a6a268c87d8b2925e24c7481294211cfa6474aef95bd318a52d473d8b532b9657f49339882b0b7368c4d28ce1134643ec69095bd1a6a494cc2d59a1818e026c0bd95e3272e5dac0fe906b326d615646d90890a8620c4aa3965b04d6026c4d2829b122a11aca8184cf30aa451447499372bc6668488f52b3933659f44d193eb322a137c27097b71ea6357cade987912d61b6c6d189a5122a333467091f321f6348459492f117fe4bfc98e8d35330e5c9cb50969f106220bcbf58bb3204a508498195f71b66632c95985b30b7e2cfc621902930b26474aef96732b7a266c2359879322a59f44b586db13464faccc39727106220bc95997b71ea6357c6d18d211a6a43ec6668b2925e22ffc97f931d2fd62ecc8129421260616fc62185b3167e40a4c8e95df19c26164bb9888b10fe591c27084df2d422694b4f95f7301e3f4c6d9895320ca45ec14d809b20d26204a40803326e667fcaba83ab2286418418592fb350559ce60a8ff7256a50cc73d95fd2ce666a28bdc78b20cd4ace4cd967d13465edc9f5991509c2137cade987912d61b6ccc396a1134a5a7cb938831105e5facafb8db316524bc45ff931d17664094a108f531abe368c6668ce123e643ec6908d352c1e310cc2c8e7d323a577c95997b72cfa268c4cd93eb1ea6357c6d18d211a6a43ec59492f117fe4c74ade987912d61b6cb938831105e5fac5d990252842583c6218e7d323a577c6668ce130b25dcc4d296a1330e645426f84e1053611ac04d917b02f6269423583db23a61064b81517b9b66603c7e9906931025204d2f9373178a0eac971917b2aaa3c1c95a985aa56730549f09749256a39ecafe98a2abef269414d846b07b64514afb91d30836107421792b306fa41ac7d280392ae209348b6585b9cf657f4c51d77533524c8caea93271a7a42ecc5199cca9030f9c1f295e304d6026c0bd9481283a497cc2d95dd318639ecafe977526464c9c85d92ed1c9660e48888e6d2e316206c3c95bd301e3f4c327896b221a2454c658db316524bc45ff931d17664094a1098592ee626944cd86db2cfa268cb4f96a127d63d4c6af817b0536368c87d8d2108d634d48e996c12e72620494090e3304e578ca6498c31cf657f4bba99a9264657549938d3d217660b497694331c9655549718bc534be491ca0e94f4b22b266c9f5817b2082333459492f117fe4bfc4cd931d322a62449818c152cfa268cc3c89a52f6e56f44b593eb02f64aac59f8f531abe368c48a8ce123e643ec690846b1a6a661cb938831105e5fac5d9902527c263e4983991d2bbe59242df8c432e924ad4a198e7b2bfa503ab24d7b72cfa268c4cd93eb1ea6357c6d18d211a6a43ec6668b2925e22ffc97f931d322a62449819879182a56f44b586db02f65c9c418882f2fd62ecc81293e1260e6474aef91f331f2661c4d292ab167e2454670846b2c1e310cba492b5286639ecafe940eb0af56e4bba95d5264634f499398a330ad503ec088db3319656e4b39d5d51a7a60b4b39940eb0230f6cc088454b22b2694b3e89a313364fac73895bd30f225ac36d817b2f6e0a6c235809b322a16fcb2392912c92506cb5081fb33665d7ca58941d301e00cc7e99069341564564cd93eb02f641044cd967d134661e44d297b72b7a25ac36d93eb25562cfc7a98d5f1b46333467090fb1a422ca49788bff263a34d4b9396a12d3e20c441797eb17664094a10960f18866454ad58f391cfa61645e290e1323a4b8ca8895df309a36ccc0792b528661fa473d990a9e73266cb3e98792f6e2ca49788bff263a56f44b586db13464facb938831105e5fac5d9902528422694b4f96a125562cfc7a98d5f1b46333467090fb1a4234d462199152b5639f4c2c8bc526b26474971889b2bbe6134a5892b5286636ccc078e7b0fca642ad05d73f079a3b2ab07c7632c1d642eafe8cf9321656e2ad5c9a3134a0a6c23593732e6a54d4750c3e707ca3a82955d3eb1ea60a6c48a95bd0db625ac2358789255616cc46094932b5656f49f5817b3416410495599310db625accc396a12d3e254c3c4864f0a8a2454c8a86ad04d616cc0bd846b2962113cc65910d1e720f9c1f298651f06525caf18f11283a51b4b2f55aba16e52fc2fa95ab0e021c0c79b55aba0be236c82e9547233a22bc8ca57b793364facade97b733362ca49788bff263a2cf44cb94bd21fe5084c3c87890a8a368c4d28915199a33844cd86db2cfa268c87d8d2108d634d40bd85b3348a56ac4bf89790c26310c73e991d256e25e448a9a3933360e84448980b2f1256fc83293b8a56f357caef92b73336410295bcb2925e22ffc98e8b3d132e52f487f942130b25dccc3c87890b6656acade891534725a64309899b2926368c36d967d134643ec6908d3520ca5facbf88bb331864adc73d94332bfa60b469e95d5270f4c8498257b7b0f2265c3c485450c9e24544cd86db12d6)))) (q (q (ReplayFast.packedGroup 6 0x5ff4afe87412eea5a4cb529244a7871b8c2df93c32db63aac3c1895312a25fc4c4d524ba03234844cd95bd30f2266486e95e7122a2ffc5948bb1204a305c9f0899d2cfa43ec978931d28421dac69a85b32d8e15146219a451cfa3dfcb55991d134a368c7c39a570ada118c14d8ccd2496494c87c8e7b26365c54b3e95bd30f2266448a8545348a269414d84631336579c86e8f7f0ada5aacd1c85b321121dac1d094fd30ea57cc457887b10fa51bcadf96db12a24ee2b8acd5f2bfa5594993902b333627ecc2d8db307b65c54229502b934a0a6c2318da32b7a40ac9768e4b2eea36cca8183db29c21134b8ac41921c940664cd95bd30f2266486e95e721122674b3e8955134a118c80c8997013609acb8a999b1d365b6ca4d86e92a8e416c8ae907b2d665c24b9f98cd3032490474995091f015c56c3c89992cfa266c3b595e7134a118c14d9715259a236494896ab242e4e9c9385715933a61e44cc899b0ed659f42bc88ab2b7a579c4d28463053653f480c899704d6026ccb78c431abe368c4aa90dd2112482466692ad03125c540c489970196031c9c45715ae2a586c0f5998b33e65b6ccd9907b33463a74bca804d221606fc92e923f1f365f442f18f930c4e5d0a956cb2925e22ffc98e987917624094a10985919c25dcc73e8c17133a43ec4cd95bd1a6a2f14b1b92e3307663ec9cc9243255a634cafe931b2aba34f4aea95b926425e6a80cd5e7134a266c4aa8579122a1dac2d988c10a8a655c9589875348a5f9c80c54fd87423d4caf990a1132d65d6455899b252258b4cba5989965243f4cc49476acfb266cade89a312aa15e4c3c89991156206caf3927d207a65d4cc395bd133661e44cc876b134659dcaf3967d132e2674135809b115625542bc881b207a53f4ccd84eb09be27ec74d94fb309225347f9949b2a8e41eccef98192482457475898b921865acc9f2970904ba09647ab8e93265a46dc3108f2d025a3b7410e54fdab7a61e44cc89a3133615e44558955103649f481e876b2cee579cb3e8997133a34d459492f117fe4bfc98e8bb1204a508459f8c172492675c68f8ccd27c2645c621925321e23fdc6d189a5241253f469a8b2925e22ffc97f931d17624094a10899d167e266c4cb8c172492675c68f93e11886494c8788ff7133248244d185790ed63cd406794692e0e36cc9098d492a0e60ca909d3fd2636484c72692953379484e68f899d16524bc45ff931d17624094a108c1727c2494c69a93fd19c250cc59f95bd178a58dcc1d9213255a34f49a58f79329153f66af94fd1a6a2ca49788bff25fe4c745d890252842267459f899b132e305c92499d71a3e4f8492990f12bbe268c67095bd23de43145e29637307663a4c7295fd270d53f66d996953376370c6e28909088246b4a7e5975933625542bc876b11b24174b558f4132e9652680b95b8aa0f21b4805567d934622ac48a854523ee69147bf52b3a9364f72c3cc99b27d661e44cd95bd256659f44d189a502f6245432795072de60f247a99949259a4ce446c88db252246f4944999b05d20b8c16d89a3134a0a6c2359299059664d49ac87e321ce226cb7a98290fe6433492d980d066e495409e9820b2930f2432795bd0db625ac235998726c26524ccd84e109be5c9cb508831105e5facafb980f221a3f4cd34929924b56526ade998726c20f24b79864f134a58c40bd86db12d611aca488e71301e44347e9845131be6524d4082e909025d14af191df012e0de408683831f4a047c92d5507933626940bd89970b662304a4985450f12541c944921d259a4ce482e91bd333613ac8ce82db22121774c3a525b934a0a6cc06925b3426495ad34c09134d148768bd864f122a25accc389530c2a184c897921c9f5b348469a89a321f64bc498e8fad284239f4c8e95df30b22cfc9719555256a39ecafe977533524c8caea93271a7a42ecc3192ed274a4b4cc768e4aa5674accccd897f133e05ec82097b72cfa268cade92b312fe267c7a98d5f02f6666c4bc897b1886368c4d298790c9e33344cd91f312d643ec690846b16524bc45ff92ff263a34d4cc39361302236cc773980f221a3f4cd2f89a5133e39c40bd829b08d6026c834831114263b7c1f38ea12bc6525c019941b03ea07ecbaf973f079a3b2c21f9084a0d3026c4d2899f1ce205ec14d846b20d264541f383e51d42578ca4b8033283607ecd05975eb4bf3054c48985933ae6474aef985727c240945d990dd2fd662b47a98d5f02f626946d18bff133656f45948f870ada66cc76f948b240e4d64d2f936b2ba24c7c9f093272e92556c8154eff93364f6c2b68efeb0af338487d95bd1a6a5d2495a8e7b2bfa615aaadd2b52ab564564cf817b1dbf58044d252b3af6e368c4d28915199a33844cd98790db647ccb3e89a321f6348459492f117fe4bfc98e8d3527d63d4c6af92b311b24a4446d8edf256659f44cd89a327d64a4496697b71ea6269414d846b322a4d8449497391fe64d649b9974532c96456ade92b311b659f4c3c899b0db6268c9f5929111b24b348bd991509be1384bdb8f531abe269414d8da3122a333487d8d2108d62ca49788bff263a34d4b6d965b10624224b0795471f0a579c2a18c4317664094a108e7d323a577cc2a8db330b6631459f99311182439ca6295bf115e4d647e987bd232a50fcc5d8f0725c6) (q (ReplayFast.packedGroup 6 0x68a4d364ff7b0f22664af695e71336437446085b30ed63fdc7a989a508c60a6c873999b2362469cce150e7b0f2627c4d28c1717fe2ca4873951d2c6d439e59492f117fe4c74c3c8bb1204a5084ade89991336627caf696c718866164d308ff71ea63334a788d3521f6439c690991d1abe368caef89a50536118c4ce974b1b66305c9f085b30ed6608c95a8e7b2bfa56e4bba95d5264634f4993992534ee5ff49768f5d1c953fdec3c8999313e57b4af3899b21ba422446085b31fee2694231945f333655a48d897890dd2670c16d82d305ae3e9ca6e973f259a45aaa2fd89f134a517ca8e8bc4a8bf627cade9879133257b47fb89a5251236cc69a90fb16522ec481292f117fe4c744cd96c718866984a109859241252f459e90152c9647d46669a252622357c6d195df182e26742d9876b25a64084a2f8e7b2bfa56e4aea8d3d1ece557469092870af261ecc3a4ff7b13e57b4275924f01aa034c4d2963121a957b669a9879133256f44d188ab199a2ca49788bff263a2ec48129421133615e440d895524fa40f4cba991718866164cc38c17313e4a6c4d292892bda2cfc7fb9a2525fe4c0ca7891f51a3e613cc78899d132e09ac04d83c91b461dac48a92091d3656f44cd89a312aa61e44cc8579103622ac93e903d32ea661c4ce989f134a4a24af6899701360f24b8999170ed63cd406795e5277e457c1728fe12e1a541c98c4e9b9abe577ccc4999b1d36605c4a693e51fd65c243e1907b05ca3b548a48eeb1ead66269448db3331254760c4930cb3132ca4978931d17624094a1098591fee613c4cc95bd1a6a2f14b1b99891ece34f4a8e95fd2b725754cbe97cd26965b2478a55ed9346266c94d881b12aa15e4455903d0ed66484af6863f2d5645f43e18915282151c6ca09600a56757f4afad3212609643623184eb1336268c2bc990d07ce0f94afa88ab25664fd2c4fc99b27d661e44cc95e7313e137c270999b28e2236c46c92cd274a36ccb3e9979132e3d4c6af90191336368cb498d211a6a43ec59492f117fe4c74c3c8bb1204a50847d69a1d188639f4c8e95df30b2269414d8463167e1b6c4b58ce113321dac8448f7f270a15b4b608ccd23e25324bb998c5318667acc51589fa8e23eb40c49040a8e34e9480c899b2b7a61e44b5899928e2666cb938831313d51c69d28db32cfa65e44cb8f531abe40644cd8da32d26348469a90fb16524bc45ff931d30f22ec481294211f5a68746218e7d323a577cc2c89a5167e1b6c8f9896b13321dac48a98cb313e15b466691f128e2615a9d2cfad03122694231847f07b6114a7d6d67d2032266cade9979132e3d4c4d2829b1b46357cb498d2123e643ec59492f117fe4c74c3c8bb1204a50844cc8d35178a482486e95e72c0e4b8c8448c431e0e616473e9555323a4ad4aef8e7b2bfa3eb46d18d3516524bc45ff931d17624094a108e7d323a577c5e292e313324824aaa89a508c62cfc4cb95bd13361b6c8f9896b0ed643141ed9565264e69dc9768e4b2642575469e9863274a4b4ca3b95cb311e58dc83c8c1526c23bfca264fad9b663eb4ccd8ccd30ad65e680c98791332266c87a9493134a65e48f7999b2786579c82e5979933661e44cc90dd32f14e0698f8e7b31c34c9cafe98e134ed627e77397eaa787266cade896b30f22664b93882f2fd55a4eade899b0db661e44cc876b12aa485c4d284630536661caf592cd274e49c2925cd3d2baa492ab6ec99b2dba60ea94dc8ab2535492eadc999b33513a2ec31982d1cbe4cac7e450e78b66266c3b596771156655c87385f53386551ab26d64d2423392c9088e8aa60b56e49828db3218a269280cc99d2cfa61e45d8899b203234849258997167e3d4c6af96933336138426f93c3313e11fc9c0935f29b9627e4ce84cf2b7a5a4cccd90191a4234d4b3e90fb16524bc45ff92ff263a61e45d890252842492c59f899b182e265c92499d7323a3d4c6af809b13324374af3908924122f14b1b98fb256a39ecafe8fab134a118c86283db1b4655949939a7725da392c99095d51a7a618cc1d8c430dc6627cad396daa78736cc9e19a1d188633346d18d211a6a268c87d8b29204a4bc45ff931d34c240a4c8e95df284226944cd98c530b54f0e69a90fb16524bc45ff92ff263a61e45d890252842267459f899b182e265c92499d7323a357cade899921ba579c844920919c22f14b1b98fb256a39ecafe8fab3352575469e986330764f0c62155a7883e474ab49d67d2496265c7a98d5f203234844d2969323de36cc4cd9a1d1886265c59f8da32b4d5a4e80c8d211a6a59f487d8b2925e22ffc97f931d30f22ec48129421133a492c59f899b182e265c92499d7323a3d4c6af95bd13324374af39089241233845e2963731f64ad473d95fd1f565a4c4d2899d2496265cb3e83db255a3be4abf9600a55b56f4b3e90191a4226745ff924b167e266c60b987917622ca4978931d204a50844cb9249133248245e298fb256a39ec69a90fb25fe675cc8e8f531abe57f47d589a5218a368cab2932707b6118c14d90dd2bce42243b58ccd255a310c4bf86e329da40acbc29359062a6592b49cdb32b72575469e98633076310c4bf93c2ab4f34d487d8b2925e22ffc97f931d30f22ec48129421133a266c60b924933ae6474aef93e119c256f466695a730ae39ec6158c2d33ea) (ReplayFast.packedGroup 6 0x5a6cc6a899d32464c0474493431762439c9218eb7245639ec87d8d3531e248243b585b30af25f64666986d1f36612c69e8fc51f562694c9e98751abe61ec97995d51cb64c12915cd35313e338c5948b3d132e52f487f8bff182e4f8497892c5284262dcb9995bd13364dd4b638c43178a4decb4d98d532464c0474489a123ea26749a18bb121ce490c75b98f1241216cc4d18d1f1156206c4aa8579256260b481e8ccd1a7a55e497e922b25ca3eac6d1932126094d0ec4f8ce331aa266c9f59a352686634c80a95bd1336627c4d093eb346a4d0c87d933908d65b1c621876b0b6647d467188ab12aa15e495897d92d3a5264666929930fa19fc87c943328ee5d1cd0889a51d6e4f64a488da31cf6357cbc5931b2bfa24c473050159a424ad473d9015313e26849f5817b249e03540699a81134940566af95fd1f56348487d846b2b7a5b1c621876b0b66627c4d091f519c634d466692992866654cc1694771a7a61b4aea8f9d1cb64c129a1c76b0b66268c455881b12aa15e4bec903d0cfe5d1a9bacb29167a265ca5e90ff17fe305c9f0899d13364fac97892c52842648cc4f89a119c626645d993752e664c047449343343a1214c7e9a6f285a310c80a98d529f6634c99f999b09d6357cb1f8d21256a39ecafe8fab26a56216cd491131b654d4eade93eb09d6357cc4f8ce31a424ad473d95fd333643ecd0e8c4313421214c7e91f51a6a3334a19982d1a7a57544d2963d28ee61b47ce9352ac7b16ccb1e53539b464d4ab1fcd5f21f6627c4d091f519c656f469a881b2c7e5c9c91c9885199a51dca19986d1d6e612c73d8d3d1f8a57547d599a91cc265346e2533fb13e26649a1933f134158f6c3d984130fa667c9ac963ca9f7627c67198d5343a310c4d0899934de4fac4ce8269090a63f40bd846b0b6647d469a89a31a3e22ac40d89550af24ad4c7891bb333613aca5d94fb23d658fcac488b71186526cb5592391dfa6214666940732be17aca3b94331ece1dbc75699db1a7a5f3c97e98d71f5639828ddd89f267e26829a1cb2925e22cf44cb94bd21fe4b145ff94213246305c9f08bb326ea5ccc980989f1d12266c9f58999133a26848fa8ce3178a4d0cc6a91bb21f6634c9c4999b09d6357c4d28da3347a577c6218f7524863adc73d95fd22714d4e9909353262944e66af95bd27d6627c4d091f51a6a4a246d9986d227266a2730cd5f2b7a4facc4f89a123ea34d4c36984b1a7a5754b2699a9264236cc9448da0a7132ca49788b3d132e52f487f92c517fe5084c918c1727c22ecc9ba97332602627c744899d178a4d0c67198d52376634c87d95bd13364fac4cc89a123ea34d49c48d21256a39ec7308d5f2bfa3eac4d29491347a36cc6218f75248660b469e95d52b7139869c491bb13364fac4cc817b08d62674c4f89a1077e0c3c1d08e61249e6a1406a80d3134a0a6cb188e7134aa5c6c903919f283a11dc24091d12ed65ef425d8f8120d6532c74694d0a71356f44cc989f1342266c9f5933916524bc459e8997297a43fc9628bff2842648c60b93e117664dd4b9993011d122f149a18ce331aa46ecc6990fb02f611ac8fa8d35322e310c7ba92431d6e39ec9c48d5f2bfa52bc7d58db32b72575469e986d30954e268dd989f134226644cd93eb02f6493c06a80d3271226928ddd89f19c62ca459e8997297a43fc5ff8c1727c24bc4962942117664dd4b998bc526866354c9193011d1226642d995bd13364fac4d091f51a6a268c68f88ab103625542bc92b5207a63c48dd999b09d64afca5d96db255e47ac6af8c43116e230c37396ab1eea3334c368efd1ece4d2ca039653230617ac69e997d0ede62eccfa99db25fa48ac9798fab1d5146ee69a989f19c62ca459e8997297a43fc5ff8c1727c24bc4962942117664dd4b998bc526866354c9193011d1226848fa8d1f256a63c44d195bd13364fac4cc817b08d64ce4c8b8c431eea490cc168d3d25fa46ec69a989f19c62ca45d9899d167a305c4cb94bd178a4d0c87f8bff27c24bc4962942126ea5ccc68f92b5134247d44cc899b2b7a268c9f59339322e310c7ba9243305a34f497e98d532464c0474498f10af2255440d88ab207a05ec23585b32f1e33348ed987b05ee48acc138fab25c2587497497cf30661844787921528fe59147538f9b22d946ee6af91bb2bfa52bc7d5980c9d53396cb26561dab7a396c98251db88d64544c0d8ff523b560366d995b8ae1b3384c6a923aac5b58b4c8d57479fbe6482b19d63307ce578a8f4c26b0136033c8af91e89fef22ac40d8ff2a8e31b6c4b5895510366264a3859cda64e43e4ce69a76a3635754cd45879abbe4e02c70d31f31c1646e4d18955330e646c82e55edabaa635cafa589f93364facc4f95ed133661e44cc876b2b7a4374af389a508c658c494491b12bda627c4d29631133661e44cc90dd2bce42247fb89972e26026c13597472bda627c4d296311fee265cb89941d04d6026c944829b08c661e44cc95e71336437448a83c91f0e0c540638e5300f241747bf96b31fd61f0c75f82e52a9623b4b86980d2c3a41ac19f8ea924ad5d1ea7090d5240e666c8de974733cd46c64ce8ee7315a3dfc7c3856d29c261d416d91bd1d3a4b34856574785b65d1cbc450e796522cf49ba90fc9fef627cc3c8999133656f486e95e71fee1b6c87a9493134a))) (q (ReplayFast.packedGroup 6 0x64848d6953f30762cfcb8998d730da4d2c80b8e5b269e4ba46af97fd23d1621eade881b2eae15e44558463313e2684a0399571e1e3e6cb4c8f2b058e55947c182fd310e635ac97c99b27d626644ce89a51faa666c5ff89a3313e268487f899d134a68f44cc88ab2b7a206c4cd89550af249f4c97817b08c65b6c3748ec720f61334262894d20b64b3446c929120826434a59992b2006576426f84771dfa3c143d98f6f280e51fc99a93371e9617f479598151ee25f0c3164ec7933656f44d1989f134243fc4ce89a5347a266440d89552db6526cc978d5f1b4634d467191f5165257449788c432e624c2c68f8bc51f7a536cc2c8bb325c6305c9f09867256a43c4aef88ab28f64a246d98579207a026c23196c51d8e57f49fe981b2f9d3b1e87f899d0136305c68f89a3313e26841e491f519c656f469a99a92aca370c6e28ec71212609cb64953f20693f5687f989f13425bccd1e8ea12d6d64be87f989f13425bcc04d95bd019e13acd1d992f1faa4492c86d2cd29b9484698d9565aeea5594908524ba1f634d475b8e7b2bfa3eacc16924aa1ff2ca49788b3d132e52f487f92c5313e26848fa8ce31a6a266c5ff942127d664344d2977b324668740c48c4328e26984c2c89a31a424c2c87d991d33f9648e4cd977b0ed656f4c8689a508c6265ca4986db23e625ac2d993eb16524bc459e94bd21fe4b145ff94213246627c6718bc521ba4824c98864f0f125b1c9bd8f072c82310c9808e892e926354beb98d3249e666c4fd9a6d0a5e19b4ac18f0134e65ae4cee86bf12264b34cc390652d3e50dc4a9947d2cbd67f6ade93eb134a0624a388d211346627c4d09a290ed6368ca4986db12d616cc8fa8ce321ba64c4d36852f199a5dcccfe91132ac2630c6af8db3259a39ecaef969f286e57f4b2f97750c225a94ce6524fb13e338c9278ccd2865493ec4f89a12b7a4fac4d299312fae58c49278d5f251236cc87d876b1b4616cc8fa8d351d6e39ec98d952d12f625e4afe97752b725a94aea93271a7a69dcc1692ed1a42392c958914b32ad54b6ade89a527d6627c4d092891b6664c4beb90fb21ba524c36d896b23ea34d4b0a9a6d1a42560cc16952d1a7a3f146af91b0a49f493c06a80d321a95f5e4d1881b2fad5dee4cd95bd321a368c36d91f312d64fac59492f1167a265ca5e90ff258a2ffca109923313e34d44cc8bb3224a5deca5a89a31a4263e487d93011d126474a479a1d285a310caaa92b51cf64c6cc4484eb1abe57f4ade93eb09d6357cc4f89a1134a68a436d896b224a268c87d8d2102f647d46718d35310a575469e982d199a50cac44c99b27d6627c4d08999291e26940bd930ca91f33344cd95bd321a26949f5989f1342265c4cc948f251236cc6d186db12d644946908d35134643ec59492f1167a52f487f92c517fe5084c9191f3176652d4c7c93011d1264742758d5f2bbe666cc988bc523ea338cbb998c31cf657f4bba99a92d4a57549938d3d34ee60b497694331c966224a1190f8a91f265cc86899b2b7a64c45e293eb0db6627c4d0896b133244946908d35134643ec59492f1167a52f487f92c517fe5084c9191f3176652d4c7c93011d1264744d2963102f6368c8fa8ce32082523cd1a8db3319662ecc4492b51cf64c6cc6f97631abe57f4adc95d51a7a60b46669432b21b269423195bd13364facc8684df09c2666cb8d8d5f132e26749ba969b23ee43ecc4f8ce3134247d45948b3d297a43fc97892c517fe68746219a6126165084c2c8189090a63f43b58c1727c216cc69a8ccd32a65dccce4974928663adc73d95fd1f5647ac14d84632b7a4fac4ce82690ed6627c4d0881b253625542bc97d92db661d4af9949b0dd20cc482d907b2a86641a8f5cd21305a34f4aea9884b21b266c9f5969b0312627c4d08485220e2692b8dd89f1342266c9f58997133a4dd4b4d91f709d6493c06a8189090a034cb8d89a4a3ef266cd0e876b0b664facc4f89a1134622ac40d929b12aa15e4b3b92b123ee26947bf990d345247aab4dcb2925e22cf44cb94bd21fe4b145ff94213246305c9f098b72e664c04c4f8e8913364dd4b638c43178a4decb4d8ce331aa43749a1999b27d613acd2898d321f6357c3b5899d0b6626848fa8d35199a50cc75b8e7b2bfa3eac87e90fb1336627c4d095bd1156206c94d89550af25b6c4d286e908c60a6c89c905d23f651da87ecd21305a34f4aea89a508c6396c7ce986d21fa51dc5d8929932a569464cd876b0b66268c455881b253625542bc91f734a1396eade93eb313e268472d9315251236ca9a1d89f19c62ca459e8997297a43fc5ff8c1727c24bc49629421316e5ccc4cd93752d8e310c5e2937b2d366354c9193011d1226744d091f51a6a4d0c5d890e724863adcc78922b21f639ec9798d21305a34f47e28fab260a627c4d091f519c62ca459e8997297a43fc5ff8c1727c24bc49629421316e5cccade899b26ea5b1c6218bc526f65a6cc6a899d32464c0474493431762439c9218eb7245639ec69a98f125e63484c168fc51f5634f487d92090ed616cc9f58ccd30da4d2c80b92e508c659e4c3599531b664ba4a9c53059abe5754982986d1f394c16ade8e5b26094b966d095f4a5e7627c4d091f519c62ca459e8997297a43fc5ff8c1727c24bc49629421316e5cccade899b26ea5b1c6218bc526f6) (q (ReplayFast.packedGroup 6 0x672cc4f89a121fe64bc4cf95d92b7a368c7a98d5f21f634d436d896b224a348467191f518862ca45e28fbd2ba22ffcd30930b323a577ca10985931521dac90489a51faa138426f94db2aaa627c4d092891b6643fcc978f531abe2f148fa8ce32b7a2ca466692992ee6630c73d95fd2aca370c6e2918b23422424c5989070a6240bc59f90df34623aface5cc1527c25d24a6dd89f134243fcc9795bd1ea6357c4d292891b6647d467198d524963334a1958a9b13e268487f992f133e5764ade8da3134a1b6c8f9896b1ea6357c6218b29178a3ef4ae890fb23ea338c69a8999176644949718bff1a425084d30985926166474aef98a9313e268487f992f133e5764ade8da31ea6357c87d8d350db625ac4cc91251a42338c8fa8c4316522f147de95d117fe6984985991d2bbe5084c2c8bb325c62694ba58db329b65554ce5942323425594afe93fd31863334bb954db933e2664c4f89a121fe64bcaec95bd2e9636cc7a98d5f21f634d436d896b224a348467191f518862ca45e28fbd2ba22ffcd30930b323a5084c2c98d524963334a1958a9982a4f84ba498d5256a39ecafe92891b66492cab292431b863714a3b8441120e62a2aecc99b325e43ec69a989f19c626848fa8c4316525744978973126165764690991d21fe2674ba58db3178a3ef4a6d9859133e3d4c6af95bd2f4a4824738999b23862ec49718fc731aa492c66694329ce364bcc4f89a121fe2674ba58db31b46267c7a98d5f19c657646908c43165257445e28fbd29b66164bd292091ce22ec49718fc7256a39ecafe977521f634d48fa92f12e624c2cc8e95df134a0a6c231876b182e56f46669433305a34f4aea8e5b284e3e74be9986d1b863714221890712124794c528b3f0b6645947ae9a1f1cae68c48d04e71934a305c4ce90ff18862ca4ae88bff27c239c4ba499f51e262cfcc97989f13424a64b1e4e71933e64bc87d8d35313e338c4d091f518862ca4ae892f12e624c2caec8d21323a43fc7a98d5f133a5d2c6d98bc51f7a536cc2c95bd31aa492c6669432a387267c4ce90ff313e2684b79992f134a58c4a0e829b02f611ac13591c31d4239c4a4b97bd08b204ecbb58ee927e20eac16557a5978a2ca44cf992f21f634d4c4f8ce3134247d462195d125e25cc498595d91a4264747de94db30b25e945e28b2917664b8c4cc8c1718865744c338bff27c15e96c6a992f2b7a43fcc4f89a1133a5d2c6d98f531abe47d46718ccd2866492a75fd3592f1157664cd989f134264bc4cf88ab133a15e4aec876b25364264ccd89a52c623afc87f989f134207aca0e94e12e26013cbd295929d7f4604c4f8ce3134247d46218b292ba24bc4b98930b178a3ef4a6d98592bb2482475f8bb125c63f1cc6a992f31a643fc4cf8f531abe368caef95bd10362694bab84632132666c4aa88ab133a5d2c6d9826b182e2ffcb1b99030ed615e44aa90ff133a026cc97989f13420f2483d8931319a5cfc92092a12be60a8cbe890a1245e178ac81d78b21f6338c69a8ccd28663adc73d95fd2b725594aea8dc31b8a34f42209902a30341048c0905cb207612cb649902a133627c4d090ff079264bc94d876b0af256f44aa881b11562674135809b2db6526c374905b20f66334b9f96c50546269423197571ce65e24af98f8105a2428484c85e29d7f267c94d899d1d7e666c7ea89a49d7f43fc4cf989f13425bccade8955325e206c4ce809b2db6526c374905b134a3afcbab9968abb343fcc97899f1ea656f44d28999133a627c4d0881b2eae3f54ccd895501365bccb18941d32d23afc4a692912bb222acb6d86e920b652cc77e947f0bfa33346d18bc516522ecc9718ce323ea310cae892f12e624c2c7de94db30b2305c6af90fb17fe692cc3398d531a6577ca198eb730fe39ecafe91389d7f64bcc4f89a121fe0f2483d8ebf319a6952cb4c9a5062a0ccccb49744b25f64bcc229a1d133561164cf98452c5a266ac22c99f133a61144cf899b2b7a627c4d0992f3232268c40d90ff04e226741e48053090a48dcb79941d31fa48e4cb6991f34de429caa89727237641ec26f9516b08b26644cd89a3103622acc97989f1342611487f82710792014caa889550af21dac93e903d2b9e3c3c7958f831f2240dc8fb9098aa2f545ca54592f934656f4c9791ad0dda25acc79899aa35b64bc4cf899b2c5b56f44d1896b12aa1b6c45591252bd658b44cc5615933656f44b586db2c2964be4d2989f13422674c979a3d27d6266ac97c99b134a64bc4ce91ad3336267c7ea989f1342305c9048b292ba2310c5e28bb125c63f1c6718d1f1f7a536cc2c92b51a6a47d49789731261643c4c4f89a1333645bc6d9899f1faa25e44bd89a3103625544558579207a49f43b58c431a3e43fc8fa8ce31a6a2ffc6669433305a34f497e8da32636621c2d98895167e357ccc451ad9a6a627c67189a123ea2ca4ae892f118865cc49858d1f178a3ef4a6d98592b7a268c2bc88ab325e4a6c40d89552db63334bb998c321e2368c90489a5133e4374a3c96ab1ea246b4ade881b12aa5b6ca4d90ff133a026c374929b20b641ecb6297570ed609ac231989f134205ecd1d981b2b123a1cb2399df2d5e0684c018f80a35b2ec49718fc7286660b469e92fd2636526c87f899d01361ba482d907b2d8a09ac920903d0ed6305c5ff90c32c6e) (ReplayFast.packedGroup 6 0x5dc47e78bc52ba26984858985929e23d24a28899b313e65bc7ee89a3253626944aa95510af2518c40a88ab207a65d4944991b133a09acad1896931423d443e2991727de1dacd1d89152f5e3b548b3964720a23ea47514f4999c65dccc6199392bbe42545d8963731f660ecc368f67269a482caf657d9abbe63827eec9a313325bccb5b9339322e639c75089a4b477266c4d1945112aa15e4aa88815115640f4a31996f12d2627c0679a3b211a26648b4876b253665d4c509619134a3f743e2889525125f64787954b0d0a3d24828596faaa2268ca288815133625544b4989f0af226843e3952332de1dac455929b1172518c81e9563323665d44ce998b3142026c3f08915217e5e6486190431e754236aa890412c364fbaa91d55112d2666c27596232a464232cb7c9992aa2268c40a8955347665bc4d298e722cf55444b496e102f63a84ca080cb2c3568eeaa889693476459aa28d45109ca5a0c4d2545189ca266c4d185792aa251444cc876b1156204cbdd979d13365144c4f89a32a8a25548be57bb933a193c4d28463331e0f8cb4897bb12aa59628bed5511346204c455899b28a226642bc905127ba51444cd89a30af226643b5863f22fa5544bce89a5331e4a2449f8e74aa8b09ac45589990ed613942bc8eed1dd63bbc298900b1e1e6484aa296472fba4164aeb94e3032202548cd8f7d0c7a62babcec99b134625544d284e508c60f8cb48899b134615e4a2889990ed622ac4d089152aa21f1c45c979d102647e4b2cc99b13321dac4d185792aa2518c81e8fdd2cb256b2aecc3e32c0151460bd84e528a22692c4fc9a3133655444cb989f2bb243cc9fa999b09d644da9fac189261a2692879d551134620544aa896903122684cc084eb20824fbc7a290f3293626749fa80d501a655bc4d25981aaa23f3ccf687e12d566602aecc4e5313e5a0c4d2589f932e266c4d185792aa2627c4d295d912d2432c4aa8815115616cca319289207a68d43b5929b2266573ccba98a1343619143e2897b12f261944785a35aaa2268c4aa857928c621444cb85b3102a22ac45e94bb207a4a244b49495133205ec99c9a352c3243cccc58f9f12f25f143228e7511ea61947f657c5932e554482897c52d7a5362aecc9a508c6266caa88997134615e4272998f07c622ac40996b72d2226647ef876b12aa44ceaa8913320a1627e4cd989f134a57644cb955131b613bc4d089152dc241fc32590cb2a8d57664cc95511346265c4d0899b31b6432cb3b9546b13f55444d189971342266cc4f899931b6432cb3b9546b13f55444cb89a3226e13ac4cd817b134a55444b4881520825144b935551aaa2627c4d095d9325e43ec69a8b2925e2266c5ff93eb23e6687498e92ff18862694d1496151a425c0460a989130b24c04744991d204a5c044cd95512b7a627c4d090ff079264bc9f589a512d65764d1486db090a118cc86969f34923f4c029864f2d4e23c4a1b97272c2a0a6cc7e96f324b639747c7838332b25e1cb9a9a270b666234483935900f245947c1947f0a565be2812cbb1204a4f84ba494daae03554487f992f1336627c4d095d9134a68a4b0a8d21343a310c59492f117fe4c7487d91f519c634d404d970113322ec4812942134c26164985991d2aa2627c4d090ff2bb24fac32783c934923f4cb53896b090a2694231990d11da68a436d82a732561a84cfe83e71ffe5002b80d89f134243fcc9793eb2bb212144d29a2931fa5c02aa8cda3313e43fc4d095d92d4e36ccc97899b27d63d4c6af8ce3079255444ce987b343a310c5ff8c171652429c5d8902527c25d24978931d345e6164c8c8d3521f63c5c9808e8923ea635498895bd134a68a484c8d21256a39ecafe97752bbe1214c7e8ccd286660b469e95d51cb6509c7ce97d330da4684a3b9993346261ca853d89f1342576424290ff133a4fac8539a1d04ee0f24d2482a72472554402998fd32da5bcca0e991f09be094ca5c591f933a09dcc8f8e5d05f259fc774824d24796466c4f89a121fe576424298fd133a2664c8c992f13364facb8089a4abb357649f5899aabb3266c87f989f134264bcaec95bd25ea581c4cc96f308d61bb44b585bf12fe1d8c8f189a50cee19e414d908934da546c9c28f87259a5ce4aca52f5933a5764c4f89a1347a2692aecc99b2bb2627c4d0992f133e310c5948bc525ea3ef4ae88ce32b7a47cc4d28da32c6262a490499cb17624b8cc1b985926023a249688bc51652672c5d892e33152482462195d11faa2ffcaaa4fd5ab7a3f54ccd992f313e268487f974b1b66267c13598a924122ca4ae88bc51f7a672c5d892e3306e4bd4621985926023a241e495d9134a58c46d18f531abe43ec6718d3531aa634c92795df2e26507486a8f87062a031cb59925f30725594afe93fd256a34844aa929b34cd4b4660a981f2e926354c6994db333625ec4bc924f167e4b44690895525364604cc352d1b13e26849448db321fe64bc7a98d5f2bbe338cc6a91f52b7a2ca495a924b1cf6490cafe92d12a625592a6dd6151a42536a7ead92f313e267cc549209165257445e28fbd33962ec4971983725ea310cc2c93011d12576487d8d352c2a3484c8e94db17fe5552ce5d89f134264bc4cf95d92b7a1b6c8f9896b18862ca45e28fbd2ba243ec8fa8ce31a6a44945ff8d2128426984c2c930b323a))))) (q (q (q (ReplayFast.packedGroup 6 0x33347b390a525fe4c04b259021332e432c86e8db3104e118c88393b7134a4fccb0083e707ca5d8ca2853b79abe53fcafe986d276d58f65ff8c17165257449f092f1263a50849f989a52aa244dc4cd899d267267c44bf8c43212a6984c2c98b73046592c6d193f3133a554489b899b134a4ce4cf8897f212a265c621945307ca637c9448db323ea58346909451199a4a64c279a252c7a51dc8108f672cae5144ccb90a52636265c2d99551226e266c865897912f64fcc4d292891b66209c14d846323ea5834690861129b21de497b8d5f21ae57f4bdc95f5114e67848d4994f30d9595e8d090d72ec6357a97bc3a110fa4bdca3f53b7b3c24eda86bd99721ad53feaa888b933da551ccb882db29fe595a9f9d3f3134a118c4d0913713365544327891520fe5674cf6909320ba68dccc3843523a54fce9f981893316267489b89a12aa209acb5b89a508c6266c9bc93b52ce2441c1f283e720fe67c4af1897f28d6668c02695931f3655444d088b90f8e4f1c35293b3280621e485553f3a26e5544b5b89a1278e245445c8827331626744d287c728a2266c9f98d5f21b64b341f283e7336a67c4aa595e312fe05ec75094672c3600cc8a1999f28065f9cb6c85b91d05436e9f98d5f133a5adc6d18b2925e22ffc98e95d1284244dcaa889a1278e24545e290db167e67b4413998b1b66305ca2889a50536118c3e38ce112d2583469092ff1336514c4cc8bb10ed6482492498fb33ae4ad4c6a954b2522236482e8f0d2d5615b4666993f21ca50cc87c97c7332e5ecc86bd5df305a435cab2554b99c2305c86d8b3f13362ffc4ce998b16524bc498e95d128422ec49248bc513324824c7d98d52c1a348495a92ff33ae58dcb5b8da31b662694aa889a10f8e44dc4b4945133e2549caa5897f12f625e43228c43225a60ecc3192432fb24294ccb8dc32bfa4c6cb7284412b725b247dd99e0a7e7662c7a99450a1b75544b5b899b2196436acc5d6b7133655444cb90cb21b72684aa893c72a8e636ab5bd451134a0a6c231899b2aa20f6cd2696b713321dac86d88d920ba5aac2b690e50832643286dc99b134a0f6c23190db133a265c135809b08ae2674aa8896908324af48e9998aad6f0f6ca2950dbaaa22684d2684632196636ca29969120ba551c86d8998afb33384c319243214a665cbec5063933a09ac04d91b2a26f51444cd9551134a118c1f18969226e418cc9596b727e65a4436d959d13362664a1d876b2336193caa88ee5217214bc94b93bb0f7e4f9c7d09446a77723b4477892b25724eea831d1372aa2266cace89a520c666344cc506387c6514a89bc9a528a2565c4ce51fd9f1e15cc81b9874b3f33baca2399f89c97392c8fe4f0999c25e9ca198e8a9e1b55444d088b90f8e3c34784856d2a8d5836a288b2925e22ffc98e899b2aa215e48f6960d09ca13ac277881b1abe44dc83199e5322625a44aa88ab134a368c4ce8c172522236462196232a46227423188992d56268467188bb321a4a6c77e91f525121214666948d30fe501c2f58db32ba2624ca19911b0ede5a64a10984b30b26894bd4931332415836b06899b1d922694846899925363d144ce826b2cee1daca28829b08c62554aa88969115615e4b1991690322063c9d3928920164ddc96683e5240e5e2caf180951e1e57cc85085e32fc646acaeb5377933615e4455960d2aa23b244d2908d13321dacb3b929b1e8a2674b198191274e402c944818f08c625544b4945132564ddcb239291315a662cbc58f8b0f8a435476a8f832e8a4b0c7c78345068654d29bbc99b1d92269423184572c1a42344cc929b1e8a26749d3963303221daca28829b115615e42f298752be60b3c198834326ee394c86a5921a14a5f62787c3310686394a805c26b1dda3bac777900b1e1e6484b2398ad2bae3e2c04a90d49e8b55444b48f452b3a41729d3c99b2c1a3b244d2908d133255444d09633122a1f1c0c7967712aa25a4409826b01364e9c96683e5328241fccc595e30dd2656ca01836f27c94e9eb06955110262684764809b04d6266c4d2891511721f1c84689992cee4a6ca28829b08c625544b48457274e16e4b2395eb252265c4a01998b10664f9495e884f11da0dbc8c253a7aaa222e4b3b899b0ed6255440988ab0af217949d395f324e253fca8f96cd2a8d42360bd9633ac0258cc8464ec99d9205eca28899b13321dac4d283e308c6485ca2895971349485e4ce86db242e471a764cec913495836aa888131156266c2bc9451132e16ccb069551132e51444cd94952b2e2692b06c96912aa432cb0689990ed64a6c95893cd2b9e2694d0d905d31423e6c3098463053625ec4bc87c5327a0b0c9d38fcf33020cc41a18f51134240cc944904f3322243476a560daaa2265c865895512d222ac2d988bd02f65b84baf94b120824764b0c93ef2c1a645c4bd897929362694ca19a292f16434cbac995728fe5914a7292291f9e404c77e9429243e628434d8f58b28755444b488bd102626843e39547336a650c7b05759aeb255428c8d207232151464cd9551134615e4a288955102a65bcccd9619252222aca318845297565becb791f52aa2268ca288815133625544b4989f23da15e468f8b2925e22ffc98e88ab28c6568c81e9a3b1abe3f7494d920d32ea646cc508ccd2c324fbcc8b899d182e26946d18f513452) (ReplayFast.packedGroup 6 0x3f9e59492f117fe4c74ae894212aa24fcc272899b09d613bccf892cd2522269423194dd23b2514414d8da311b6236441389691abe583469092ff13423384d2687c72a4622e48da8fe71fde5aac9b091d3199a5e24ace90cb327e458cb6084192dae5f1c98196d92346305c59f97b321f2572cbfe930b207e4f84d2998f92ef25dcc8029776a7e74fcc89b8189261a269289bd551226e54744cd959d25a64174cf68ce316524bc45ff931d2ba250849f993391332581c621985924122f145d892e31e0e65ecc6a960d1a424ad4d30964b28a245a44cb90410322063ccf48d5f0ed6269423196bf0c9e4b34c9599fb25224a246d98da323ea33348fe9776a5a74b4caa8951d0c9e4fcc89b899b134a4a24a938ce323ea2ca4ae892f117fe4c7436d89692de2310cd30930b28426164cf8897b330e254c6d98da3178a58346909451199a5dccc6195e91abe5b94af48d5f2c1a34849f991f516524bc45ff931d2ba2508489b899b2a3a1b6caa889692de2310cc2c864f134a4a24a938ce3199a5dccc6192d308c6514414d998720ca67c44bd968f132e69849858db31b4647cc94c909523423054c8056e593322ec43b5920925c63c1ccbd943321ae370c6e298b121f25b9448490bd0eee3992c80d90121ad57a64cd913727e654744d2846328a20a6caa89289330e1b6c83299f112f65a3c4cb93612b3a0e8406795e9063a0c64a4594e12f02266488c8f8520e642e2969d4512aa2547432793f3226e266c4d292892a4e338c8fa8b292ba24bc45ff931d0db625a4b788c4334c24c2cb068d2128426164231829b330e4194cf8897b2d1e2cfc5e29993205e508c783997b256a63548f9899725a6490cccb8da3305a429498d986d28a25544a8e93f3226e266c4d292890db6118c14d998720ca67c44bd968f1ea6265ac36d86d1abe678495952d3a846664c6218bc5165251dc9699a531762425460a568f92a61b6caa885b30f125a3c38087031e6e1844a3e890d2da945a6966904120ba26948b4846332565ae2a8ed3f3134a5474a2893f33046265c89b983b208206440c799e91abe368c4d28463321a4a4459492f117fe4c74ae8942125fe305c9f0963d2c6e5ccc9808bb1178a266490498fb2c962674135899b0ed64a246d991f52c1a3484666984f344a5b74b1e8bb1178a2664904982331f62ffc60b8b292ba24f84978931d284258dcb998ccd344a5834690984f28a24fcc4cb9137307641040c8818f33d2357c6d189a508c64b34c9596bf25fe4c04b258b3f13361dacaa892891b66209c14d91f512d2664c8c497e12336547cb7397850dc61ba482d98f7188667ec96d88dd1b8a435ab6ed1fd21ae4084a1996dd19c66764cf151fd9b86371487c844323f95f96aa888270536118c7c3856d0dd23df479b98752f0a0bf416a82db05b25b04bf2583bac1a34849f991f517fe305c59495d127c24bc498e94212c7a58dcb998bb1178a2664904982331f6267489b9551133667c44bf8c4330765d74c61897912f64bfc980964b132e09ac59f89a5251236cc2319451199a40847b39997214a46247d59823132e3d4ca284fab9abe57f47d595b933c261b404d89152f2e549c79e912d25ba0f24c3d8e6730f94626a28960d1a424fcc8fa8bff182e2ca4ae893e125e24c74a10963d2c6e5ccc5d88bc513324824c1198fb133a44dc4bf8c4330765d74c618ccd1ece429497f93012c964084ccb897912f62cfc4cd90dd0ed62694aa892891b663bbccc98531231225fc4ce899704d651444d2829b08c64fcc4cd80cf078a225497b915f2076189c7eb51899abe57f47d595b933c261b496e88b90a7a61ec8c4978928ba4d6485595469faf013c7eb582396524bc45ff931d2ba2508497f8c1727c258f4b1b97332602266c4cc876b27e62694aa89137251236cca28829b08c647d4b068d21219616ccb638c433046592ca5e93b7208241746d18191031e67b4666919733d2338cc279a251cae357cbbb53b7a97a2ca49788bff263a5744a1092ff182e4f84b1e96372e664c0489b899b13325b1c62198232c9616ccaa890cb21ba1dac9f989a5251236cca28829b08c647d4b068d2133e225ec4bc8ccd232e613cd1293b70322063ccf48d5f1b46395c86b966320414ede9f989a508c6514414d963d1332266c3b585b3232e52f4b638c43182e2ffc5949637133a58049db83e507ce51dcaf1987d2f2a668abbbd43321ad598ea19947719c630ac61687c72a8e2454b3197769caf118c8d08e571eb952f659492f117fe4c74ae8942125fe305c9f0963d2c6e5ccc980913713362664b638c433046592c2d99551117a432ca5e876b17622f149f989a5251236cca28829b08c626748fa960d1a42434c873975d31865d8c96696bf20ba64ac6d199ed1fbe33348cb986d22623d9c87c934d327242949085763ac1a34849f991f517fe305c59495d127c24bc498e94212c7a58dcb99913713362664b638c4330462f144ce8bb1297a439cbae98c32aa216cc45e90d325fe4c04b2590cb21ba1dac4d292891b66514414d846312d267c46669021232e43e49db91692ec62664aa8889127b2560cbf196f72b3d5d8e6af8da321ad4846c6b9210a76f5144b068d2127e647d45ff8c17165257449f092f1263a5084b1e96372e6644dc4cd89992d8e310cc11975d318616ccaa889a52512)) (q (ReplayFast.packedGroup 6 0x3b844d089150a8a691414d83b119c2437469097733186579c8448f7f2f0a695ca7b807d1cd53b86c8e8e7b2bbe57f4ab295e721123dfcbc29a5729ee01f4b685533a9361ba4b55954727c654cc77095bf290e596c7e9803d285e4a041608f7d2ed645dac4bc189312e540ca0e8f7d2782420ccb992cb2c8a1cd4a8f929f231e3be4a875419a3165064c1c50ad934a0624b005413934226949bf90dd133a504c96683db330e3b9c856899d26fe4b34cc38271031264ec277912707624d74d04950ea15b42b47c2920700f63a7aa09d37f133a1b6c8f9896b1b46269486e960d1a4202ec138993b1886504c7a9829b1abe2ffc9c089a508c6062423f8452a70336ccb2e920f3442445e60a89a121f634d45d89117204e4b14bc98e7d27c26164c8e97492bbe4ad49c0565d876201f41c1950f2cba252288bcbb1133a406c59f95e7222e69b2907d8392da264c4cd55413933a47cc60a8ce1134226949358da321f634d4b068d21017609c40c4993b18864dfc277941f2826483c1278bff17624be4813931d31226164ceb991d07623d4c8f7829b089a357c6d984830386577c7d28ccd2ee6577403e9a4324da68aaaeecf531abe26942318da32bba44441de91112eaa60e2aeed5652bfa39ecc618e6b1de2269414d94c92bba12ecb6058e1a7fa6382b06c0bb03124dfc40d89552c1a13bc27084df2db6526c36d94a327e6014c127899d017609c41e4809b021a045407180df24ee52ac82484c530314fce9bf881b12aa583427796db0dd24fcc4cc90dd1342551c36d899d0136062405d94a309d6578607298dd22ba5782a91d483320958360c4993b134a507c079952ea7e74dfc4aa993b282602ec0c482512946206c27796daa8a31ba4d0d55ed9a7a57b2aa8d551133651449f984e509d613bc4b4882733e24b3494888db134a118c14d94dd23b25834242847f13421f1ca9188b9236a3fbc9b08a5323a664fcbc496c12ca15836aa893f309ca266c27584ef33e24b3494889a508c653748ec8da311b6236441389691abe137c270960d1a42514459492f117fe4c745e295d128423f9c8fa928908ee36cc86586db246a5674b079a6d0c9e3c94a7f8c4312a6474c6718ccd34c26164bf494f12ee6630cb2a8997167e62cc81793e727e613942779551133613accf889a509c2137c966929108c653747f3847721961b6c79291d323b2567446d9a6d2caa265cc598b29178a2cfc817960d1a4247d49788bff263a5744a1088d92c1e310cc2c9451104e53fc6718ccd2ee6630cd3094f112a2254c91a92891b66368c6af94230a565554a1990d731625a64a3f88a7215e5f049ff973ca7cf4f9cc26943321ae62c48fe90f92d321da451798c8aca326849b796d923465ed4352903eb09b2ffcaaa920930995956aa896552ca1432e8658b3f133a62dc1358c1727e613942779551133613accf889a51fce4a246d991f516524bc45ff931d2ba250845e292cd2522118ca6e91d91b46236c46c88271abe5834690945125fe3334981924916524bc45ff931d2ba2508497f8ccd2606305c9f0899d27e613942779551133613accf889a51fce4a246d992cd2522118ca6e847723ea514414d8da311b6209c6af84df09c25834690981b2b4263e4a789993234263ecaa893f309ca13ac41384ef133667c44d2846325223f9ca28829b3036664c8d08ccd16524bc45ff931d2ba2508497f9303182e4f8427084df259a537423b899d2b4263e4a7898b72de6432c59f826b251236cc8fa8da312d2357cb068d210dd26264bc291d32e7262ccbf29a530ec65de4621984f344a51dca1858fba9fe338cbb998c321ae50ccba49a3d188549264cc8bb10ed6482492498fb29e2613cd1299f92aa24fcc272899b09de67c49669291134a118ca6e94510536209c2b686e9338661d479b97851f4e0bdc16a82d92d8263d2cfcd4ff34364f8c671943321ae370c6e291fd11ba241ccfc58f5b1ea585aa18d02121ad664e6668b2925e22ffc98e95d128424bfc9818c1727c2266ca2893f309c2137c27284ef2aa213accf889a525223f9c966846329ba11dc4ce95a131f253c4413829b3036432c59f92891b6647d48ec8da311b623646af960d1a423bbccc99423286255449f984e5104e13bc4cd99f1134a118c7f39451053662dcb7992cd1f0e1ba4bc297392b2950c6d2994ff34365de467194312866613cd1293e321ae4344cfc5431ac1a34847f391f5199a2ca49788bff263a5744a1090cb167e2f14817943119c65dccc6192ff260653c460b93f309ca13bc4cd84eb134a4a246d98da31abe51445d9948d2866665cc1690d72bbe4294c1c95fd2ffa66a496b9962ab4361041d595a0a1972ffc59495d1182e4f844ce93f309ca13bcaa8899b09d667c44d28fe7251236cc8fa92f1263a5084966929108c653748ec8da311b6236441389691abe137c270960d1a42514497f90cb117a3b34be494ff297655a466697891886338c45788a726060be4c3d98592e925dcc9858f94b16f2ffc59495d1182e4f844ce93f309ca13bcaa8899b09d667c44d28fe7251236cc8fa92f1263a5084966929108c653748ec8da311b6236441389691abe137c270960d1a42514497f8997316e432c45e8ecd2f925ccca7f94bb2ad23334bc48c43260253c467188af114e0be4c3d97492ee63e567ca92b52eed) (q (ReplayFast.packedGroup 6 0x1f41ca9572a2a7265c4609152a4a3478469a98f11f6239649285775b05a57f469e97752baa392ad07ceb7341e5ea2ab9c12b255151266d190fb1a6a5124aef89a531e23adc7e48e7b223655ca72ac6db12aa50e2b89c9972e2602ec13594b71caa4164a6980db2f2163c669a8eb731e23ec4afe8e7b25fa347cc175765aeca58249ea55ed978a2ec4c63899d133248248f98c1528ee2ffcc1a5573aae657b2c12cd3521f66092c6fc25102f64f54c6f910107ca455a984c191031e4c22cf5d9eb1f61607eac68bc513322ec490498c7303d4486b6890f92a32448435e901331794dfe9bf84eb29be2674c9d8189134a66cc88381c32b214dfe4d2937f23de268c40d94df133a0624d1489a1261a13bcc8886e70dd2551cb2394a32bc2644437489a10dce551c46098692a4557864cb809b2bc14c36a6f899d031264eccd995910386441aa28c81b322267b4a285a2988c64dfc8f789a31036537c4ce8269031264ecd14930d2ac246f427084df259a52840f59727049e41ec04c91b3029a3ba4bab91d6ab0357f47d8d5df2ac9484697e9210a9bf4dfc36d91ef1346537c2779910ac8f02ecb238fb1132d537e0c489a526fe47bc4d189552c125802c70cdb321f2451cc705609a59a661aa50c0c1294161e669a991d309e61e28f7d1ef32765824a6f81eb2b022692b04d609134956069e59580ac136884b0457d5a9d63dfc9f197d4a9af43ec69a93e124a63c24a6b5609ac12265c8f7829b08c653a44d0993b2b3666cc27796df26fe563cc0b8bff1762266499e92072dfa305ca998db308fe6432c0bc8d911b6520cc8886e93209563eb0496fd32762ec4a74899908c60a6cacd91ef132e2684cd984ef2dbe4cf49038c1726fe563c3f087e329ba605c23f8db317fe54caac7d609132e47bc14d846329d22684c9d959b336613bc4cc88c129d661a486e8f7f2906563ab6fc3b126fe209c4b499ed33e2686c96686e92cba5c8acd9c18933665b7aa74d1ef267a46f60c48485237a53a490356fda3de58244cb818926fe1b6c4b589a5267a0ec414d84632dfa2684460959b240e560499084ef2cba5e7c7c49723106220bc84495472906150444d85df24415e7e4d2920713422304231829b1efa5d148b184532a064dc4bc291d91fa65e7ab91c9a5270a54d2990c1892c0147be9bf899d0db658244cb8189134a47bc413859107624c844d099ed2e4647bc4ce8827031226944b584630db613bca8090c52c015c8eb6d9a1b2a1e171cb9151ef933a4dfc4d286db2c122cf44cb993b188647bc27584ef1abe64446908bff2dfa3334d108da321f634d460a9995133a47cc816931d31226164ceb991d2bbe33844d2988d1762406c9f09749256a50cc73d95fd3352575469e982d32625ecab7ed37f134a118c1d88189090a46f4a74990d240e5534cc354bf933a1e24a5f51ef933a4dfc4d2926b031264ec14d91ef018a0c3cac092cd2dfa651ccc383c126c22554bd89a3ea3df269414d83b12762357c4ce89a503124c348f78db308c625ac36d8ccd2a024b1440d90c52c014b16c9d8c432c122cf4cca8bb120364b14bc9985919c25dcc60a899d23e640b4ceb90fb1a6a4dfc4b58997311a3484c8e8bff27c25d24a19970f2f66492ac93cda3134a34845ff9926a18b0ec4903954d32814c8624291bd34524b34b9559a9b3524c846d990c52c99644640d9910b35f305c6708d5f17fe43ec69a991d2bbe5594afe8e7b199a5dccc6199af1cbd571e67097732b86357caef926b256a50cc73d924b2bfa571c72c94192ac95d3ea87974f23993f266e18dc50882241c7e44e5f9762409c4cc92b531865d2472f932b30264f82c93d5df19c2635492592b5248639eca3b95fd306a649cab25609817658244cc825103120ec4235803b27924e8ab04d6092fbe6934b06937f104e25a499e93b909de26940c4935d283d4ee6cf89a1b259a1ba44d293850762118c14d965d2a69507e9039600afbf58249bf81892fbe67c4966956113495f7e27797df13495836b04937f133a1b6c4d2864f104e5834a0f96db12a625449dc937f2c1a507ccf892cd134a0624ab053b99342693448a917b0f8e686c83a86a70eee40fc9dc84630536475aa0fc99d134a193ca4a8189327613bca0f99c11342245483f8f1ab38302ec13899c12dd20d841b590c8ab8713acae15609934a582499e9413143254049035413a82626940c49560ac132694a09963126fe2674b0492cd07ce661c1d8954d2f5958264d2941303125582a09c9a528264cf4b048a192a02481ab04d93b28262ffc99e809b2c1226949358da321f634d4b068d21017609c49bf8c43215a13ac2778d5f07624d74c4b8db3199a68845d89027335609c405d89a526fe1b6c14d993b2c1a3484a0990ad09de25acb2e920f199a4cf41d8935d312e36cc2758d5f17fe33844d08da321f634d486e8c43204e4c7473586db21ba579ca499a6c9cd72cfc80d94211cfa6164c8e97732bbe5594afe8e7b318639acaf3911534d966ae98e8c172a662cfccd5998320365064a108e7d27c264749299878aa67269414d846307624cf44d0891521ba06244608545348a520ca9989a1122a1514d22902725fe33344d2829b08c60ec46af8da321f634d49bf90dd1a4264ec6218ee1204e4c744d290dd345e5ff4af390892f0a54d2770d85933ae) (ReplayFast.packedGroup 6 0x4f469e8967713454f464d1926f1342206caa398dcaf7f5efc3a19054aecb57c460b8ce11d7249bc4d18d1f1886357c9bf8bc529c65d943748fd927a234d4a6290130c06449c59e81ed03d25634cdc8bff2c024e4473e93e107b60f94c2c8db322ae5f6c6668bb12f4e494cbb998c72866368c87899bb24a1531693789a32eca1ba42b89a5726fe2934a7194c508c60f8cb4854c588c6268446085451346206c4aa891528c2644485194c510f258048bf972932823e0c7fa88eb2db2475aa62c9a1122a23042a294c522b6417e473905eaecb19a493789a11346206caa398dcabe34dfc93790f513413ae6937937f133a1e244d1983f0db6206c4aa89a508c63ae4944896b0c9e64c4c4c99412d2264acaf84eb9a4de4dfc4ce87891342151475c526f9346265c9379765133149be93789a51f86437423197209f87310c9bf9209167e56345e299b91346265c93789a5295a2ec4c63983730b23f0c9448da323da02ec68f98611abe267460a907523e6607c6718e892e9263548e099392bbe44844d1899724de2694a569341133944869bf84632512268c40d895512d2267436d9941325647cc59f8c15303e5d2468f92092b1a2f14cdc8bb1318e60dcc2c98d52382513c3278db323da47d44cb80bb1abe0f2489095652bfa482cc1695ed24853f0e4cb89a31f862664bb2c9a5295b02ec4aa94ad33365f6cbb2899c9f873f0c4d2926f21ba118cb90c997079209ac04d972101765c244d1881b0ed622ac2bc947b01ce0394af990812d1a17ba7e1d26f134a4a246d98da326fe3f0c4cb83c923ea2f1459f99b91346310c4ce8c15312247cc36d896b30b244945d8981f2e926184b25937f178a2cfcc63846313462554b04992b0c9e1b6c8f99209132e02ec68f8d5f17fe50e4c1a912128ee5d74c619251199a40827e1d26f09ca3f0cb89899d134a4d0632784e5132e0f2405d83e308c668049a0928d2ec25804b4894e11ca2476423b8481031e025c73f94d328b24694a829616a4df265c05d89a324de52dc4cc97db333652b2a5bc9a508c652dc9bf899724de026c13595eb099e268405d89a3103625549ee89a11346206c4aa86db28f21dac455857933e6696c38d87170e321c5482f99c31fca3d549f153ddacee1dacaf388ab0af251ec9ee949b0dd25aac84098bf2d8a551c7a780f501e6430c1648e772eb54f76a3d89a30af21dac4d283db12aa67cc9ee90e51f1a456420f8e84a96f265c93780bb04d657ac27290a9296e41640c889a5318203b4bc8526fa4de639c4d1526fa4de57ac9bf899d0db6268c4aa94391342206c4b599873132237c48a89a508c60f6c36d89a3103625543b588ab0af25d5c81e90e52d521064ae2526f933a1b6c4d1895526fe49bc4d0881b1e8224e43b588ab33e63dccbf5992d28164f6a7a0d26f13423fdc4d155eb9342265c05d89a32bd641d47a08c4326fe2f1459f99b92b1a265c4d180bb134257ac83a8bff2842616473e91ed1b66347c6af920934f25144ccd897912f65f6c5d898c72aaa4ad4c9c934d178a631c4d087c733da4f1c45c891513462554a3c857928c63d94428908f182e60d4a3b95792d0e45ca9a6cda32bbe269467089a130c6482cafe8fb12b72370c6e295d51212110c9a694c9199a446a7a0c999295a666cbed508fa11e42e2d3cc9a1013609ac3e399ed12d24f1c48a895509ca42a493781ed29c65aac7bf9a791f0e15c4b6694e11e822694a8f829132fe118cc37849d32b63c0c82797b50b06634283ac7c733da25a49bf93c7122a206c4aa899d0db6193c85c980f3132269483a858f31a24b3423190132022413ca2a89992d2269eaaf5d5eb182e268c4cb89a12522632ca2d8d3526fe2cfcac68bc53372310c5ff94211cfa347cc2c999b01765f6c5d898c713324824aaa92b521e236cc6af89a51b463334b4a99bb9f9266eaaf5c9a3132e268494898cb28b6666c05d97db1332206c4aa86db330e57ac3b595e71dfe4172a2dd99b01765f6c4cc809b04d64dfc48a8955215207b42658939126624f4a719a7932b6516c8868f03280a3e0c72a85772dc64902c65d2913336268c4aa899d3196661c96692a91346267436d881b319626942318955330e4b349bf864f13422454a3c97571fe21dacaf38579219e417488a99c31f0614f4b6787131d714aa6b708998b1974a44ccd8fc313324dfc4d08915133a25ac948893931963b9c36d89a31036255472589a507c6118cbab8ff10ed65fac2bc96cf1f06502cce14fc382f63f0ca9252919342265c05d89a3103652b44cc90dd252209ac9548997134652b44cc89a124de3fda954d91129361ba4840954722bb265c05d915d01ca5c227fbcf731fed4a464d189a1133a46349488ff6a95b02eca5686db231a64449669524a95b2674bc1826b3222526ca565519809e56429a4c60121454a361db847109ba4a32ab6c1f32ad94c3e35e930eaf4f305c4ce8bc513322ec4c0f98c72f4d3ace60b8eb2a12f425c76c97fd2ad6671aa06c2f928194d06d00934126913ace5ff93e0a9a7404c3c494d321023acc4cb53419f7e4d02a92c4e52dc15bbea8f96ee9d673acc7285251a4a24b3cc78524b932e09ac8405879a1f634d4c8e9773286661e4ae9924ab2ab2674caa95252a3155ce6e18dc523165b4421f807d070655cc9548129135d392ea1c899caae7)))) (q (q (ReplayFast.packedGroup 6 0x368c8fa8eb91a3e310cc308d5f178a00eca568b3d2b1a4e44c2c94f134363b8c2e5952319c65dccc6191ed327250ccaef98e11a6a22f4b8b984134965d22d0dd14710363334c8886e91abe686ccb88d3519c65032d31cbb1204e698c9c8985929e23b64ac08ce3302e5104a914ed9985a3b64bfe86fb338e4d6481e59df9346206cbb7996b26fe5d944d2928921ba666c9378ccd32221ba436d8db308c6368c8fa8c4330c2357c5e2944733be2ec48139a6327223accc2c94f13162268cbb7996b3336644493786e928f24f8ac58d8b126fe3bb47ef90f9122a338c9fc58b19f0667dc3c78779320a370c6e298b1120a4154957954719c63e7cb9388e111c644d2c82cc4313465dbccb5999b2eca269494499110db64dfc5e28bb1204e698c9c89859103643749378ccd08c63accc3094f10dd236cc6d191f51abe4fe4c878ce2b3bf4dfca2389a32ede65acccd9765134a6444a4d926f08c627ec6218251007652b459e958d33be268cc8886e928f24f8acefd9df1346644436d937f178a4e44c2c9a4b3209677e7c1853933ee404c84099df0182030c903992b226a19449cb8f8b05225a24b5591d72e2e14b417f85f924f565c640d88c12a8e65c44508ff523b964164d1937f134a4a2486e8ccd30c253c4c8886e91b66118c6d191f51abe3bb487c93f919c61514c8294612026677aa3cc9a328f216cc7a89588a3db347cc6191ed13455dbebb291f530c25dbc671930b1d72268c4aa8d1f1886357c9bf8bc5134a368c94498df1762409cd3196bf331e661c9c8985934ca3bd47778ef32f16451c4b48ccd1a6a5032d32cc4326fe3ae4bb289a531be2ec48139a63178a268c4aa92892d7e663ccc3939130b23acc6d984631b4647d4c30976f19c64c2c937881b1a3e357c6669a6527f25dccb648dc31b8a630cba4844328664784c1695df231650ac7c799c7206e455aa15cdc31b8a2414c5884631346206c87c96d133ee50ac3c7877924164154afe95b92baa34f469a88bd2c3225e4bdc8fdb23965d9cbbf8f96a81b5dccc8e98c32bbe63828abd35923ae69067fa8f26a31737146e1843f2316118ca719691220e0f9c1f29a410902455c8eb940d2201663eb5f937f1d725d944d298df1762409cd3192891b66118c6d1976f19c647d493789a3103625541f19761331e113cb488191031e3f7c82292011dde451c87c8ccd31ba44fc8279a4f1abe347cc30930b323a577c98f8c4326fe2f149c88eb330b25d24c2794332a165dd2900d26f1d725d944d2976108c60f8c2278191031e41149bf998f2d223f7c0f68f832402511c29c90130f126714823504f9dde268c69a979112d2413c77c9685250541162408477251a0f8c0f68463134625542bb9a01208a455cbc89457278a576cab589af23ae4e3c1dd8ff501b2479c93256bfa6fe3ae4bb289a531be2ec48139a63251236cc2318da323ea6184bb78ce3261649bc4d192cd2d7e6434c958fdf307e49bc4d297651d72268c4aa893f03da118cc86848108ee41040c7819126fe4b34c9596bf3402132c8229a032f224fec04c915728ae3e1c77c93c52ad6417495099c72d7214fc10a9442b07f60fc7cf8eef1de6451c87c8ccd227e56027cfcc4326fe2ec48139a63178a268c93797652512118c966992b307e4e44c2c8eb314ce3e7c6d991f530c24c2c40d8d5f2e5a3bac2bb9a5720ba4fe429f8dc31b8a62c48d09445120a0bf482a99b723ad5cb6937937f08c65d9494492cd32562ec48139a631b6647d4c30930b1886357c5e29201288e1e2489a93911d662374c2c8dc527f160fec1f972cab03347c6218d5f26fe2f149c88eb330b25d24c279580a27f120423b913f212d4fe668f89a3199a6994bb996c931865d24a1991eda3c260b4c788fb123da4fe2c6ec46305224a0416791d6ab0364e4a859580aedf5dbcbb289a31036269423190dd31ba1f843f195472d563e1c2b8991110f25ca47fa98431d3a0f9422b58dd934649bc40d98dcaeff0bfcbbf576f9d725d94bb789a4aa5354a47bf576f88c60f8cbb0844f05c60b6c17390dd03224a048eb97811fea3e1cbb799ed32e15d9693789a313422304bb2999b2c495d96bb289a4a727268446094a730d24f8abb2d26f1342230475c937f1346206c4aa84632eca4e4c80990e91f0e1ba47ec9a570ae259d448a917f1342118c48a854503da132c893918529c244d41489677288d45fe4d088c10a8a268c8cc991110f245fc8a794471f063fd489a91d72db223ac82f56759342268c40d98dcacef5f9c8eb50e9a1d22684aa39677134543a693789a11346206cc6e4fc181323f02940c32905224a02a53c9a11182151486e89152332551cd22928f294e43a29c9d76524de2684460937f0a8a268c4aa93932cea1ba4d2b85712d9559d69c9976524de4dfc4d085451346206c4aa96751de615dc78c9547122a57ec3578f3320e225e44bd887923fd3c6693789a31342206cc6e56cb9342268c48a96cb32223c6443c917ea3ff47fc93e5675a6fe49bc4d097651346206c4aa9393122a59d2a85c9a31dea3bbc8a3932b1a3e482ca85982caceb26844608545134657ec3578f19288e551c7af8f3320e221e4b3a8f5b1ec649d29c9d37f24de26842a29765272657c475c89a3103625540f693d10dd23f642b88fa709962454950930f288a45e49d790672f7d) (q (ReplayFast.packedGroup 6 0x5e14a87807d2a694f1ebb293c7134a0fbc272950320ae3efcb0053c7934a6184621937f26ce26649048bc51762409c9119577278e2cfcc63983730b243bcba286db23e65094bb290fb1a6a33849b2846307b65374bb2926b05364f1c4cb95031e5e09ac83c93e9049e40e4c285365982a607cba498d524762ffcc1a947726ca66a4ccd9242a78f5d149b3899926fe43d44d05745aeca2674ba2959713495d164d297452eca267499e950326ce118c9e3899d1e5e118ca57999b20fa0f6c14d937f13324cf4a8189a10762151481c941d1efa3e24bb58419348a53acaaf99aca78f265c135809b2e4a54047be59ad8fc6513eb55926ea073118ca805745922a2682a12c9a126ce2664bb283b126fe22e44d2829b08c650944fd94e30322063c48a97452ec20f8c81c8f312b2e267436d896d34f6513ccd68543278e0f8c20a8413250267ba9e3d3c72a423b5c85c5745934a118c9bf89a1284a2454a71976505364d9c4cc83b12e8a1b6c4b69a7b1dce4dfc9b38999134a118c4d09425122a538cba29a7b12da1b6cbb2829b11720ec41ed94dd32ce6674bb28f2f28496676a2799ad2286265c4d283db08c649ac14d950329c26674740822f21ee660c08993e89dcf3b9c9e39403349a1f1c3278f7f11de163cc688f6d244e6692cd6c9a134f666b47a396a8b2cf25b436d89a111720ec42a285910f1266b4cb38f2f27bd5d164d2846326fe2684a12891529c65d9414d936713320ec44ce9745133a50947979764ae8b4f1ca0192278322118c9bf89a1122a1f1c9138827132e026cd26818f29c60a6c45c83b12e8a4cf4a708f8b26e25aac7bf836d06ba5c249f29553335a4664947903f2db654bc447978d01b24b1c9315227a67a481aa01c9a10f8e69349e388b9104e15147ef9a45290666b4a01903f2d56489cbc65425934a509427295d8a84b2694231976524d626849b3899926fe509436d896d2e9e41fc4d2942512da1b6c2319765104e52bcccd9385134a118ca57999b07b61b6cbb2829b076259748b1507f9dce4f1cd2687c721ea24543278f7f301e41fc2c798d120826434b0f838509c23c94aa9955f06d60d9476798b4ae9f268487a8996a84b2694bb2899d284a4dfc9b3899d134a118cbb2829b104e666c270974f1cf64e0c135908103d247344ce93832eca4d9cba789a508c6540ca809850a39b67c4b6d9785259a6434aaf91cd2d823b3c7fd99d12012051aa12d60107ca3c729c1c99d33365d949b3974f1cf6209c4d083b1132e15149c1937f26ce26644d2899d33365d94ba7846324d60a6c41383b120fa566ca8194251342265c2a291d9213626941ed84630536404c12f90a327d25c34426884b28125c9c79994829cf7526c73d924aae9f1384ccd937f134a118c935829b104e268412782252e9e46d4a2889a524d65d3c8da8223044a093c4ce846305360ec41ed907d27d241e44d2882723b226842a2970d07b65fd4425955f31315146cf894512db65e14966990d2abe4734b608ecf33a2123c8068ffb1d32418c1b49a3ea0f3026ccc151b5b336268437386e923695d3eccd882713420ec44cb85451cf64e0c4d2999b1cf626842a28223044a093cb22846324d60a6c45c882707620f6c83e91d927d266b4b86884b31324e14b2e955f2e9e41e420b971ea7074f1c3e38915348a5b6ca4194032706543ab86d03f06125e2273dc9a10dce1ba4aa398daa137426c4d04f2fa67a540ca7052439abe4dfc5e298c72412409c9118bff2aaa33848f98c15306a51dc9219577306e6164c6a8f2f1cf657f46d190fb30c243bc69a970d2bbe1b6cafa98251d165574690895528723fc4bd98ccd22354fa64d293e923aa6962a75c9a129d623042a2939320c261a477891a329065f5401e82c8b0a35074c2859a99b46357caef89a51cf657f4cd4982530c664446905a178252685a937d0dd21125b6a8a9d01322a54d9e4d2803b2eca0ec49b35765aeca26640bd89a3134a49bcccd9a072fb6639a937d765133209440bd9a8708d649bc4d1881b12aa54947c79625206e22ac7938ff523ad58964d189a111825892a92d76513322694a92937f178a09440bd8bff1f6e368c235803b299e49345d9926f1346206c68f8c4330c2357c75c91f5251252b46d98b3d32225634c63949b0db6692ca10899d30ce6164c6f8ccd2c96613cd1284e109be41ec4d1881b322233343748d5f26fe4b34c0b905d3256338c2e5943323da370c6e290f9080a2374365954f1e0a44d283dd72733e241ec69a983d323a4ff4afe8fb11b86371487c96d1087e101447088e30126448cc158eb529853ae64d189a111825892d03c0c10186681aa92c3e32a495d96bb289a3103625544d284631d723bac7c78ef3320a268c75c8ef11dd6451c2bb881b2ede65ac9bf9765134a4a2486e999b24de3334c8886e90db636cc2318da323ea255468f8c4330c2357c5e2803b295a59ac59e88572b1a34d49c8985929e26474c6193fd2bfa3ec48d0915130364d64d205905b20a370c6e291a108860bf48ab99c6b1874e44c2c98c32ee6643c6714eb99346206cbb7996b26fe5d944d2928921ba666c9378ccd32221ba436d8db31b463ae44aa8c4330c22f14cef8ef51dde451c87c9a632eca269494499df1dde43e44d18ef5228e5dbccb5937f21ba666c9378ccd32221ba436d8db308c6) (ReplayFast.packedGroup 6 0x268cbb2899d076225fcacb86e32db6543c03e97850536118c8b1550388c62684bb2899d342a1b8c4bf83db2a06206cc8892bf0b7e514c4ce81ed0dc625fc9d49013257a5372a81c99d08c6268ca81899d099e2684bb296c71e5e265aa81d5031331514ea298998aa07268c99e9503207256ba797c99d267a09acd0a8f2f2a060ec405d9725295e3df411c822d00625e54c0c93c91d823e02bb2d765278e47d44d2831309ca0ec423183e33402113c7df94e1229a030403d8fcd06be65428fad3c723ea4dfc5e293671762409c4cc9209244655dcbb28c4330c2357cccd91f30db625ac32789a51b460a6c2319289230e36cca4a98912eca4f1cccd89a5292a58c49448db308c60a6c8c3926b1b464dfc327896b0db64d9c5d88999188661846af933d1d3a5384c88965d1a4260e45ff9421017654641e48feb33466144a0e9595240e1e2487a84e1049e5daccee95411f02450ca635421978a409c90492232aee5084c2c90fb1a6a265c59e90f5318e3a24aaa92b5323a67aac48cc1531226164c9880bb2a320f24b04992b17fe4f84ba4964b32aa193c3c49349216d655659f9955318e60e4c1a94772eba63c46669020b2634dfc5e28bb1204e266490492232aee6244c2c8c151b662694231926b1b4625ac36d91f330c2357c4cb8b3d0f1243d4c9894bf216e607c6718e89199a1cd47d397492ee650ccc3c98f11a424684ab98955103667dc27099412d2158261d896092a9a481aa4acc43333647cc9bf93672eca4f1ca4a8b3f134a5cac7f58c15303e5d24944864f199a6894ace9432b44b310c9bf8bc526ce2ec481389992412488cabb9765278e666c4d2972b292a3facc48985923e62cfc60a981f2e923334d1298612c96118c14d918712d6193c36d80bb07926554c1c98c721f64a246d98da323ea357c75b931321ae3ec469095fd20ea482c807984aab3b338c48a959d21255cae4cb9495a92a209c4d28463053625ac36d83b11d3a5974b9592cd2e45666e9b393c72eca310c4d28da333363ba44ce937f178a2ec481389992412488c9c8985930c2357c59e97a72c964cf4b1894e1251236cc231829b230e49ac8fa83b1199a566cbc49853312a4f2cd129595283a0be427094dd2ed6610c7c08ce31f1e024ca1998f12222083cab94feb84d602ec23183c91fd662acb84599baeca4d9c9e389a533363ba61d89789133a09aca8c80bb24d64cf4b18989527965654a70941d09c25dacc28824f1dd1666e4cc90dd08c60ec4c2997890536566c4cb88bd12d2209c8c3926b133a4cf4b1898952b2a481ca70941d33361384bb599f120d63e0446c807d01265974a4195cd2d5652ec780921f342e3ba274ed99b08c60a6c1d8933d2c623a74bc0521fa026177c90f58aba67a546405d829b2c62481ca7094dd30a20b64c555895ac623c7274ece9d00626254ac853c7a6ce26649bf89a1278e02ec4cb90f52a5e41e4bb2552f934a26849e380bb132e23049bf8545018603049b389992eca0ec423192072a5e437448a90d52d220c447ef93711fa65c2cbc495472db25f9cd2b8f82aa5f4f1c05d899701824d9c4cc9765333654ba9e3c9a1278e5094c1b89a5324e5d949bf9367133243d44cb956d0c9e25ac36d831309ca24541d8829b08c60f8c25c96012d2206440c7930934f6582cb8e8fd3301e23bc9b78f312d8224ac95c8f832a424124b328e4b253a404cab39804b06f5d94a12899d2b2e2692c93d7652b2e269283cc99d2b2e2692a12d3c71b6650944d0936717622664bb28c4326fe2f1483c91f30db643d459f98c7324e6184621937f26ce26649048bc51762409c911957713424f1c83c90f5167e631cc1b985921de269423197650536368c8bd89151b6650941d88d5f17fe555473990fb1a6a61849bf9209178a409c9119577134243d459f98c7306e61648778ce12aaa635491d8da3134a265c36d999b09c264446908ccd2b8d39ce78e83e52d2269ec7395927982a607cba4992733364dfc4d090f5167e490ac93d0fb1a6a61849bf899924122f145d89027244655dcc1b985921de3384c6a923b182a368c4d290dd1abe6444690992717fe396496791a1222d39ce67098d50c9e1b6c4d08ccd1ce650ccc3c91a131e23484995895528725ecca2398710c7e498283cc9a520f26184621937f178a4d9c5d8902713324824911939130b243bc60b899d278e36cca128ce12eca0ec46af829b1b465124231933d26fe268448a90dd0762151446097891e3a4f2cbf3831126e25a447e9970b1fbe40fcaa39a572f19512659f98c72f4e2ffcc6a9835199a39cca199879341e512469095d324a141e64d2999b30c2310c9bf8bc526ce2ec481389992412488c9c8985921de5d94a12899d267a305c9e38db321f634d46708d5f2a5e265c59f826b318e5e9c83c8bff31aa48ec6d19645133a4cf49e55645ac8a3e2c8408bb1204e488c9c8985909be1384ccd899d134226641279111335e3fdc6905081a102526cc888d21199a535ab22d76508c6540423194dd1b46310c9bf8bc526ce2ec481389992412488c9c898592eca50949e3899d267a666ca97899704d641e414d84df09c227ecc3090ef21ba36cc4d098512c8a093c9f89111335e547c690895510365b34aa3915caa5f118c4d0891521ba0ec42a29a45290654bc9e5803d2faa1f8c84496ab2db6))) (q (ReplayFast.packedGroup 5 0x63c7bc93a12c86265c1cf948913420f0448a854521c2268c4aa89a508c663544d089151fbe35246a59147330a0d5c1ac886d0d7a529cb368f8723225072c6ad8d503da0f8c9469761099651649e289af1da2475c7fa829129c25e447c380991df2529caa3993710da5da2c6ad765074e2674d268f79132e13ac06297db13324dfca719643134224547ef8c43178a2ec4813920924464e44c2c8d3519c2333459e97a721c2268cb9894f131aa50cc68f92b523c24e844d28da31d66118c86e8997134224542a29a4529060644a71899d07b64b0422b94e1283a10a47c38fc122a6529a759cdb321ba1514d2294831d66118c40d8dc31b8a241c3b5975722ca57cc9be4eb3a6fe310c4ce976509d60314bed8b3d2f4e2f145d898c7204e26649049223272261647598c17256a484469e8bff1e114386bb280c5074e590c4ce8f79132e268448a8545348a13acbed899927420e7c870933d29c24554ab38955134a4f2c9b88fd3223e41b2ab3d765133a455499e94e109d60314bed8999074e3de4b218997134224542a29a4527420e7c87089a527964dc4ab38fd320da4d8488fd11f1122513a8aad33d29c20a3c06283a709d64e841cf83c12912063c0c881ed099645549e2916120a6629c22b82cb096e584ad26da4d134a635cbb280c5349a0e9cb2158d7aeca13acb0083e7220e0e9c062943d2c4e3f829fed3fd31ae4c6c90895f522223f24c039016a2c31124c539160b49b5d944ce84eb018a5f6c4cc90dd349a265c4d290a92eca267427580c52fb6266486e9a4d132e0e9c7bc50a9a0825804854961b2ff24fbc0f593cb13456936d2689a112d2209cc6d88910fc2551cb5595292c6a268c77c89a5270a539a7bcc4eb27424da2ab2d31b242255947bc8d4aaecb5d94371897f347a58144cc99112eca25fcd1e9605133211acb77817b04a26a1c01d95970dc60ec42df876323c619e484489a527ae64a4b6d903700fa543ac88c9a3322246349669960b47b26744d29597347a5d92acbd7650dc625fcacb9605133205ec4d293b11036644495f92a6ab2f565c4d253b1aeca25fcb02899913460ec414d93b0ab2f5d94371897f2b2e206cc8892bf07c6514cacb881b2eca25fc4d086e30b7e3fcc45488a5133a644426581ed2a0656cc9bf9a15122a19ac3b093a91d56404c3c1934732b657bc89794d52d9e0cac86c56cfa6fe268448a97650cd61b8c4bf991103da132cd0a881b0b7e4ea4809995b2bde4d1ca6a876107c64afc231960129c20a442bc96ceab2f268cd109596addf5d9486e96ef2099565eacb89a113324374af39088ab2f26744d19597267a118ca809206ab2f) (q (ReplayFast.packedGroup 4 0x4dfc4d090f5132e5d947bc8f5389d641047a99077330d3de64d0937f2b8643d44cb9765074e3de2ae1d5c32fda61dcbb257edab865fb4bb292192f062674ae181ed2fda0944bb284eb018a05ec125826d26fe52c4baf96e12a766a1cc2383f51da66744247900d1ff15e0eae1899d2fda5e0ca7157edaeca5fb4c3b95c2afdb570c4cc976509d65fb4a71d76526fe268448a94e3134219ac4cb97110b9a1f8c3f088912ed9570eae189a329c61b8cd3f55c3a9c65d94ae189972d8e2664d1089a4a9c75d9427580c5074e538cbed943d06460c9c4d291072c4e4352bedd76509d62674a719041074e0314bed899921ba268448a90272b860f0c04d97ed272a4da4b0d89a327ca668cb2d906f12aa3e14018887d110e224494787c31efe58ec2b89a6b2ffd409e621937f178a2674bb284eb018a5f6c5d8902713324824911939130b23334670977313422454a71910117fe093c12a973129e20e9cd268d3521ba305c4cb8b3d11821514c6397a7348a60d49cc9433341e5e8c4d284632c0252bcc7183e307ce36cc78e89a31a3e255440d8e8b1b4634f4a448fe11f0a00c4b558f7f24de5ffc2b8887d34d5522668f8ce109d60e7ca4483c122224ff4ab28d4b2f9a51dc7af96c8a9c75d941d3899d349a4dfc27580c52fb6266486e94e30322) (ReplayFast.packedGroup 2 0x4cd939d2aa24faa9ced3eb273a5d94c3b95c3273a5d94a4289a312aa13ac40d896b0db6251c820939d2eca03141d39642a73b4e744d2937f1342570c7bc9765132e43d40bd825109d63f2cb7084032a754e767bc817b2b865d949ce8f529ef32684ae1976526fe26647bc90f5273a265a7bcd5c31332)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8049008001000000080002000000000000800008024000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8049008001000000080002000000000000800008024000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8049008001000000080002000000000000800008024000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 74, 77, 87, 107, 157, 175, 204, 219, 228, 231, 234, 243] 0x8049008001000000080002000000000000800008024000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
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
