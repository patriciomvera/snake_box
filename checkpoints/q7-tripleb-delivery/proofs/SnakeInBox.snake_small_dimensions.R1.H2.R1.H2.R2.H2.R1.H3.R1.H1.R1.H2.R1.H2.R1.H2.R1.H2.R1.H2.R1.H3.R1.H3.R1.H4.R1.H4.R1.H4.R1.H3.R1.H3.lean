import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d239c728c9)) (.fork (leaf 0xe21b43582d) (leaf 0x145683286))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xdc5b1360)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xb215c2a853)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10e615266)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023f460881)) (.fork (leaf 0x20220430841) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xca15422843) (leaf 0xf55e3258)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xbf57723a)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12964b276)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21d432855) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xe6dc638a)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0xea15422815) (leaf 0x1378be)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xba1540e815)) (.fork (leaf 0x15e2444788b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x102dfe260)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xce595242)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x136e664ca)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 26 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 4 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 34 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 23 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 8 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fe3bc738af)) (.fork (leaf 0xde1ac2782f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x12781e)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba36c4e89b)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x113e2043e)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15623c45883) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xfcdf23e2)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xc6d8623e)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x13165b27a)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1021e43b869) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xeddd4254)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xb6565234)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x121e3c272)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x7e0dc17827)) (.fork (leaf 0x16625449883) (leaf 0x2b7))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10960b264)) (leaf 0x38c358670c818e30843046))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xd5da4246)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13be704de)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 28 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 6 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 36 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 17 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 1 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 25 4 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 10 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 39 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1da3946686d)) (.fork (leaf 0xda1942682d) (leaf 0x148689288))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xdf5b724c)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3344e88d)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xc214427811) (leaf 0x110e1a432)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x6604c)) (.fork (leaf 0x15224444809) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x12e8ac)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xc357f23c)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12d653278)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xee1cc2b837) (leaf 0x1498e2))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xe9dcc252)) (leaf 0x17e2e45b8b3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb255d2b8)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x11de34270)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x15e27c4780f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x105603262)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xd1d9c336)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1408d0)) (leaf 0x1ea3b4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 13 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 27 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(filled h 37 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 16 4 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 24 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 9 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 114 [118, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xe45c124e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ee3cc5b8b3)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1368bc)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x15222414809)) (.fork (leaf 0x19a2b44688b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xffdf825e)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xca58d240)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xd619431823) (leaf 0x13466127c)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f63cc6d87b)) (.fork (leaf 0xf61cc3583b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xf15db256)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xba56d236)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x125643484)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0xba15426845)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x133836)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0xd95ab248)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x14167b284)) (leaf 0x3d8770e81ce31853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 37 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 18 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 2 7 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(inc h 11 6 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 41 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c54869)) (.fork (leaf 0xfa1b43582d) (leaf 0x146685286))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xdd5b3364)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023e440879)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10fe18268)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x7)) (.fork (leaf 0x14624c41803) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xf7de825a)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc157b2f4)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x13c8c8)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xea1942a835) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xe7dc838e)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc738e3)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11be3026e)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x13e25c0f817)) (.fork (leaf 0x15e27c4788b) (leaf 0x185703604))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x103e00260)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x122894)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x137e684ce)) (leaf 0x1ea3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 12 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 27 3 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 20 4 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 15 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 38 6 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1021c436831) (leaf 0x14d693524))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xe35bf24e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de39c578a7)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xae15429843) (leaf 0x114e22442)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x14620c11803)) (.fork (leaf 0x15a2444688b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xb212422809) (leaf 0xfedf625e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xc8589310)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13365f27c)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1021e43a839) (leaf 0x14b866))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12b826)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xb8569236)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x13a844)) (leaf 0x1e636c69853)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x720dc1a833)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x2bf))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10a60d264)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x124898)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x13e675282)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(prev h 28 6 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 6 7 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 37 4 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 2 3 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 25 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 40 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1131ed)) (.fork (leaf 0xe21bc3384f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe05b924c)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1de33c5788f)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x111e1c436)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2102202402803004)) (.fork (leaf 0x1922a444809) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xfbdf025c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc4d82302)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x12f65727a)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x12a824)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xb4561234)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11fe38270)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x7a0d416825)) (.fork (leaf 0x14224446889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x106e06262)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x123896)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13ae6e4da)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 27 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 5 7 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 36 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 1 2 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(inc h 24 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 39 5 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e61cc31833) (leaf 0x1478de))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xe5dc4250)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1a233c668cb)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xba1642a845) (leaf 0x117e2826c)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x13a2340e80d)) (.fork (leaf 0x19a2b44888d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1308b0)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x121812)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13f84e)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x2023f4768bd)) (.fork (leaf 0x1021fc3b83f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12c8a8)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xbd5732e4)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x13b846)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xee19c2b847)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x10d613266)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xdb5af24a)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x142e7e284)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 3 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 26 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 12 3 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 41 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d239c72869)) (.fork (leaf 0xda1ac3282d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xdcdb2362)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xf61cc35863)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x134838)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x5)) (.fork (leaf 0x14622c41803) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x12d82a)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xc05792f0)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12a64d276)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf21d42a835) (leaf 0x1488e0))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xe75c738c)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1d239c728e3)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11ae2e26e)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0xea1541a815)) (.fork (leaf 0x19e27c4888f) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x1035ff260)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xcf597242)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1376674cc)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 34 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 15 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 30 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 8 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 38 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1de39c6786f)) (.fork (leaf 0xde19c2782f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xe2dbe24e)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da394568a5)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x114621440)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x11620c05803)) (.fork (leaf 0x15626c45883) (leaf 0x151872))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12f8ae)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xc758730c)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x10218428821) (leaf 0x13e8cc)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1021e43b839) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xee5d53a8)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x11b806)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x122e3e272)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1622b41882d)) (.fork (leaf 0x16626c49883) (leaf 0x2bb))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x109e0c264)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd65a5348)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1418d2)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 28 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 6 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 17 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 25 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 10 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0xe21bc3584f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xdfdb824c)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x17e2bc4f88f)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0xe214427811) (leaf 0x11161b434)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x7506a)) (.fork (leaf 0x15226444809) (leaf 0x14f86e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xfb5ef25c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xc3d802fe)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x13d84a)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f23dc798b7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xeadce252)) (leaf 0x1722dc59837))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb355f2bc)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11ee36270)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1422741081d)) (.fork (leaf 0x14224447889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x105e04406)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xd2d9e33a)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x13a66d4d8)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 13 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 27 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 16 6 (by decide))⟩,(up h 91 [92, 89, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 0 7 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 24 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(prev h 9 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 39 4 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1e61dc39853) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x128820)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da394668c5)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x11762726c)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15a2744888d) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1005f93f0)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xcb58f240)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x134e6227c)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x10ea1b)) (.fork (leaf 0x1021f43d875) (leaf 0x14c868))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xf25dd256)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xbc5712e0)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x126645274)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xbe15c27847)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x10ce12266)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x12581a)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x14267d284)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 29 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 37 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 18 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 26 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 41 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1da1b43584d) (leaf 0x144858))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x12689c)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023fc4087f)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xe214427849) (leaf 0x110619430)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x4e01c)) (.fork (leaf 0x18628c41803) (leaf 0x14e86c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xf8dea25a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x11e88c)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x10915d) (leaf 0x12c651278)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xf21dc2b837) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1298a2)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb155b2b4)) (leaf 0x1ba2f44e88d)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x138840)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x4207c0e81b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1568fc))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x131832)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xd159b244)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1386694d0)) (leaf 0x1ea3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 27 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 20 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 78 [70, 94, 110] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 9 4 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 38 7 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2023c4778ed)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xe3dc024e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1622bc568ab)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0xae15429813) (leaf 0x115623444)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x12222408809)) (.fork (leaf 0x15a2744688b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xb214424809) (leaf 0xff5f725e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x120890)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xce19431823) (leaf 0x133e6027c)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0xfa1ec3583b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xa611421803) (leaf 0xf05d9256)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xb956b236)) (leaf 0x13e25c4781f)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x124e42274)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1722dc1c837)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x10ae0e264)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xd85a9248)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x13f677282)) (leaf 0x1d239c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(prev h 28 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 37 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 18 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 2 5 (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 33 3 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 11 4 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 40 7 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e23bc678af)) (.fork (leaf 0xde1ac3382f) (leaf 0x14585a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xe0dba24c)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1be35c4f897)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11361f26a)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2402803004003004)) (.fork (leaf 0x13623445883) (leaf 0x150870))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xfc5f13e0)) (leaf 0x3783f0600bd1742d05603c))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x11f88e)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13065927a)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x2ec3d83f0780ee1c833036) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xecdd2254)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb5563234)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1398c2)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x15a29416825)) (.fork (leaf 0x1a228448889) (leaf 0x2b3))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x1328b4)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd4da2246)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13b66f4dc)) (leaf 0x1ca31452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 28 3 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 21 6 (by decide))⟩,(low h 94 [93, 96, 90, 86, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 27, 123] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 17 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 1 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 10 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 39 6 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xea1cc2a835) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xe65c5388)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be36c678cb)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x118e2a26c)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19a2744680d) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1025fd260)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xcd593242)) (leaf 0x1131a5)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x13666527e)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2022043c841) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xca12422843) (leaf 0xf45e1258)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x11d80a)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x128649276)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xde1ac2784b)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10de14266)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xdbdb035e)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1438d6)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 23 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 17 1 3 (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 34 3 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 26 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d239c728a9)) (.fork (leaf 0xda1ac3284d) (leaf 0x145683504))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xdcdb224a)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x20238440861)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10e615428)) (leaf 0x1b633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023c460881)) (.fork (leaf 0x12622c41803) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf5de4258)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xbfd782ee)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x129e4c276)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf21d432835) (leaf 0x148860))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xe75c7250)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f63cc6d8d3)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11a62d26e)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x13a2540e815)) (.fork (leaf 0x15e27c4888f) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x102dfe3fa)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xced96242)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x13766727e)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 26 7 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 34 6 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 30 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 8 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 38 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de39c678af)) (.fork (leaf 0x1de1bc3584f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xe25bd24e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c4f89b)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xe214426811) (leaf 0x11462126a)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19623c45883) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xa212423809) (leaf 0x12f82e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xc758723e)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x13e84c)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1021e43b859) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xee5d5254)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xb6d66234)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12263d272)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0xde19c17827)) (.fork (leaf 0x1a625c49883) (leaf 0x2b9))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10960b414)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xd5da4346)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x141852)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 28 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 17 6 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 1 7 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 25 4 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 10 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1da3945686d)) (.fork (leaf 0x1da1b42682d) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xdf5b736c)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1da3345688d)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x11161b268)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x6704e)) (.fork (leaf 0x19224444809) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xfadee25c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc357f2fc)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12de54278)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23dc798d7)) (.fork (leaf 0xfe1dc33857) (leaf 0x159eac292))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xea5cd252)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb2d5e2ba)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x11e635270)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x19e27c4780f) (leaf 0x15787e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x105e04262)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xd259d338)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13a66d280)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 13 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 27 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 16 5 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 9 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 39 4 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xe45c1380)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f63cc5d8b3)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x116e2626c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x19222424809)) (.fork (leaf 0x19a2344580d) (leaf 0x153876))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xffdf83ee)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xcad8e240)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1346614c0)) (leaf 0x2023846f8dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xf1ddc256)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xbbd702de)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x125e44274)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xea1942a845)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x10c611266)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xd9dac248)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x141e7c284)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 29 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 37 6 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 18 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 3 3 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 26 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 11 7 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 41 5 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e23b4728cd)) (.fork (leaf 0xda1ac2682d) (leaf 0x146685508))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x12681c)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023f44087d)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xc214427849) (leaf 0x110619268)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x87)) (.fork (leaf 0x18624c41803) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xf85e925a)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x11e80c)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0x12be50278)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xf21dc33857) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x129822)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xb0d5a2b2)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11c63126e)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xee15c1b817)) (.fork (leaf 0x19e27c4788b) (leaf 0x15687c))) (.fork (.fork (leaf 0xda14426845) (leaf 0x103e003fe)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xd0d9a244)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x13866927e)) (leaf 0x1ea3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 27 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 20 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 0 2 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 9 3 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 38 7 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x114a27)) (.fork (leaf 0x1021c428831) (leaf 0x14685c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xe35bf37c)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee39c5b8a7)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x11562326a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x18620c21803)) (.fork (leaf 0x19a2444688b) (leaf 0x152874))) (.fork (.fork (leaf 0xd212422809) (leaf 0xfedf63ea)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x120810)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13365f4bc)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1021e42c839) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x9611421803) (leaf 0x12b8a6)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb8d6a236)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x13a8c4)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xf61cc1d833)) (.fork (leaf 0x13a2644a893) (leaf 0x63e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10a60d418)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xd7da8248)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13ee76282)) (leaf 0x1de3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 28 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 37 4 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(finish h)⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 25 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 11 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 40 6 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e23bc738af)) (.fork (leaf 0xde1ac3384f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe05b9370)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x17e2dc4f897)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xe214426849) (leaf 0x1358ba)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x610a212422843084)) (.fork (leaf 0x11e23445883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xfbdf03de)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x11f80e)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x12fe5827a)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14a864))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x12a8a4)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xb4d62234)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x139842)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xda19416825)) (.fork (leaf 0x16228448889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x107607262)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xd45a1246)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13b66f280)) (leaf 0x1ea39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 36 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 1 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 24 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 10 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 39 6 (by decide))⟩,(up h 114 [122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xe65c5250)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ba36c668cb)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11862926c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0xda1341680d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x154878))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x101dfc260)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x121892)) (leaf 0x3482d0560a814a28842024)) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0x13f8ce)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2022043f841) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xf3de0258)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0xbdd742e6)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13b8c6)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xa213c2684b)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x10d613424)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xdbdb024a)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x142e7e4fa)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 23 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 82 [81, 84, 86, 90, 66, 18] (by decide))⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(prev h 3 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 26 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 12 4 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 41 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1b43584d) (leaf 0x145e84506))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xdd5b324a)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023c440871)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1348b8)) (leaf 0x1ba3346288d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x85)) (.fork (leaf 0x18622c41803) (leaf 0x168eca592))) (.fork (.fork (leaf 0xca15424845) (leaf 0xf75e725a)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xc0d7a2f2)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13c848)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfa1d42a835) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xe7dc8250)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ea3cc728e3)) (leaf 0x1ba2f44e895)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11b62f26e)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0xbe15c0f817)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1035ff3fc)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0x122814)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1ce1a433863) (leaf 0x137e6827e)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 12 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 20 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 15 7 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 78 [74, 94, 110] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(prev h 23 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 49, 115] (by decide)),(inc h 38 6 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de39c5786f)) (.fork (leaf 0x1021c436869) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xe2dbe37a)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x17e2dc578a7)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x114e2226a)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x12620c09803)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xa212422809) (leaf 0xfe5f525e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xc7d8830e)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x132e5e27c)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1021e43a859) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xeedd63aa)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xb7d68236)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12363f272)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1a62cc49883) (leaf 0x2bd))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x109e0c416)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x124818)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x13de74282)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 28 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(prev h 6 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 37 3 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 17 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 2 2 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 25 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 40 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x10e1ed)) (.fork (leaf 0xe21bc3582f) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xdfdb836e)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be33c4f88f)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x111e1c268)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x79072)) (.fork (leaf 0x19226444809) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xfb5ef3dc)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc4581300)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x13d8ca)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0xee19c2b837) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xeb5cf252)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x11a804)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x11f637270)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x14227c1081f)) (.fork (leaf 0x16224447889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x106605262)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x123816)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x13ae6e280)) (leaf 0x1ea394628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 13 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 27 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 5 6 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 16 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(inc h 24 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 39 5 (by decide))⟩,(up h 114 [122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e638c698b3)) (.fork (leaf 0x1e61ec39833) (leaf 0x14785e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1288a0)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1de39c678c7)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xea15429845) (leaf 0x11762744c)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xba1340e80d)) (.fork (leaf 0x19a2744888d) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x130830)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xcbd9031e)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x134e624c2)) (leaf 0x1e639c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1021fc3d877) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x12c828)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xbcd722e2)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x126e46274)) (leaf 0x1f637c6e8db)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xde19c27847)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x10ce12422)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x12589a)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x14267d4f8)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 7 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 26 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(prev h 41 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1da394668ad)) (.fork (leaf 0xe21b42682d) (leaf 0x1448d8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xdedb624c)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x17a2b44e88d)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x110e1a268)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x5702e)) (.fork (leaf 0x13224444809) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xae12423843) (leaf 0xf95eb25a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xc2d7e23c)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x12ce52278)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3cc72875)) (.fork (leaf 0xee1cc33857) (leaf 0x149862))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe95cb252)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb1d5c2b6)) (leaf 0x17a2744681d)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1388c0)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1318b2)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0xd1d9c244)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x140850)) (leaf 0x1d239462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 13 3 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 27 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 16 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 0 4 (by decide))⟩,(up h 78 [70, 94, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 24 1 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(inc h 9 5 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xe3dc037e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3cc5a8b3)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x13683c)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1322240c809)) (.fork (leaf 0x19a2744688b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd214424809) (leaf 0xff5f73ec)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xc9d8c240)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xd619431843) (leaf 0x133e604be)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0xfe1ec3583b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc611421803) (leaf 0xf0dda256)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb9d6c236)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x125643274)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x20230440841)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x10ae0e41a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xd8daa248)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x1428d4)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 37 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 18 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 2 6 (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 33 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(inc h 11 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0xfe1bc3582f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xe0dba372)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x14227c4e89b)) (leaf 0x1b62744d893)) (.fork (.fork (leaf 0xc214426811) (leaf 0x113e2026a)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x640a813024043084)) (.fork (leaf 0x15623445883) (leaf 0x1508f0))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xfcdf225c)) (leaf 0x1141bd))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xc658523e)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x130e5a27a)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x10a177) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xed5d3254)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xb5d64234)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12163b272)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xea1941a825)) (.fork (leaf 0x340580a012223846010) (leaf 0x2b5))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x108e0a264)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd55a3246)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13be70280)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 28 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 21 7 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 6 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 17 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 1 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 25 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 10 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 39 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ea1d439835) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xe6dc6250)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba36c6a8d3)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xea1742a845) (leaf 0x13783e)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xde13c1780f)) (.fork (leaf 0x13e2444788b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1025fd3f8)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xcdd94242)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x136e6627e)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2023fc60881)) (.fork (leaf 0x20220438841) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xf4de2258)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x11d88a)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x128e4a276)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1a233c2884f)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x10de14426)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xdc5b124a)) (leaf 0x1de2c4578ab)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x144e82286)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 23 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 8 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 19 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 34 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 26 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29d2755ce4914e53aa67248a709d4f39245374ea59c9229b2726ce4d14ad3a8e7268a549d4339345294e9f9c9a294274ece4d149d3a6e7328a469d33393c4f84e979c9e27ba74ace4f13d93a4e72789ea9d23396c4e74e559caa26fa747ce551379395e72b89b09c97395c4d74e5f9342397c72589929d1b397c4c74e8b91161b82744c8870b753a1e444808e9d0b1dfc49e87829d071d7c3d0877c9d03223c30a89190c2539fe298886f0d1939f62e286129cf7224c20d829d05e539e62c98595114539de36388010fc939d636388010de539ce5bc8b7b1ce31b7c14f88929cdf2d6c7158b5c9cdb1d243a688a29cd7061c4474e69911217440a24e4784ae097444785cf0cd13906713876900ea01ba721c89105c234541744e51938e02044e44e4d949638a45264e4994d217445354e4594b2237452d4e5394ee38c453c4e63946e28d450588d51419399e06f8a209ccb39945188a211cb2399472e8e4f1462399c4f089f1140639947278e5b1462399c5198a191436282c50689ff13de398c4ef4e5993ea234c4fb4e679442275c46489d89ccb39947338e4f13e639744f28e5913aa39544e28e531c8a39247268e511c8639046748ce712a9390672089629c87390c4b84e519ca225ea726ce4d1311392672489989c8b39144d44e539ca626da733ce4f1cba396c72a8e57140e28244fb89f113c2278c4ec89d1137e26c47338e4b1c8e26444c9898d130236f44bf4e67934215a44ce4e659c9e397472d8a1d143e282c5068e61140627c44f18e63939e271c46189c89cc3283450589f511a227da72fce5f12fa38944bf4e5f9c8e2602727c9e71c5e27a272ece5b1cb2274a72dce5b1cba393c7258e47134626944ce8991132626344c08dbb12fd397672b89b29cb739544e04e599cb2395c72989b49cb339544e14e57935638b44d64e559372389c4dd4e539c8a393c4d34e459c9239144cb4e499c9a39244c34e4d9ca239344bc4e519ca2394c6738ce512a5394e72089609ca3390c4b74e4f9c8a392c4ca4e459c9239144c24e499c9a39244bb4e4d9c9a393c6728ce312a1393e720895e9c9b390c4b64e4b9c8a391c4c14e459c9239144ba4e499c92392c6718ce1129d392e720895c9c93390c4b54e479c8a25cc7238e4919be33744a54e499c822562723ce4312cd39167228e4719c2337c4a64e479c82256a722c9691c8722244b24e41910a255a71fc009121a002a71ec0091216002a71dc0091212002a71cc009120e002a71bc0091206002a71ac00911de002a719c0051166001a718c0051162001a717c005115e001a716c005115a001a715c0011156000a714c0011152000a713c001114e000a712c001114a000a711c88b110e227a710c889110a227270fc8871116226a70ec8851112226270dc00b1106002270cc00b1102002270bc00b10fe002270ac8790015384e43b800a9c2320b40054e0f8f66002a706c6f1000d382e37780069c131bb40034e078dd6001a702c6e9000d380e37380069c031b940034dff8d7e000a6fec6bd000537ee35d80029bf31ae40014df78d6e002a6fac5df000d37ce2ee80069be3176c0034def8bb2001a6f6c5d7000d37ae2ea80069bd3174c0034de78b56000a6f2c5a90005378e28880069bc3143c0034ddf8a1a001a6eec50b000d376e28480069bb3141c0034dd789ce000a6eac4e50005374e27180029ba313840014dcf89ba001a6e6c4db000d372e26c80069b93135c0034dc789aa001a6e2c4a50005370e25180029b8312840014dbf893e000a6dec49d000536ee24d80029b73001c24c80049b6f001c24b80049b6b001c24a80049b67001c24980049b63001c24880049b5f001c24780049b5b000c24680009b57000c24580009b53000c24480009b4f000c24380009b4b000c24280009b47000c24180009b430024240800a9b3f002423f800a9b3b002423e800a9b37002423d800a9b3311e40044d9788ee00226cac4750011364e23580089b2311a40044d8f88ce00226c6c4650011362e23180089b1311840044d87885600226c2c4290011360e21380089b030e940044d7f874600226bec3a1001135ee1cf80089af30abc0024d77855a00126bac2ab000935ce15480049ae30a9c0024d6f854a00126b6c2a3000935ae15080049ad309dc0004d6784ea00026b2c2730001358e13880009ac309bc0004d5f84da00026aec26b0001356e13480009ab309940044d5784c600226aac2610011354e12f80089aa3056c0024d4f82b200126a6c1570009352e0aa80049a93054c0024d4782a200126a2c14f0009350e0a680049a83052c0024d3f8292001269ec11b000134ee08c80009a73045c0004d37822a000269ac113000134ce05180049a6302840024d2f813e0012696c09d000934ae04d80049a5302640024d27812e0012692c0950009348e04980049a4301b40004d1f80d6000268ec0690001346e03280049a33018c0024d1780c2001268ac05f0009344e02e80049a23016c0024d0f80b20012686c0570009342e02a80049a13014c0024d07804e0002682c0250001340e0028023000d34060028021000d33fe002801f000d33f6002801d000d33ee002801b000d33e60028019000d33de0008017000533d60008015000533ce0008013000533c60008011000533be000800f000533b6000800d0005) (ReplayFast.packedGroup 6 0x224415a82e0a04738ac1948fe4a043108c41288929cbf224417488b705c93a6e0c6888e9cc3223406d88b701ad393e2818ef29cbb12c43884e5b8a0615d2732c88f0b9e3e3a74bc131048a05b274cc2f91125393671284a69a7b34f46b38e1c9c930da41b288a09ca72f3c18c8bd09c8b1e0449f877ca03b40747228e531c923a8c5338e4d1d323a5c7328e5b1cba393c5238a35149227d47308e9b13ee27d451b8a35138e272405b853911193a6e4e789e31d3627dc51b856313b13a6e4f889df13de281450c8e6714593a5e74b89ff1d36398c50a4e999d36398c74c8a19145e39945244e45950a2a3a80ecaa1153e40747228a90a03b3a8c5318eab1d66395e5428a8c9d473a8c72b8e55145e407474c8a1a9caf291472a8a291442290c51b88d71469395680e8a17142a398480fce9513f5407674a8e9714013a5674a901d203e395472b901b1cbd407e72889cca03b3ffc4ee501ba036266c269899ca037224c80d899d09a2266a80dc88f133a01444cd5019969a38d45a75017970e38cc5c45015972a3e7c5cb5013986e3d3461c5011a022323c4088c8ca02322446468413191d403e6568fcb19553a466658e3d199940366698e3f19a93a6674b8a051d323ffc72e89e09d2f3a5c8068e511d2140367ff89dea0173c1c70f86ff0ef940262e786a50cdd401e09d819303194016447819700863b82801cb05043a2c1a800c8971e423c1c41c4fff93ae14144ec4ffd946a28dc2d385a11c453c262e786a51e113fee03b806e9ff30ca413f834c9fef1e4c44b88390efe3fd637e8f209fe7224437e8793095e1c427f8c8971082210c3b28f209a83223c0c38d4103113fbe16f82db06993fb644884bb0f263cda7f5ce231c5e38827f4c3af05020f127f3c897109a18bc4204fe5852e0afc13c4fe3912e1d5c7e14fe18e023c627efc4f10c9d3f7628a84ad094d3f6e192873f11213f6663a83e518ed3f5e0da88a09bd7223c7c78deb0c213f56193831d1c413f4e0438e209fa3225c41c894110813f3e205816e9f9b012c1794fcb909e10fc44b4fc98af237647e3c5851c453f160dc81bb1c393f0e42587b710853f061ff840711413efe2ae888c9f7b23140f24fbb8252064c0b94fb9840e04a40f34fb7807203727dacec71c4200d406e4fb3888a082c0f14fb191220ffc18d82e89f5f081c0dc812103cd3eb61ef83e11c413eae05780b11c393ea61dc83b71c393e9e773836506d235340b98fa5880210244504fa391263d3417e4fa18e8e1d447114f9f912a1c0c16188929bb315e46ec85749f3b3afc1714f9b841238827ccc07f01a53e5e2d185a511453e5640187ff0ffa2004711859d0b3e228a7c9cc75100a31da7c8c2c307f53e3e306888e9dd3095c7744f8d911e224c7ab84211e720bcc0c38d6d1f1735047104f078ece3c1a7c4c6fb1c3d3e1e3b28f869bf722446fd8f878df61dfa7c2c51f0ece1dfa7c1c67d0cee228a6fec41b1bf93d4e3c98f529f0311241a24f7f91c2062a7bec68111453dee17b88929e971eac7a54f79957a2b4a7bbcb05041a2c1a6fec29d05fd3dc62e68f709bf722446fd8dfd0e213dd635784ff0c823ca2791c8551e453c362758f0c9eb31e4c7ac4f73911e3c744718ee09ee3217476c8f6f8fe624dc3fb4f6d8b6616b27a5c6b51e953dae64e8e39193d3d763c98f5c9ed31bdc3c24f67981a0db46074f6598ea31dc40388091c453d8e5f68bf89ec3310c71b8c449eab32dc7aa4f5f8da6388a7aec5190dee1e147adc9431e313d66292886f0dee1e027abc89308420bda71dce3b19813d5671d8cbe9ea711cc28c875f0f053d4637b88929e9f1ffc3fe88a29e9b1ec41cb88929de3178c2e58ef09e9721ac43e4f479e8e15ea7a4c60704a23c6a7a3c9150af93d163f889490fe93d0e28984e89e83224c21082f89e4f218c7934f3f8a4a21bc3c14f3d9e72225279dc34911e60d2a79cc88f08423b8279bc8910e2224e43874e3b997638ec65e4f358b9e1fba799c6af1e513cc63c98f189e5f11cc3c986f71e313cb632286431c3d3cae76c88389e532174793c5cf0ccd3c962ba891f0aed3c8e42c88a29e43190431f8e1e9e233c444464f1f911a1a5428b85569e3b063c4474f1b8ce224c43344f198a323c5e3d487809e2b1834496860e9e271ce439d88a29e23155c48f85549e1f1b2442587e09e1b1d9c320851f09d13c2e3af87a10f0d3c2631e885d0ccd3c1e3b28e1e9e0b224c78188f705ed3c0e17d88929e0318f444b4eff84ae08d277ec43b112d3bee44687930a4a155a77cc3a907f53bde15b82b31c393bd64478143083a39aa766c2bb1d993bce42f86669de338a431a85b10b593bbe428883a9ddb223c2e5860c9dd706dc11a4ee991d608d2773c36b06ce3882772c369089a0d72771c5e31d953b860c4888e9dbf38fc435881f10ae21f276ec72d126e1cc276dc8971082250c41e4ed98f861f1470f4ed78e7a1cdc7114ed590b6225a769c55b11193b463ce87a311453b3e2af888c9d9b0ae470e4ecb8b961f142d64ec9911e185449486109d8f03d407b8e209d8b20043f14ec386660cc470e4ec18e5e224a75fc301060e388275eccdb19d539be7378b669d7739bc5b24eb99cde2d8a75bce6f16c13ad67378b5e9ca7394c5414eb39ca62a02758ce5314fd3abe7298a7c9d5b394c53d4e499c92)) (q (ReplayFast.packedGroup 6 0x43ac56a4e9d9d4a3a7455f4ea5a0363a94555501b9d5a406c54b512799de33b4712804b1dee00a2713ce27015e01d40e5806e9fd70c9c3a08743063a3faa81ac61f035640d27b8cda91b4a3dc2786ce2709ee3c32892c82b0b79448e4158818a01f21d43674e9190ea205a808c39d07193a561ce80909d573aac74a4fff9d5628947ff901114793ab67558ead1d22289a7b5cf6b201d43de87b900ea24331c4640511f98e631fa88ecc7118fd446e62c8c66a23331646325117984e392a88acc091835444e6058c18a223302460c510f97da2fea886cbcb17bd442e5e68bdea2132f2c5f05107979a2f82882ce9f176939be5958e6ea2072cb4737510196062c5a87fcb01162d43f65818b189d472b6c576501da03a2b2a750d01d15913a565128eac9d573aac74a89fc9d5727e45094ebd99863af2759ccc3198d43ee87d8ab29caf43ec558501da1f6407455a4eaf9d5e2a6287dd0fb1cae3acc7558ea11d46299287dceaf153943e67578a9a9d7b331475e4e3b997238ea807cca9201d415665390549ed7322c7b550f799123daa746cc871d19404e6428e8c9c9730d47254e8f98663a3a7b0cc311ec2404c61e4f619ec23122818cbbd1ce740545d34e9f96ee3a7a753cb751d4d3aa65b98ea8a02f2dbc75850159d6a405480b8b6d1ce62df280bd0171715405680a8b989cdf2cf47374ebb96763aea75ccb391d71406659a8eb69d6b43d475a9019166640c45a15019a0322d4287acb1d21e72c24878caf321df2b7c876cad121d72aec74ecaa71d4b406c5494ead94763ffa80dd01120363ab47528a5d14723a7280dca85150d40465118e9193f2283a749c98d1d2540364c58e929d7b3af48068e9119a140368068cd89d7b3af48088e91199d40468068cd69ed73dac64d901119253dae7b58ca29d1b3a3464c901119213a367b58ca09c97392c8098c409c973d846264e8f9d1e404c61f4e8f9ec2312a728ce51202630ea728cf61188d3a7e74f8e511ce62e12728d01717253a7e80a8ba09d4f3a9c74f8e7317053a7e80b8b909d4f40545cf4ea99d523a9c7398b809d4f405c5c74ea9a02a2e72758ceb11d5239cc5bf4ea9a02e2e32758d015173539be7378eb120622d2a758d01916b13aee75d8eb120622d22758d01916ad3ae675c8eb120622d1a758d01916a93ade75b8eb120622d12758d01916a53abe7578eb11d4229847544eaf950a2a2a7ffcfff1d5e3a9c74f8a5e9fff2a145444e939d263ffc7288e8f1c963a3480d50e980762232873cc952042325a872c7c10b6a18d484250e39c5a188c73c84c309bd3d263048f48a1c338a409e811ca1bf08e409781e4a1bb38ac37f86d90d81436e713807300dd3f967158fe49f7b081c0948fbd1f713f767128fdc9edb38a47b64f959c4e022c0374fc39f86225a7cbc7fd0ffe3e5c7ca50d99c4e01d4196806ea1af38a409f811c9e9738fc7a54f439c4e3d0a86ac2b5057a3a0c4494e4784a6391a869c23b1dd539d67198e74a1a3225c42687bf10753b2e7148eca9dc738a477150cf8c3e06ac51b8a350b22162c81a8107111938e620c8e3907c60c3421650cd86be23e41b04ffb8166389c044832d03823fea865c363118e0d72864c77f12461e1a863ce3107c204ec0c9812b02b943160b788d902e1430e35a8e3f10521ebc43e4ef18f8a3bc2860ce2f014942fe309888ea17b38ac36050bb8e56224a85cc0d7111942de2ab888ca16b15644464edf8f4e3b7a743c5051d0d42ce7158278a16338b426f50af9c6e1ed2856c719112142ae38b88909dbb3b7444950a98e66224a853c72d11254296714811ca14738dc1d350a19c62178284fce2700dd4276068888ca137036c446509981a6223284bc0d51119425606c888ca1270b8444850919c4a00a2847c18b111d423671982b0a11738c40ae50899c5a019a843c3fb1129421671485ac9c6b38d4133508385ea224a840c2e9112141fe1738890a0fb0b8c448507b8e1e224283cc711112141de71e887aa0eb1c54448507385fa224a838c2f3112541be41e8896a0db210444b506b9c7e21f2834c839112d41964218896a0cf20fc44b4e599076225a80fce2709d1414e1f183e711413a867509053147e290451b8a351cc6407c8298a3f146a162c51b501f911a03f45108a251422407c72ac9f50a6627da829d0531caa288472c8e551442419c8299065203e284c4fc8e931ffe39447478e4b20363a344c588b91319419e72a8a2120a622345068a1120ca407a72cca0b1422396480f506593ea02b44fb50638f1e14947425061857e0b0470e505f912e217431e8fd0a0bb1df449d8782a0b72adc30e8ab8a0b30ec470e50579c4a1be426684a69cfb223c30c8e7c9bd7223c7648deb0c36388a80dd01b133d395672a8a28a01f403c6585055a01e32ba829ce551455394672889ca9fff3ffc4ed5051912200dc68d82e2a09f183c447504d8e262242825c1e311be079a824c12d1aa20792823cbcf06122f42822cb050cea2c1a821cc0d0ee6303a820cb050cf62c1a81fc7931f0e1dfc37e8e1ea07b1c5c25e803b111940ee44784cf103a3e3a81cc89105c235c417150379f3e1dfa81ac6230366388c819ce331c4140c65a086b3167d40be5898b0511da2c1a816cbcf0e7e2f42815c5050116199a814c2e51121409e44680d3119a0342812c7910f1a) (ReplayFast.packedGroup 6 0x3a72752ce9323c23a92756ce9323c23ab2755ce9323c23aaa875ce9323c243ac57d4ea39d423a8a873d0e721ed3dae8738f6a9d1b439c7465013a1ce404a88dd2092235446690491189d1f477c7474e4ba3be30a472552b3a4123152958d20918ad4abe28e85211c3d4ab63cc9076a557050485252a984a6434a953c52b0ece1df2689c16d1a2605ca952cdb309863f22951c7770eea4192950ce2322ee1b4c3fa529f847e05b294ed095116a42e294dc41d027e39aa837c85d109641ba94ccd731c413fae5e78feb17a14a5e0179098a52b2c1410d8b06a5270dbc1b988a0a5232244183803520fd4a3e03f844906854a3644b863d10be41a2945c85d0b9e19ba944ca370b1628d27ffcbef1ece3ffa943d1770f6e3dba942c1310b72079a941c4730f054a068f08e931d4a3de474e905b154949fe11f8234a4fb49e483e527b848a426293cc303060a228293bc7a10f1149d637e878d0efd49ce25f84a91c9949c644a840b210d49be03c820903cd49b6446803907063e62935c88f04a249a60a18e9aa3df11248f7526784a208d2932d04724c72f0c930cba31759497e5eb8bd9208e2e8c897525d9c7641547aa9258a4b713e4335500d9e9a1ea4838501d88422252750ce931d4240748fe8aa2a03b395c80e5209989e1ef46284e9394b204c452d50e7a1ce22528f0d1e11d26482444684bd20194786448900d007a3a4a8e8d1d123c222428efcc2d1856477c911888ca4b3332475e52578a5613fc80f52558a5e13248c75253911a02c411f802d2131494682d8a90a49f00b4926c405249704bc0b65249808200ac848524786fe0e1c45051678326459a8cfd14321913ba60558ee8a3ff47fc8cf8e20a48b1414281835ca4873d343d28362a48314bc2648e4ca47f0a541b390caa47b28dc07e8a349c0f381c3fb523b809a1ea444952398d861f8291bc52b0a5e387a91ac04b246700b484852318b0e162445151bda37a2232917c08109ea3cea916ce23098a3f22915c58309f215ea914c02b007e4242913c891215642b425e881102d93d0e27f8f429c1341347049078a44b0a6485952238f360e1444852218062424290fc5031e4948760458e269e2b3c5444751d38106474a703ce070fdd486e2c7858d1145473e4488ed7239e388a90cc8911dae388c36390aca0df1edc83751dda3ba42b290bc30f1c41485630c8e22a3df01fc8f752138ba219ba908cb050cfe2c1a907d05b154a3ada7ffcbf31cc730046094eab9d56398c7ff520d807612ec84c520b821238d2904d00d00763a4a903cbd7240b2eb45e15203956e189c55c5201a172344484c51ff80f60dac79d51fd956e066c55c51fb981a0dd460751f99c42456c01991a0a3ef1a0c7114dc9911e39942e78dc8a3eb2adc3118ab8a3e72be48f8cadd15c947be09781dea3db2c143418b06a3d704247104ded8cda37b433351e9899215d28f3c1c9039638728f2c1bf038238728f1cab70c3e2ae28f0cb690d962daa8efcc2b071230b28e4c3dd239137266e490bea3bb244c85551db946e28d48ecc107021a38828ebd0851c3d47566028c16a3a701c484f51d196d20a2c5b551cf8d8e41d28e6c5d10ccd472e6308c6d18f547261ed88a09dd308fc77451c784b222828e2c5e30bce387a8e1cae515f14706276901e9be31f846f887e89bdf12ac7264df59bea37bc33751bf8afe24742bc51bd896e16147df51bb8b0613ec2bd51b9912212ec4079078a36f173c28188630ccd46d634a91a2a3671a448c8868ca3631e2c3cb8f4ea35f22442058039212546b670f91951c9946ae337866d0b8613e476b51a98b8e19ba8d3c505011215d28d2c6912347179434651a182de236c0ba519f850e0d9c1a651499dae19f48a4519d8222043c450519b89f2160c2c05199911e208c7325197895e39328cac5ef0bda387a8c9c505011a15d28c8c5eb0bd2387a8c7c4b11c9946361d683ab1c39462e0919189827e42928c3ce311dcd46162f48f6ca153388c76b86d32151460e3f38e0b0fc146063dc87bb1c3d45fe36190bca2fb19c4495866ca2db1ee48b6517b88a2116c8345179833a068c7735177900245d64018e22a2e7065c01b90c4a2e323141a54f7f911e3dfc770516f887a3f2c72c516d8d8a437282cc3af20b13e6644682451f3145ae13f90b2a2d30a6c8595167825605ca8b2cf3b22c205ca8b1c281216545860c981971dcd457e09e90a4a2bb1044097816ca2b7064c0cb8e20a2b301fc1a2515791220a242089092a2ab1c2438587e0a2a70914091816ca2a300bc848514f8a52407a8a6c911111a00ec8a1807f2131452e3df87c11c3d452678986771dad451e3df86d7217945160e3812303bd450e1c287951121450610d81dca27f1d1c89ec3091121425e446909b1182425a89dc403056a421a89cc88d020e01ec85c4e5198a630bc72851379822307a89acbf1180544ce5f88bfea2632f4c5f35015a02a2efa897cba9177d405e5d48bc4a033406480b512d96162c7a895cb0b164944a68758af4a1db2b8457a50f595c22bea74ece9d15a5406e80d8aae9d6b2a545574eb1a0362aa275bca95155140c6739903117a939ce80a8e731781405680a8eb71d623ad45b85015a02a2eaa75bd0f31d6e43d459b50f3a1e243cc59050f1a1de43c458650efa1d643bc57b50eba1d643b457150eb9d3a))) (q (q (ReplayFast.packedGroup 6 0x225286bc12721ad3aa65108e551d554ac65e78bd1208e1d3c448530b883e4c2a93ec8911f8249f2725ce4b2561446672591189d733ae47544e579cae2b1288dd0fb158d4ac6958911aa3a34ac46314ea79d4e474474f8bb6a7b33a9c5d953d79d4e2ec2747cc251d1d4f568108894a6333c1498c50a9a152224a7c6cf6f11261fdc3f988271ce20bca98dd31b1f194cf6499933ca7a7225c0e292dca6bb418470e905926b94cde99b8894a2b311248ac53259f964c92974c11f25d149562f39254a54b36c49525235815248d293dc4af111a12cc93d506fa0de225a6adcd5f1ab60ce41b151478ec6451a9a8c89710961edc41d513ba27622528a8c2bb22a140f681e8890a44b0afc91253a380924e8a962c2b907664b127eec4c91fb94c0e3b29302a0af12c482b4fd998ea31dc7ec9350a7a30ebc19482811fc946261da9188a79f18c42d885e9210945b63aa916ca79b4cac44386cc9d6b43e475a53cb8f1e14643c153c9a0ce4f1e2398894a78b216c83253c390a2419a9e0c85f20cd4efe1d983b51c394ef63198e58a777465434653b99e4241ba9dbc4b721554ed64258896a76738a49d253b18a4a4ebe352863d236948961d99224a75b308c74753ab809a42429d4c23d046e22829d3c23b03c5425684a88cf21394e9605980b51c39477e8ef9118a74702a491953a1a7223f6c450539f9d4a3a747bc91fd15454b0696084d1111d4e763c787829a47348c69381e29cc3223403c8e609ec3304c959d2b318423d829cdcab7034e2ae2698cd35040534be6978d3303c534ae6958d3103c54e664468ed3121e3efa90ac61b24294e5e353868ca72b18ec31c8e1ea727340467f91db251222327edcbcf1fb62f429c8cbd1179e0c4c190938f912640b4448538d979e23fc5e8520986260c5c4504fdb9fb60c5c4495137a26e48229c5d2fd1f131bf47c45389809e223a853c8930f52133c853533fa67e223a9c3c7a90ae94e160ba88bb02e54e0e33689270cd54e0625f859725a548f691e852713ee3aac51092890156282c756523d911a283429989f724794a7694e888ca6ff35dc710537d83be34b40f2537b95e2411457c8b0ea6f339547978f0b911a283491e51cb8cd6246c3375259a20a2c9c8868ebb1ec63a9c8888bb123be2f1c88c8bdb223a2fac8738bf51c76301492c8c171eaa308c82a8e8f20264ac48e55007a00e223a97dc52725f53a0e74189211e154dde0199375832e05da9b9c78712421df29b8c7a111253e6e1038f9a9de714043208ef2a6df1d743b08e1ea6db33b415d802f26ad4dae0179092a6d314c49b1502f962a40bc5788af8a6cf224c15a8e7aa6cb1edc8bb87f6a6c71d7c3d2905ca6c306dc7d9535f91263a6447a8f7aa6bb0a5c1949162a6b702d4848535984fe0baa9abce1d1f5642429aac4cd0bce4d4e2568e4ca42348448f68e22a6a30fa445050578bce415a7eec5e71fb94d3e0918176a69b08cc58d534b847e05ba983d3070ef94d26448902911e241f29a3cd151a3242729a2c1ad03622282828c0a70152387281cd03920a238829a1d1430f054d069588c60a67f1084735533d9f0e1dfc37e8f2ca6770a0c710533991e20d2299bc42122754cd629b85351c3d4cce1439328a663450c3c68348a65f04c43ef532d86be23d41ae532b85161b2c4484f8b82e6344c7c55329869a23041a35327850e3882992c38300fe0d22991c04f1ead4c868a1877ea63f39c414e931d8ff224a43f952f9911e4be498dc893111e011c2108f7b1a363ce2989c40b26254c667bd8f03204239c43f753178fc624943f453158c7a21744225313807205b27cec891056a3e72988c505011a3c227fcc3951ff14c3e09381de9ff33fe41ac85051e114c3636d90bca617105c72453099d061e84983c70120154c16446810904864272981c7bf25e94c06447908f117a3a6a97fc123048a077a97ec52525f71e4c3bf52f9809e3e3297bc891070646ba97ac6fb22fd4b661c192d8a5e70c5445052f1835a06c472452ef91220c8c1c1803520f948e670f914b24714bb68a1878d06894bae7d1853120b94ba609b90a4a5cf04ac1f083c4a5cb0d241a6807704fe3872971c07d06914b8629b8f06a5bf2ee44498bd717b240b45d2912ea5bb217483452db956e2ae40d581b31c413fe61ca808d06b145c6194827f22e23fe27e3c5831f8d4b6644882890806424a96bc16d1a8e05ba96ac89710ba3fc2969c579123615f2968c6f70f261e02967c1df1a92078a966c89105064202965c4cf0af14b2607c80fb11414b1e090813721494b16194829b22d5469635591a4a587022c86c52c180a2134c44952bf9a6234ac0ee52bd825e4aee018816c9e57225c42e8f2aa47b3aac756923d14414ae629685eb256f132c8c74e519ca20d0a878c07f251e1124728c9010689445e3d485310ef93abe8a18f4d0f0d3a4e7498aa5111e2a448fe8eaf155a2b028efd1df222d482690491df1ca13d868ef8f60a1f33a4c87c5019a3a24062754d1d11d51478674991e121e22c92753d1d11d4d44168e891049caf3a4c72b52b59d263aba80dd1e11d26406a87dce9321f539ce74991d123c239ca80ad1e11d26474480a51299d26478489450ef9d2647848775031a3c23a4c8e8903117cd3ac68f08e931d6143ce74991e121e543de8f08e9321e22c7a74ece9323c2) (ReplayFast.packedGroup 6 0x22446f288950eae0cbc70181bd1c664c744488f3b071242b485594550076244c097929ea63b3b14400813104761fa498b9455253e00cc323931ca9732254a5c88910dfa38943b2832f1bae06f47199059296a47146df8dc1215610143ba8edd26ba3834092803329664292a5ac8910dfa1d9419794b524aa2242a5ac405296a101437e8765065e1dd4a32803b1b76383476e54b5a15652646dd8e0d1126208ca5a54b98c8e3b12a59c1351c4152d63698ec0a8cb1bf4920525986c2232c1b1531d9f36079a6f2c765065e06f47198f9f0dee1bf444a88931e0e51047148de51d8a112490e93d1274e51c47d592491f3538360de823f243a4a7c8f78125288238949ae4e039c06383498e54a187065282a57c12902ed382e09390e09e17395451092891d493ab672a8ead1e1538067008e0b263952c63d487349ecb4f5c5e354ab88e2225277ec451065610f44828efca7ab32d42e78e0710464f54a55931d1eca22542388896a07b3afc1089278a96f11c444a4f659c0a303c36a8bfd1c0638043688e710c7a18fc3178f21038a2b745668ea31c4a2c6ca178bd1190622545dd88930b9e2bc46d98db71eca31a4a5b8add159a3a8ca178bd1190622545dd8db31b6e3d94634923d21f2446c56c8c1d207a2254a588db31b6e3d946348893112a0ad460e8acd247a43e488d8ad90a662b74751942f19062eec438847104424f6c652875717de52bc7128895089244ec82c8077077a077aa57cc5b262e1f8c3f494030262515456b816d295e4962a58c88d04760e0c438847127b61d5ca50931729621f8a81ec891174652b437e888d047601fc92a940323de2b5c62d87e30fd204c4a2a816d03be40f421e878d194a2fbc2399258a96f52dc15a94650806112484390591ff601dc196909f0a0a020c357923709923c6c2ba8fa31d7e085ca5a54659126225415a89f5159a320c5dd93170fc61fa40989455047249b40b694651d3e11c42918a0b21fa30746528bef1d5a52bca5954b793ea2b745668ea3163650bc5e88ba3295a223478594b7047647baa5bc87108e243f460e8ca517de52caa5ac12d03c13ab69448eaca96743e488d8ad918b64c5c92c940315ad52c60989312a95f2e9416b86fd0f263e8c3c054ad912212bc37e8793215552ae6d98db722ed495637e9254a953140c3b754a791260a4c1c99072a94b04c409787e0a36f1abc8db54a381fe0c7c85154a1851243c2a4fcfbf1da64e6401e824702d95276016816ca93300ec01c90aaa8f7223407b947aa32f148c8cb5327a64e3b9ca4c8e20a9370dac04290cca9333eb48464fd5979e3f545e85497811a5232a4ad0fb161e2c8aa49c3291c39524613f91e4a91f3534710548d86b224041ad4eeb84723baaa45d48b20d13ffe7ff92b2a47f3b9c91f835f010a388275cc61f209d43ee87d8eb8a03343ec80c4ebba1f63aea881d0fb220539be87d8e6e9ce743ec7395015a1f64052818d0fb2061522e4979064a463211c91854899c423b9c141834aa90f14643c98788a90b3f2c832548388ae5206043835ca8ff0ca4a3ec28f216551ee4468033212d43962e490e4a4b343ec575910115fa39bc8f89258a8f322541d48405210d51de0a183d8a8eb4b042648e6a9a530d8c6948358a8e7113c22c906ca8e33c1c714935ca8df1e04a36c9430f093d763d48f5ca8d70cbc7424eef912e1d5c7775469825e08e48f2807703bd519e44b886f0ebe41a2a32c039253d518e28b86930d19410e8218bfca3e32c4c817904523e1518622481dea8bf3f2c42681dea8bb1324a16545b956e18a455c5459979e1d0c5e85457a8aa100c3ef5455881a204444854538fde25143f85451979e2f447299216a89f38cc71151a590de18cc8d24e619a563982a26c07901b9512e20d83d8a893081c0f254479b4a36a42f185b30b9250aa7a0c8931d7e3d02a22c86f26294da64379368a887082c10288a0a88318d431b8e1ea87f2f3c7d08bd0a87b1864850543b912610940279070a8734df48248e20a86f17348425435865e41a2a19c88f04a23bd287dcb31048e2cba88dd11b21f650c455650fba1f62b12a18cab715722a944738aa2a85f2f941978be2a85b14848cb542ba296475aa14c7df284f25143f054259f96212c1a44de78b22165c7114dd59baa379c70f54239f9610bc83652ab83720ed4955542180fe09140ef941f91d20772a0ec03b048a05d2a0dcd0d1a1205d2a0cc89120ea45348565417a042106c3fb5415912e1edc9ed4d6f9ad635bc1a554138f1a450c9988d730689504614890b29bdf1bf46f7540f911a0e0c01c9026a81b1f8c49a87e6a81714a42968e1ea81306640ca88a0a80f38847cd807d280b34ac6978d232181500e5488eb515822b0c8fe8aa31d6d41ae430906aa7e7223c26793f2a8031acc128866ca7ff145c34653fd982630548218bfd22654fee0f2937d1a9a3afa9efce4d232e4f7a9fcc07f03bd4fde7e3857ea7eb224436191b8a7e7223c3578e64a43f1eb490f53f183ca4fbe46281e6a7db3b9c9f050fd8eae43f29f5c07d1c414fa60cf81a51dcd4f9e3af87a50ef94f9611c8fbaa7c72c1410b8b06a7c30d2c462834ca7bf00f444853dd9e9a1e9477390cca1fb212c9ed5101a20243f45828b0715fa23b457850b7865e41726efd0b51bbe42da9edc8971cb224c48324e9f88e6)) (q (ReplayFast.packedGroup 6 0x1bf48cb547f84f651fa95cc6f925714ba61da92e8a5374a6c44751858c721eec2e691849d1304c47444e8b9ce23a2a6e2cdc51ba940666ec8ed6aaf328dc51a957923b542ce14690b2a1ef43dc80c558d80fa4302ac5c6a52b1318ac34654ff859e53fa87dcb0f225547868f090faab0f3de487a5585a1da548c7bc558389923e3a731ce631d1d5606a3d8ee6aaff05cc45a81709d273a4ca715403a806538aa73cbd929cd54b68228b0e9b1f363c4505207a40e54b2792d0cb06c649147a68f24aafb130c2bf4dc7946e040451a55619ef2558455c554d946e28d4aa691daa9bb02d4a6e4dcd9b9a371c827557b9c625142ab0ca912ac155e67198de6aaef200436987f8aaeb4a9471152a1806240a26d9cdb91b6636dc9504d1d9a3a4262ab9d1d118d944b63a0831d2032548ca9a912caae32e9444888931776411ca864fe5979e2f44a2c8fe4aadf13149694ee9911e2a948fe90ee9d533aa47568ee914154b7e5489549911e2a948fe9548a71b539c9c692deaadb00b4446556b97865542ab4ca37022228d2ab3c2531dd54dee9bd8f77161d55967188e20aac7085c84555619ef252d48678ab6aabf00cc0ba555d964e3aeaaadcc75100a31daaaccac129c54b3618092ccaaaf4794a775555a06a2ae2aa9c087040555465eb94e6aa9f00e49a5554d9c62379aaa5ce7922ed552675b8f78aa8f349c699932caa8b1e348645543825205d2aa0c03b007241e2a9fcbf3180154f63169256a55302ac954553b86024232a9cc1e111b2078aa9bcf7915cd437e0db90deaa6b3de48764fd39dce3f4aa99c2df05ba05baa7ac4f929e954c65d78bc2aa5f2f5ca96d4e717e554ae20882df02d954a65e7830f17a1497e92f94e6aa4f08e49c25525a9e638cc9085523956e2ae496d8e2f29ed4dee573937aa57b08e495e54d1806205b29bdcaf126f62be4a68552198023d827e9c36306be0a4c7e9551f964643eaa8eca0b111a28849449128aa370a5c8595519a40e539a879d0f32031545e63a880518ed454602480a922a15456a058e1f2a27132c72651eb820647aa761cec31c3954460179126a85f00bc8484def898237ba80ad0151ce650bca87d04717455436897942e9e8b39c47a2550b9c663f1a9e9c1c327a5542609390a4aa0353e4a8055078c7e54162e490849bd739f44478e23098637aaa78c92b29e148b6551922d111d540e3d48784aa0353c491552079776224c4488ba5208e481aa7fc2d1218948b6758922ca9fb1334726525d9d1a49728fdd1fb1c4230341b88c0ea45b3de492894b4a4bf2eec4498baf1786497aa78cdb31b6e53c2915d22b245953ee6d9922ca9f336c46da94f09e8713bc7a154f78c3e188c71152ab82464aaaa7acdb71b6a3f1c2bf8917245553ce5828fb9160d53c68bb87f91ede1b4c2e38e22a9df048c85254ed8b8e3dbaa75ce2f1c4553a62e68f6ca9b73b14a6d8ed29c7739c41ad5399a7323efc25e816ca2634054a17535b80964d6a9cfc62d1e853f963a08e22a7bf13349ef4ec39d863f927aac5d11edd415682a8f549cab1d4c3d293caa96b52d472a939ea50352d472a9280a85f50bc89851e19caa52d48f0510fa85e443a7b1d42f1ec5406e72a901aa02b3954a5a9014a2533954a5a9128a1df3954a5a90ee9d63395475850f39caa52d487950f79caa52d487b4e9d9caa52d474e4ea59caa3a92755ce551d553de6a5a8f78a1d752d472a90ea9d4752d47514ea1a96a3a8456d8aeea7d34fa471d4f55a7d23d52a73d42f17d15396a5a8ad8a9c752d456b54e1a85e2faaa6fc241032a05caa6ec031224d536e9119092a06304948524e73a96a50bc72a8e7322623834818525da7d23dac92e54d99eee2bc2a6bc129270a35340f254d59f9601fc72854d380724272a68cb1115ba43b2a67c07f28bd53361959434a997084c450512ba25643ea9dec897109a4ef2a64cf4d0f4a0d6aa63c12728c1531619787570695530e83389472869530614d835ca5971ea496554bf9a16345c7b954bd89fe52aaa5dc3bf07820d12a32cd4d03cd4f0e44b8757278552ce09794609c1b2ee49c68bbaa7d332cc4328cb4a05f2bfc8175323a646224a8bcd17927d239226e0d1950d561a32762ced312223b3a7dcc21b042e38828afc12522bd52d656681c5159d510614b8e1ca97300dc18393489bcb00dc7ce4f95a68231b2a55c6ff0e02387aa56d4ad2956225a9b5c38326d53b0677383469c0720043f453d587064f5298ecfbd263952b643894aca62f44b480c54ada95a419423888949c4f022c1968e26a95b18bca564dd78a461e4c37e87809c030a2484053d5806a0baaa56c895295a4f547008dd7262e18fc44a8e0308063c1c76082b51f2a173c70353558a461c049aa4f959c4a112419781bd2042421c82c80771f2a0ef411081dea43b44cc89b4dd79c0252b49ea82390816375c0de8e331f7a344c98e4ec19126208c3698701099a3b0298ecf9b1c4201f40f354ada95a4c741b5832f0eca380c9ea8e01243a3794a5c94409bcb22443ab81bd1c6601fc11d8de5112a52d43c991431f724c5ca30904b21e2049c7cd82811f5648027dcc23b00fe47bc7dc8ec51dce200409887e928aa344aa5ac891215a42aca2a803b1226375c94f531790024c5a6ebc131025e3b12a56c7651c06380444694ad1e414c7603f8e0127aa) (ReplayFast.packedGroup 6 0x394ab42c421056a49c2b41c0cd019e05bab40c811210d59fe3548edeacfb223c210912aacf71e4c44682450066409ab3cc41d24e159de2e591d6a81f091c349940eaceb06040bf9070ace7048c81e81e4ace323ec84152c9a33a4b24969566f88e2225277bce1d1dee4eaab0ed61d111d4ce699c8346acdb34cc99c9666abfb43e44478aa5155a57f2b35cae515fe47c2a69c88d047e534ab34ccff19f20214773835eaccf34cc6968346accb18740d0888eacc7387c91b918eacc30dac04280f52181597e202812f22b655fab2ec40522cd596e3578519099e4e1aa96c4712791576e6d295daa8af110ca2b50eb9d5a43e4556955915ce43aca96937aacb3225c43787571cb137a66d888031bd24a1a9dbc73d276d37a66f487e2ab6343bcad85657818e03240b64fc5a0b23f12b2ac679229154365d1950caca7224c84188fd1e0545fe36c917eaca301dc84f52dd912e18f496e564f9a7e351c980564d848e04bc0b6564b8c7a41a2b24c32f2191591e44b885b28cd591619783672651590e7739328ac83484c847563f86be3d3485d524f848a493a96cd2d9112144ae0cb80471efd536642e84f90ce551b6a3692d0a3c3223403f8245281d4dee75690f9155a556475b8f7926f62b7487791e129b244aab1ed3e32af156262989588ac770e5473d56399e5a45eab1bc4f30ac146d635591b4ac6b532c18592f2a42f0c6490b5633817238d26b6cd6d264550de76c9436ac6304b410b81dc9adb35b483856058d6658128a0c079228158be36d876eab131a9cac4562d8d4e18f49ff505f88e221cc82f562ba34e4362a94c3012a5151163ab9444ac533d8c888562787fe0c1472f56258e4652f2b11c6811c4558867c4877ea07b0c04183903cac3f04e4710561da8123a6ab0dcf9b0622510ab0cd15b0321394e91a8e1ca5e72c14583900329e6084c18892f2a38f09348e3503dac0640f2a94c29320e536ceaa88db32a52394cb0bd4f3262d585651b859914693c7e0408f1ea10349e47e090809ddf225c319886f1ddd584e06380f2ac2315e46ec954aa80b3e6ca028e20ac1f07bc0fc81e49c1706e47054fc59c3a3f1470555b3912e212cad953ff8d2a4ffa9e0c8970c7a4f02b06c0471ef5582e7d59098ac1304140858e209cbb224437e8e5cac0f2284a21824303c5352e6a581dca8af580c0ee5427a84e515a6a7ce211d7e011c17f4d459a8a353c98051dda3ba2242b02c5d10c0a39aab01c219042a3882b00c139040557fe7cd8202abfb47f4aac55fb9906404aafcc13b032157de39387252bbd57d6026935eabe716dc40187e4abe322447c491b8abdf35ac6b88e98a80b01e4a0255eda5824d7aaa5c7fd0ffe552aaf5d2c1009e15d2af4c2470d2a4262907ceb52ab2483ca7155e7808e5796183935eabc706740d18e20a8b3419c4a48e58a0bf225c3db905ea2132ee4449910d22122f3c5e89459178e1d049eb92112bc32c3c75d544f8cfe513c7dc55df8ff224ac3fa559da7ae5672aeec20f2115576e2e085af28555766353922aabaf34bc71053c3912e21bc9e15021a0422252aeac4cb1c9a14fc96955d399f633e467e91f8ab9f2f6ca70551d94162234510951d25124c5c82290f6a25343dc89495ceaba340b45d255cfa08a4c5aae6c4052b8b08e4ae255cb88e21d5c44b55c98f6e3722ae3c2452625381e3338e070cdd54364498bb9205a54326e4c85d111e173c794928b1b92381e6ed8e06ab8b04bc0b955c3a3da570694a9554ab7f5144717943eab7b1014097929ea543224415b92a0ab77224c5dd90472ad556e643888969beb148c8a5524b848a492a703c7f71c0e37d471155b7899e4e1aadac405025e11241e255b3a2964f6a75ed2111c5a53ca9f4d3e91d7940663c79502a14f1aac44986f70a621ea485384cf203156c6822912aab5f133c6ec542d899a50b2747cc131d1d438609190e0ab07223c3559582ab5b4f645e34ec380664312abdd57b287d3ea67d48ec2ab571414a4654f9a9f2223aad4cf4f1146202c3f24e65911e1a942f784c91cc9475e8ca91d6a0d721b43d5906aa303460497a8e1ea88b212ca2255a7a8aa102c7f955a58472077a6d9cbbb11262ebcac88bc31746411caa84d8f8a0a0d82a81c5192a0535fe6bf8d8ea9f3465470f84cd0d4a3992a78c85d29e21a9ca7c922aa9e353c46d955a3a956224a896cba511225544a738bcf17a244b489754bda97a4e1aad0ca371bce28d2acfceab1d6d56765e3959b97b65392accc43d00fe078a872c62b28c5487e26786af243d4cd629a9335232a4392a22c7b728894dee56e8ae521ea4deaacbc24503b64c4aacacc07182d564e55b81af1571564680b955129ce40b45dd912ea1ef2b74877931729b243da81ed03d041e49e2a65cb05160e400ca655555aaaa2ada887cc75100a31da753cab729ee2ae2a34ccf519da51a2a23cdad0c7e511a86bc3ad037e435a9b6ccf119de4db2881d1031d4d39be7378ea6a20b440c8824eb39cde44129f4d3e91d655386a70910eab1f53845fb54e5a9c22fd272bce5729c9446e88d94e49d772ca475d54e39586538a9ccd39911194bee37b92fa9f6f091c7db54b9a97222429b5d36b1121530ea6188969dfb3bf444b545d8bde51728d2c531234943f687e88969bab091c34e539f89da4e7aa88c0a92a213b16762888ca32f)))) (q (q (q (ReplayFast.packedGroup 6 0x4deabb2c12f1a2551260969448a8472194a1151678822459a8d0cee72671459e8b391611dce00dc8d0576380fe531abb0cf0725f95b8e09683c49e0b041c03d909ca2af22441c1803922ad587e8bc961ea9b7351c69f8f1c9d9f3b3ca6d4ed3911e065cb694f178dee3c5a8d4c67f2351542ea858e20a93f527c7698890a8fb09f4a3e5375806e4dd2a0dd41b1e0a346cb71575f8d5614c4adb575dac065d74b01820f2e615d76b9882111c415d6e448840b056a52e2b60c07b2d815d6649a904caeaf4cac14491770f6e1f8abaac7670eca4642ba9cf9f222d5d462058193218941fe141907e9df3100c77c574f9d563ab4510915114154d463ab9350a9a3102c82c812f29a15d3691b974b9f121e02b67c3672d9e3b9aa4cd499215a51540b6522185764882ba4c66f1bb6199aba3c5310f5237627a8c8951f3e421c20d8f50ae8b225c3db93bca84f204ca13518f9b463e248c752f9a5f2224aba1c4fd0ee21dba754d11b1cae43e47548aa2a9d702c401793aa9e3b223c74d88bf1e39480e90194eb25b54e5e31e9396a78b1d7c9e25741852a5cfe1b3835ca90f1ea437b9486ae7b4dbc986573b9f724a2ab9cd4471c3d5cde8f294391c393b069678ec0ae6b01fcb5253358a6e14d48a593350eca4ef272cc32b1cb15cce2e08ed6a157413449a90aaae63105c20f88a0ad235a441a4572f9c3a4164818572d832604ac0bb572b8502599ab94cfcb086241b2b93c893072a0a74a1d53098fd631a2b91c8712e4636946d19308ae330714b8c572587a239aab91cda71b4a48da9e2c85b278a24bc83457218476479411a571f8ba2173c99f52c3a5864d72b8ed2b32e373d9c6095719887241a2b8bc07f03be533c21e9064a31f17ac8c7558d810e5632b8ac5330d1208d2b89d021210d5a1e3be93730f0e14cc8a19686ae2302f40608344ae1f149443687a725a13bb644784cf10463bb2b43c88d1d8e5a1c710570d9b5a36a4098942aa4d3223c20e9268ad972244b6590ac9d8b39c436e92589d9f3b3c762970b807a2242b84cf07112d47be12291eeae0f04ac0c9957ea4df06dc11d926eada31124b684ddd99fe33e41978ee72659378e6f18ddd0cd156866db8db52b413d1e28c87a51e8d46b670f84c923595b7e6d296deadb75ab4b6d4e579cae2adc88d92b51522239455c570590ca1172911c88d24460e2a875c89108262052840c2b52101587eb0f888eacc73e24b3155b1ab624deab3bcda52ced536ea6d888ca44f477491356f59b4a5bd274ece9d21d550de6d29436ac8b1d5cb224db39b66224ab81c75f065e59a2b2ace172ca959e6b3c8894a25744ac447517f8f7245fab26c6952c994c363dc930ca76f4edc4485529aa52224ab1dd63b1125589e15a9626a36b145c8da542d8bde50b2af3d5e7112541ae356906aa1c306e487050e58d4e4392b4dc5ed2d35598603d9660a4af1d9c92b5685ad0a2252705c3b11c15513e341944eae030b0491a56a7ad4e57f2907d20f28055bfe03e9338a78b4f1444b56fd99fa33e496d56fb9a0633fc96d51538072454a9ccc28306ce4f82769ced3048e4e62b7cc03b213150e67e5884d00fe4bfab1cc86f1e0e58e2687d0731a1e41c29e9c12f04724f4ca1c56f7912e217480056f59e425412b78d6f1112d5bce2019086ade33c8479556ef8f6e4f12b25d64b112d48c64249230addb251c834548f9d365b14a474f0391263c0c45f9072a8b3516444b50778d3641dab75c891081600e41c192d71f395ba603f834506924b3c6b99404adcf4cac79b56e5826216d40f251d78b7e16bc8eb56e39a2a05d2b70cfbd280d5b7e2e596770f961fda92ecc79194a4972863c207218d507e0978449283e52cab6ec3a91c423eb414395b4accb4caca525281941a22345108f7925022adc55c92032cca55e2b6dc2392972501ab6cc633109a41b28acc28922b15b5e13f8344adab04c4a1056d3808e3b82802c88f04ae4012b68c07d03c15b3e7dc812903b9504613d9410ad9b4cac91256cb922241d2971c44506f64b8ab64c27f24495b1e2059348ac3f3dfc74d80472c3d5b1674d8d0d1cd539163d48e44ad8701f4b60c36b06915afe299852524d959c64498425009e59c4a1d554f8816553ab5ecf4d20b94a364498047268e594a9e0c89710de1d7c9e0894725195aee8a58896acb3212cb2c5515865e1d5c9f0506390de418ab4bc5172d2e12b48055697ad2e52ac3b29514ad730e0c01a9488ad6f387402681909c0322442018e00ad6b3afc81e96b380fa54e2771c5b31dc55ac6194827f06955abe7e5843d20d95ab60db82391f7944f66d78db11f4244f2b55c8931e9a3e8c45f8f02ad533d343c056a7aab2416ca015695ad2a07746a68d431e394fe611d843d03864fe2b52c1c3087a4b3a986c6c32619495e32092569de349547788e1ead4739c436e835cad43225c317885d1db55a7e449841b053241c2b4ec82328a55a6e3218ecaad334a5496d5697a956445ab00c2072c015a5669f8d471e395a4e0229318ad234804773568f8eae0a1cb225301911e38848ad8d4326014f2e3ab93ca9bcb22442058cf919f6379299dd1431dce4ce41a6807d26755a361859442ab4b04c4ad2524386ce0a4c9214ec39d863882b45ced91c3e3c1c86e50638eae418ab44cf9f210d59b6696966cad0f01ec94e4e53a0c2) (ReplayFast.packedGroup 6 0x564c8f186251bee06d46ea8ab91bee5becb7e8eab1442224c1ca88971d5a282c29d85530d2e584c55c8ab70c4a225c3b287830efe1e7c6ff8f232c95584eb098d012aaa224c14983950c7a5d3c0468ee7291a530c92c574f89f23c22b09ceab14423ab450585490aa614ecb0991950d565bec2a792db1d8e01e431e974f01560e0c7db574f91225e1470f974f0b925c0c10d9660ae0719c4337856f10ca5c0c3c14dd5815637547558a211d5a282c55c8df7156e1894b7d96fd11260e542a7853b0aa615241238d010526555471e8eab14423ab49548a0a9c7b495c27c8e3d1c2a3ccc68080ab1126071431f927f01de594c180921711223e248264e3d89f21abc1ca8ee72dd63e1c71e87ab0f3e228c79186811e364e0c2fe96c09c7b1abc6eb919b216e3c8430097da9bab4b6ca918ec7010a37547558a2125b602147568a0b2df63b1ca9180ab156e2ae40da959311265c0444b854f0a76154c71e8e151c265d3c03c86af2faa0a5c14e972108de217494990c104364a2c72394ad0ade20dc3c157d580f202140558893072a225cbea825b01de4a4cb2990c106c20d6c89f903d065e219482688911bf63fd48334dd59baa3aac5108ead141602acb8082972fc25c826ead7e1112e11b4bea57e19d5a282c7558a210d66094c7ba85cf10ba5f847558a2110ba096c0428ead141614ec2a9862f0c7e375423680790d3e4a4c891912521823a2410d8e470ade1e043c1974b1f3e20dc419915721d6460abf0c66f04365982bead27f08de0714949836129860d6ab60d7851e415d3eb7e92db1f365982b09c7670c8a453c2b78782a6af38a483055439d5628841ca804f273a3ab4505829322b64c4407980c72a863b1abecc893052e5f6269cd20f1d562884a818893072a5f7c44b8ead14164ad41238695015634e482d9559155a2a8c12b804f112a4aa42108eff038a06fc0e0906120e20a5c79993570a0a584a69cd20f1d5628847568a0b0156540c4498395111e095c027939d112a483c7558a211126223c0278ead14161a540558247267e4be477f8d39038241829cecead14163aacbdb8a20aa075f7c44b920f1d5a282c29d85531d56288495a87a91eba22447ad8701112a540c4388e8507064e747838e291ff6511c4478aa52e9e2ab470e955922e25bf4b7d8ee6aa07483c7568a0b0aa65f7c44b8f5b112a3e7c7ae88910f5214ec7558a21256a091c74980392a063ab45058f5d112200e42a98f5b0e023e7c3d4853b1d562884123889508165b0426787a92fb95b06aaa80f510e23a141c1939d065e3c1c84996c11c520d04bea5503881655645568aa302da05bc96b818124e234dc4388e8507064e74197909320725b041a08d6101ea414406e4f5b9eb6540abefc47111295f76357919aafb70d84865850510ca199abecc2bf20e15f5e26787a923355f5606e827f20a15f4e44a97d30ebe11c444b57d3912a1e949078ead141614ec2a99282afa3223c551905b2f655f3eb35955caadb1a4cab657cd90ca10cc83457cb912a2414b4252a78f524a9abe4c7931f095f1e0948d4903c95f1667c8d01280d5f0e6848d0d02dd5bfe77396ff1c4148b691690ec9acf04c473b4d699e9a0a5c6b48d671a523afcb5557c1856a579a885c7651b814ece9d98f069acb35946ae92ecaac7064c0949562a20f441c8858e0d178d4eee3c9852510de3e1c7c293baaf7f013cbdec42120e15eee13d9642a177224c3d486d9295642ea9f9c82327e545267568eb69efb050cbba56558e761ce4b2a8f7d22915ee644a840b210d5ede07a808501e5590e6818cfd2c855d660cd8616a76f4edc39e84b72eb15ed66b58d7306c55ece5569558ae7f35acb9f57b19c924ca280fc6490c9a407aa42cead0a3228328ebcda51b5236b432191d6ab3301fc0f195992909591e3db9646a3471a948d1536b91220aec9b5509f80ea427abd7c84d0f6e5e32a61c865065e10d4a61553b9a0633f4a9d57ad8496095445057ab9eba2832bd4c38329a942c630d90b0af4f2bf4589556b91262ee4816956a9cb71abc72d57a59a4e34cc1af54d590965352b72c13127de5b92bd1c38f06ca4962bd0c32f0656530a901d1912c59516ea2d9202a9f736bca7d579f912202bc7d58ecd04fe46baa40cee729025222bcec4ed24ad5e6e02381909dc749547968ee31e0d4ab634b8869255953ee6d894faaecf2a944478a912ecd5e6631e906caf2f21747f357959f9601fc1a25725879a5c92bc9c0871bb9552e96e91852c5a17ac78354a38722528a9cec7572739386670c858d2a9554ee77382832a755e461c988a0a65f04c499789470fc95e3e3db86c71cee380c098945ea2d70a5c8b5578d90ca1144836578b8eb23d0abc4c801100648aaa78c7b729e15e1e43793e6af0b1bf49205783a95a388abc0c047032e06426a4cd491a9a05cabbfd2c11dea22526f2c8911f7a102c6f292cd1c41583ea7781232c1d5df6449829928755dd6bba888eaef7506c7dc53898b9e4e24b8f55778f6e55dabbcc04521055dde447804f111e04fcbbac4251cd55dce086909ca16709ec859573d9c3e3e24b9e5771a5821744303933eaedf059454855279a0633fc094915b2a4d59b6697807d2cda430283fc30120fd5db6a6d81e71a86353478e576b91262eeca28910cae971e4cba5576986020c1ca035767a3fa)) (q (ReplayFast.packedGroup 6 0x2b726b6c4112e5947c65758afd23e14e7686990f922363a84548889316363acc8808ae915d62b74be8889508e211ccbcb9684a2d70ca48b55797912e1ef4bcb50d3847e00e44498eab144202ac44a840b21a659bc44b8895290a3aac51080ab1d5a2834548939d10de4eba9cec88f04ae5a9a869d0d31cae2a8c12b804f08420e549ce935f1ada3afc8ad96191a7e05dab53c8931d562884447804f072a4e7498d574f9d8e0372869cb1b1d6602acb09825321a5592e15b964b2e9e592c87c911b1d420adc7128b1b29d653744478aa314421aac55696a715d64404882966b205e2b7457391f115fa2bc40db9561111e4694a5b8896aac32a4475b9561141a225477e85ed0d1652dc44b8f070f6e4ef277ec6930c5639fc77e574f9d6643e488d8ea122022baca0194eb2fa1592e7558a2100964db444a4dff9cae2b747508ae92201584e5788ea121fe44048228add15d15e363db978c9ddb223c2f6888f0d563bb2a86d50d11214d5e51b859b1469550e446838921715816b02888e9bab12e482657bfaf7e224aa4cc5cd0ccd40ce03f92fe9b8f4e4c6e390331ff94cce1b39332a3bb4774a4c4dd18db21fea6a2cd4507d60f8481095dea98b224483a904d26564bb29fed13527f953e6447882329f142fe44786a5217d3d3e4468039070642629f9d3f3111d386670c8f4eae372fbc89a971a9ef71a2499e507d911a12ec6ef4fc19f8241f29c6d1fd111d56eeadd938d2aa15636104836b2b1945fe37b876522fd50a603f9460a25f224c18690729ebf3d7c3fd569d8b9e5a72a73d55129ce383489751598706456281bc3832dad518e2f694629c9f1abc2e48e4e9e9314ac27f95b6a47308e47e74d7f8f4a396a77bce1d00623bda7a1c6411e8552a643194a89f0301dc7c04d6991263b5c76e8823098e42a27b4c7a91ed14a5e446807f070608ec94b57cd8f6e596271ac04f1e713bbe44b8eef12924f0a8d7c6430d564ffa7d9c07f1f655bd642f96759e4241a26c8c47327d137d628f8df4af7b223c027933ea46b2eec4499107221a543c9eb52f7880a04bc0ef8081293d37ee07b804501e548f6bef8a91247a5f4487c8ead1416154c7558a210d2a14646fd85f30bea4aa444a888f0d5e3b2497b84c90ae218fc91a52f7a5ee223a91acf0725054bde764856d1e6537ee44b8471112948f691e889708e2225291ec8950a3248f43d2875f25065f7c54886950a3248f43d2875f1bf657f487c92f7112617d455c95590d3217ec2fb85f30bf24a2412387930aa6224450582b5203648d45104dfb9d5a282c2a99282a47b5f7c548869525ee224c123923d112a37ec94482472fbe2a442fc85f30bee17ec34c869525ee5ef451085f51572556475590f92036282c2a185530a92224c6c892f72512091cbef8a910bf217cc2fb85fb0d321a54bde8a210bea2ae4aac8eab21f2406c50585430a921464b3a8f4d1c56495c96984c92dea387ab3ac893057e0a5c21085192fb259d478192c1030a11bc23691af08e6224c21097d9258238ac0e286af24ae4b4c2bf85051c6a224c14b82bf1e0659d401c840b02ee04a475f97d32d0a1edcbe68d689c6b2244a239662a35f49fc05d80bf018a1abc2bf8505235e495c71597852dea598a8d7c891235e40f41828d5f1c6a54e46bf83609b23495c9f784711b2205f40c188930a3211cc1149239024653bc3de83f102ee50e401c92d511221bf47ee52399d9647bca23822908e605f40c286af1126108403992391f9654e486c85050afe13242618f491c3e513c7c3975aa473224c91c8891056a4d7c205803902ee04a475f91d3065e1edc9ed4d91a4fe030c05780bf016203147d5847308de11b497f8e2902463f2c0f38d91206e3f2c4498421033206540bf817b28125cbca77838f28520fe47bd9415265635fca625037a69e101420590369bf711c444b523dabfa3aac756923d1442282c77f804f072a225421097d927df07040df8fab1d973874830802d275540de4489239af0a48e2b7ad6f524ae452a9d9c30d2d195ef644997bd27660b0444a53b39f3e3f7428c8893112a11c415a8473057e225c44891e50f263bfc9d99036af7b48d444b8471112948d691a8893072a013c438889508e211bc236842126465f64bde81c5036e47947658f751c4a59cabdec5191dfe4e9471481232f7a048c3c993ef11215ef6bde808103be079c7e5903d112237ecbc28e1f1e0e3744a2c57bd9f7e159c3c187672e964fbc44856739e0e3caa9f7d03d27de59ca91ac893072a095c02780ab246a5c8414b97bd11294bde97b97df15224d543d485191baa225c43895430a8e495ca23900aaa8714649aa8e85288e3c1a97bcdd5112e5f7c5488695048e223cafe8eab1d5a288450580ab0aa63bfca48cf5d1eb622447cf88952746524497b4dd588e222526fbc0f70066037269cce1d052e0d8286dd1e521b5517637e945ca89b03d4a2657d78d5e5f5abefd7df112e21c469c8894aa070cbc1b39258afa70cbc1b583609a7334e474997d3241e3aac510950311260e54bef88971d5a282c95a8df7112610847558a21009e0e5444b8ead1416153c29d8553048e02ac12b8dd50d0e550c8388f9f206e3e1492087651c3e3fec9ab4dd59d56288444983951d5a282c055804f08425f64b80824723ca3bfa6fbcaa3155a556455b8ab92df6) (ReplayFast.packedGroup 6 0x5bce1d4841b056a5bca8f0d53724a23ad2a71c893060641ce1c79072a86754a4710526ba4d63434a194d8f8afe46fc6c7564d880a5932b85c4bd2e153ab6756955929c650c48a4540f8b2215ea9e1d53521f5587eb0f888eaceb2174b3a4f79ab0e5254a8f8eb79eee500aa42c88f009e095c6a05491ad5a2bc2acbca2125123ac2bd7d1fd2ab1587e1b583672c3d58068fe9534a25f224c149912eaa93553c6a39312a69b224c8309726a62b212c3ab9314af7b223c12b97bcab07223c2f79582aea74cac72e55eb8f4a57aa9bcc29d072a3f327e7d68d062a3e6ab0dd55d24695a36b46961a9f9b224c8308fcd1c395f7e8a495349dc345e474d8ee10276010c773540395e254d2a1ec5b72879347644884bb0f264132690cd211a393aae755955929c650c4acf5107a1c22ab4a7197d11522567a9c6ceb52a6e2a4482d938caf9f3a8cbe756df9b5a5b7a80dd0e1203553965ee94e4ab1f2f74ac754e197ba53829ecd3d9220d47c69ec8bc8a7af4f5c8835519a7ae2f2275dcb111d75547e588951e9caf395c57455b19cae2baa750ce571d41446e88d8ae8a35b446c57550f5a2363a82a5ad4b521e943b6a5a90ec9d6b52d45734ead9d5a3ad287ccead21f13aae7558eb49dc71d947715081a1022242bedd2592fb537a66da8de8a8c718c4a3156f5adea225a85dcdad21755c366d2970ca817502c8d64e9d9d3a56c2b3bcdad2ced576e31f95daa76321bc9d857d78a325f5abe9c75f2fa538d671a888eaa071d7ca8156e58b6a5b92b77d6ef112d5f1667f97c4ac8f591c44b5659acb2225abc9c75f2f255b66b6c8896af2b212cbca52cda59a2242b8ac1c52e2953ae15b94eaa31f36948c75351a6a2225a9e2d3c5112d37763af8ddca86f18fca1b4db39b66546284ad0951119522ea4588969d274b0435980ef0af13d0e3ad8f42ab171acc28280eb0afd54ee149953aa3af1f048eb514f89fe18ec8a757198f7a5c62b13d627112150b637c942ca61b1bec3ae930ca4ef1bdc93b56a18f6e5a82be7d1012f9d4e764a18f16af9f5f3c7374ef19de22a4495a911b00724e74ac58eb3220a2c6c11f8e931de2562c759910523e24e72749cadd15d259ac74994030d4a3ab450697df112a102c7e7847125ae225c31e840b1d563ab45068517144202ac11f803910e64de434685ef0bda0e0c783944d2ea640e28f8c895163621cc54892b5223611c444b91f1047e2c6c9a68471112e5524439822d046218acb008b1b046208b49a69549047e11c444b808d2b8e075c31588732f5e080c42681d90072102c96b8e972b2e3f3c54892b5223652440bd94031546521475b8f792dfa4f0c32b940f23c259847ef9554a78711c458d93c32a5a0cbc8d05601911e5804ba251f195e247c47499403266a4394bce85ef0bda1ea48055549847e21cc54892b52236288435387a90a623aaca018aeb290a5f2caa48f492ebe199444a84712b8e225c7f381d922963d3c2f787012ba9562e7788a91256a446c750939d2b16584c8808e9328062ba47558add144202ac12981b724fe52463578ead141a145c315887321ca518c2f7889508e2225c3d4979d20153bc6778939d292258b475495b8a923446c87c8ead141a395c5529491235e225c2388894a923446c87c8eab0f52395c5528ead141a4d5428c8a2101562a8c11f8ea91dfe225ca48854b24ae511c80551afa36a17943d491af0c8a5a5abcecead2f3a2832b16d11b21f23ab4506962d112e11c444a4ef1a73a3a847788add2f2e3acc58d8895273a11c444b88712b113bc657491011d664414778966aabfb3aacafe4ef196363bc444b886f1e7e225c51080ab2c5a49b279fceab2bfa4ec4119926cac5b1ea4298886f2c5a17a42f5900b1e0e495c2a58f3e9de311c444a50e19d5643e2872cead21ca283280fc38305063942b00c8710eae0cbc1c1807f011a4e64bd796011f6a0824b305589912e18ac34885310f5256242f485eb20163c1c27f901f28b152165758ae7205d5e5e56e939d2b16584cbcb9485112e11c444a5797912a06dc11d92a914423aac87c95fd2fa21abc933847108e6225c7a49797070643847d58e2b1de25e7aa42c62b0d2221bca4295fd0a62468aa42c62b0d223ab4a428a0d0d4e39fc3d485e90bd63c1c9cf900aa73b4e74869966f11264e7411990d3256a446c750964b2d7e2b745749101220a59ac9078ead290a2834bef97cd08e22252be6c89710de18f4be697d1236a095c44a82b52d4d5f3644b886f272e18f474985ef0bda3c1cbe687b727b645bc1c1807f1ff6394413f9736acdf59bc95a911b14423aac907958b220a2bacb358add0c564ef444b886f14423aac90792b522362bacac591050d4e59ac56e862b205e2b9c2988aa525be3adc3489281272e17a42f58f07273e43448d953bd912e21bc29882330f6e4ef43b2876724da1a4c6e057cb95e24114bd354b781ea01ec06e56bfa73a59bc44b886f10ba1edcb6c539da1a64ad488d8b1b1d66562cb09920f1d564aa451050d39126434c15a8894a1a72a4486990f922363a849ce96bf112652dc5488893273a14c411990d321f2446cbe5968510e65864afe93af24d952debe58896ad7f5f445759101220a59ac56e8a910d22223c2f296beaac3446cac5cea115d64402b5fd6bf10e6562ab0ccea115d64404882966b2f2e))) (q (q (ReplayFast.packedGroup 6 0x100ca1353b7a76e22427becf7d111d4ece9d98fcea3c347844474e1b9c36385c3a586791f063e82a31c6ab28c542ee6d590baacef36a4b3b4dad9b5a576aaacc2c1249159460dd9650ade75bcc44a54b59d6a52d28b5c2b322d5463e29b918ea86f36a4a1b500da01a493275acead1d694d4e8e98e1ca55f4abc9a9501ba036556277dcf6322253dfe4488ba31efd4f3e5d6956b17e54a7e4099086ad1b5a345f9556d87065222814d0291129488602492209d9712e4a6254f18a4a1ea4a7851c188924ccabdbc395009e5eda8d2c86f0efe3e143b29194a7771a949dd4e7d8752115c14a83df28ed39d636987371ce9409683e9578abd3450c78b520d974622444498bb9205a5672814c87308e240a2a2dd45b262d3dfe5d6956aae8f4b042678ef4a42b3e9484353539c3e46449a952d9aaa23ffa764cbfd1ece444282fd22923413dce0218f72a49b2ee444995ad25d558fe402953aad47224cb51963e9cb30cbc72c55bb975e2f0cadd5131aba244c283ecb070cfe2c126d8cd031a0251426d7cdaf1b6250fa6dccdb71b7250fa8a7ccf919f65142975d59b2ba240c2814c89710ba5b6290ecbef1ece4872b26d1430f0154b698b954d21d93c16782888ca123424457c56bd8a625af28f3d1e7027a5cba6bcd2c10ba2181c84750bfab0e43a278fd4e717e55ebe55697aea12347f4a9b53cbaaa2563a86fc3d518d149de292886f24ed5a36a289550a01b56b49325031975a40c2735c3d307aa39aa6efd5372b0d40c68f890309a0b411cace4deb9e9a4b043948deaadb3225c3db96d8a6db3d346a54f9191261bdcb54567191260a741ca9670aec746c485a574584662c6a97ed1430f0d451e37a9146ad8f5b1c44852778ebe49da961d24f1c394c563db9314a19f441c86751f395e218bc8f950cf9546223c510888d14164a2475890cea4cb566c93294e4a1d33ddca4a52b395ba3de29fed3fd25655c1e2029706a6f3224c20d9378a113065c0239088af975f2c56e966aaa332eb4a8c538f8fa61f648564fd58a324d8a93bc79324ed405e5d790169e6b217479a571b90ba5a729fed3fd2e35524e1969492a0ff41fc4484d4b9f3e1e026a8cd511a9547862129484ac0b43b4a9a93932aa951de20e9476a28f1b0c8a353838cda4e0cb02866aa19f54dc55c8ab71442433c8f04fe5881645caa1fd43f1fca22448238892a8a351447ea938eaa13573ca8494e0ab073ab4be88a90a8b303bc8385497853a115c1ca9496ad670824b5951079546441aa2dd45b2a6940c6acd94e52a1338345e1513b8eda2fbabc3c5312f0d3bbea758e1caecb08e4bb2515fa2be10841fa90211dde11c444b8231044611cc119863d2276225c7149509206221342e894592b063c1aa84d509024e07c49f8513baca24d728afceef046208cc8af88912276594482c515f9dde11c444b8231044611cc119915f21d24b0c97e97452ec54bf644692fd080a3e42961d2c3111a4bf42028f90a1d3594482c515fa2be594482c515f8eca1d9c9e896511f8a3874a38888f24aa38a47c4840522be0494447816d232a517487492409ddf08c4111846d08de08cc16092491dde1124a24940726da22346828ddf201a3cbc9af830d2d1a437a806c471112e4db44468473058208c477782332492088c2249449280e0a4c6828ddf201a4f2c848970b0a6222442019769257a4b349af8f1f228651aa6efd36d111a08cc1608eef089208c492482232892501c68290912e1638cc298902107da10846ef8421111e0fd48108eef089208c411982c12492088ca24940726da34144468287052614c4238889708e63cbc85f96bd2ca635e4ada4ddf91224b3495e91430d2a377ca964d05911a38cc1608e250a62088c0268d05111e5934814879325d6453c4468ddf20fa12f4926514fa0420fb4a96812f02d94bae149853108e2225c236846f08e63cbc3c98f871e5a37043b396bd25d6453c86f50299122100c814536d84623bbc11982c12492088c2249449280e0a1c1498e330a6211c444b846d08de11cc7d9968f249e01fc825820526da0a4c16085310842417c02694eb2666403485b8890a6db223c35585e526da4b040258d051d924b6490a96bd2e8e3dfc44785e50d5601fc298902107da105492390f121324834af490251cf93dfe8a792eaa6db0b04236846f08e64db444896bd20ba1ea48069653082a5a328a7d12f2d193bbe7128471112e08b423986331dde51648a78f7f08e2225c8d2924ea29f223c210804d1cd6174442e86a71e56453c27f864b0ce53dfe446847308e2225c3198eef1c4a14c47bf84ff23813dfe44b86331e553bbe23888970c663bbc1608cef1c4a33b429893d1045a088c236846f08e608cc19787670eca3c1c76c8f7f19de33b41198ecb1c4a3c1c3b287670c6614c48d28dc12d3655b40988405253d3b2e765888e9eff22343498dc1111e108402693ab2c3e39ac7bf970b0ba24f3c2028ef702be22447978efb26be02049178d7d281211342209793068e0a1c7c557c5a042421a85fc7650ece465411981b72ca21124292886f0f265174a388f2d1e0e46d46e085cb2b9a493c12390bf25ee5f142c190349e3f468499d8f1eaca3022c1969650a05322441808285205137ae14996529cfb39f46f58fc72c6d54b644786ab0bca37aaa37c5190f2651ba7efd55d1ec9) (ReplayFast.packedGroup 6 0x560c5728aa3111e2a448a495c2ab0b36ccac29550a4c3573ca84904724c14f0e56e8db1229e36e4a79952327855afeb5f889708e22252ac2cdb11b725612a8eca21251248b2975cbb9112655747b292eb2b36525483e8fea9d6f578475b8eba9ddb223c76c8eed29f13dfe7bf8bf2ad7f5afc44a566facde5472b5fc4732d7d43be3ab90ef20313e5e7cb8f6ead7f5afc449888d0eae1e3c28c8e84a4a331749284eb9911e171475c50c384125b426face851bea43f2877cf4329555476551951d111d5afe44a96bf08e2225ab5fd6bf11295816505888d2c0a54d2b5fd6bf112643bc44696bf111e18f4352886f0a4a224c23890c329e22234b5f888f11264ec420592c51ff611c443782391e1a1c0437f8ea72c713c3644796bf08e221bc78685ed0bde3c1cb1c4f0dad7e53c4446888f27621494437863d0d4a224c2388f0d08164b147fd82390d1a1534a7e910b25763c1a885d6bf10de58e2861d2cb1e92133c86185890b0e442c38086ff297a452c6e091950b921a5c81d8f22a2171ea443785250f02445c2a0910aa1df11c4447971b0db221743db88230c7a21bcb1c8edb0ece5b7ca7c4f23a4623c8c7f854f7a4ae13fc29e85809d4f18f43b38f07232a4aea7fed5e1252a3ff2b1cc7b725b93c36a78888d2d7e223c44993b108164b147fd863d10de149411c91a51d0a3e1495d96bf0eca53e444952bb9c521724b8692bb1c39381e49a9226a9e322344498f5d112149de448942d22fe3cb43db882324ee1e4c37b93b710de1494352971b29e2173c42e8e712d524c449b28e07291a3c340db963903ea4654b72942a9ffb578475d91ed2aaa54d2b02d1e321da58146db8ffca1872164861551daa3a570498b54a395ba2a8c44790fb2b823a72b37d1ed262d487e62f8e16a41f08e422484052f8e483ab5fc8952d7e11c444b56bfad7e2252a80c7b710461abc42e9500ad7f11cc5f78a0b21f22b7488d95832cd62c6caae888f15ca2234b5f928914422a8c7588f3f249a3d9c449921f17fa475428c87a90d5e596c27f97d708e259bc20597cf2bb63d8c88984cf1772528c5488c1d1eba4eb45d28e4b175a2f0c41187b710ba173cbc4904f0ff6320c3698ea729ee43bcae295bb18b62fcca909012a9474d54a23900aad7f320c4478893111a2b74505958315ca43e488d966b16365574be7966f2d7e225460e847110e23fec11c94a31906223c449888d15ba282cac18ae521f2446cb358b1b2aba2fbcbe795db1ec659bcb5f8895183a11c47b38bfd222221c47fd8aa3258a5f345788af92392525492691d5275a392cb538a91229246bc197912d18b6404c7b08c0117e65cdcab551af911a224c438889508e221743db90690c8218fca5587a926e5528e634971b0f6e3e4c42e85cf2d4e1b4c7b794a3100a46bc14494d12b6946be62d91af2b8642fcbeb8ea6ae6f2eb48b7cf5d174944b6205823908920a24a6897652b6a4b9c1ef96feaad72ee45e188932ad644b2b53c5cf10ba1edc4119355288e4b54b7b8f0721b947264478893111a2b74505958315ca43e488d966b163655745f797cf2bb63d8cb3796bf112a4b14be68c83183a11bc23684711ece2ff48888bb920fa4f8c8e48feb18b6477ca5195c3249a47549d690131ec230045f9955117862eb47ae8ba4a9472a8c50591491e2a2a42be6c2392f9947265828b0704264f8c94a828907525b74ada83db239239241be94a2af9b06dc12992ab274a08d2907c239025e5d949be96dcad7f224c438889508e23a0c38086ff2d7d437686e86d90f921feaaddd5bb2aa24c5c6d78db924215afe438875f2dea3c844a393c89ce73d745d252519c2e447e8e8911e9e7f570c79f90bf24a252d2898cbb9112644c4739564b9f264d02b37c89111263d74446501398ba385c8095739a6aa5ce2809cf932682404abcbd4472f2d5d86a169760a1a7190476c8f20a73f549498b4ed98db23b648d1c8231e693cfe87495c2ab133fec7664f15911e173c41184cf0d5e3c52bcbcf0d1c3d570e5788af9292a570c7bc5583a1f2560ab4bd3ad1c964744ab99013a1ce31ec8098d90a35f2fbcaed91aea1a3225c3b290d0a793225c3af885f2791497663d8c5d18d64972a60ce1d292653028d7d24d1ec63e82adcd1c71e7149769a0925c9ee7065c7b957abaf563ab27b9c2571ee53aa6bd591489f432ff47b38fa0ac5b5eac87c527f80f60dac1a553d5860e4f52b09d0551b213dfeadd8f7eaeef095cbbb55d5a41a4752b46d68d18013e868888fa09e9f5eec7104fe78d5e56da915c7a90a3248aabdbc2572f6d3cc67988a0caebf1594b3156d3a2f25b4c773579d9c92491c1a550e581563bfa73cce791c454ade29792b6a0f300ec83c5335a62e58de50690ec9f170ddc1bc88a09f43477c7d055f9a2b657e4710511fa1ce447a917d1fd2f65406e8fe901a9f4347547d050ff98ba43faaedcbb911264434ae893d6a79f22445d193ce9f4344749d690e71f2a447e9f48c7b2027404c82a51d1a3a2447a70bd1d118dd4d069a0911ea1ff4d046375115980a445287ad0f521fd3a8e75190fea20343d48804ea19d4244027e7cea32201439e65290e69ed732947b55055994a4152707c77d1c1e1dfab36c86f112d5b7e6d496dead474cb4b51560f8372583aaabccef2aad59d6b3a88969a47348c695966ca84f)) (q (ReplayFast.packedGroup 6 0x251c833513d8b0a44f48584f73911a3dcc44988912f9a3d7444b4f73a78e2234be688971ee63f544484f73af9a225c7b987b704722254a8493c72e52223c446885d2b0a316c09793d127e23d44a5988910f261bdcb8d95f70e361f3c91354b3a966559c0f8923ea9673dcc56e8a0b2e52560c5728af115f25f3444b93c72b0a316c3db8c8317fa2c6c5d190f9223659acaae90fd17de3d9c5dd8f6524ca47545fe8b1b1746282c87c8f7315ba3a9c759911b2b0659acaae93d72f9a225c3db90fd17de3d8c7b39111112a08e444894b327d6570c9024f51912e1124202839511221e4c20d83a9241e3d4440794471a3a46e49fa97c920024cacb9c94f125ce5de2ac2cb1b1746282c87c8f7315ba3a9c759911b2e52560cb35955d27ae5f3444b87b7047254249e390fd17de3d8c42e8f93111e2ff460e888d11221e4cac29567292e3ef428d8c691f0e3fdc1978c831f4256ecacd8f6517765c6c39292d0ab0b225c448888d1eba225c3db90fd17de3d9c7c9888f183a223444b8ba3141657c46419584ab7756ec7179450aa134f1c58d8a0b21f23dcc56e911b2e52560cb35955d144222349448ae5111e2a8cacb8f3f17465f3444b88911eba2eec7b28ea71d664f5c5d695091d922f0c28c8bfd183a22543c982391f0e49d45f78f67206247547c987b710ba3fdc641939127d73e4c5fe8c1d0472225c097840527d65184a5993f118d234b46a4969728a24b629c8cc5b1f423d0ca9f8c6908ae3ef4bc99450ae535f3444b8f7304722254b9493c7111a22449c887b71dfe146c3c98f8710ba3fdc3b390fd17de11bc236804f072a3e4c6348c830842307458d8ba3141643e456e8ea71d66446c7ae92f717765f6462d93a51c52048c783974b27e212bc2b38fbf216a020491e945f2cd63b6caae93d71eca3d8c7d0959b24ca2f3c9d991f2ae53224444687932f9a225c28c93c71f0e2c6c5d18a0b21f23dcc56e8ea71d66446c867902f2aba4f5c7ae8bbb1eca4a2451093910f6e3e4c6348c8323fa307411c885d21fa2fbc7b192f718b63e84818959b24ca4acc6d8914f15f252d4acb8af115222a947de940724aa3c84b9452f79ee65f3444b87b7111a146444a88910f2608e40978405089252cca3093f125ee5d94ae680810b0616140cd950b22ee513c2e390a10fb61f743ea8ff325a94e4644a84212f9a225c448888d27220e5477f804f278e02cc05a93bf2316490c83086f725f65a04ab5524381664d329c8d7cd112e3dcc3db8f9316362e8c50590f915ba3a9c759911b219e40bcaae93d7112222347ae8bbb0a324a24510829d190622542108bfd183a1e4c11c885d278e11b42378f8724ea3fdc5f7832f0ece3d9c9f58f6318b64e447a182510286554c22b8fbd2f465e04a288e212a7e490c7bc90bf2e994e4650590f915ba3a9c759911b219e40bcaae93d71ec63d9c7c9829d084247f45fe8239154a565c959953f179e4e447918d9d032a0934b0e8f39200e0f541768d2928a142fea238a909e872ff47b38ba3141643e47538eb3223640bcaae93d717de3d8c88891df17763d944469289112e2bc4af88af91522499487691d51b664eb47ff9012a4eb146444b875724ea3d0cad9556b865e2244b65963b0e7e37f29f5c2392966483a9add3ad1ffe4d6a791cdb1229e4e84791844527e254e409493ea9ba7225c79096751ba63ca2b9bc29d1a1d44b69d6935b9c965c2eab993c7223d48fe05980b52e5d39ae7c99696ace759cc44b5779865e5de27b9d7cd2d414786447804f04ae0e548f08f731cd648fab65c8910f264134b65970b095e4cac78392251c523874830935aa35f52b476d56a1912e2134b5056a78b9e208c30b4e6397fa3d9c73151cdaf7a15bc2b991cca39356549d6517d8ae615bc8be57cd88e22252b8ed1352e3956567b39594a94743ec8f694a2a3ef19fc8fb54ed900653b2addc3951b5e55ec8bb808506d64c7c1b0525faaa236bc92f50cf911a4a245108a0b15ca406c86751818102542a6fcca911d6a2b7479f9766a3771e948dd55f1a88e224492a8f070f263dd4af88e1f1bf24602ae2d5972c0151f62248e1d292651f4b7f4f23a29e580c9d0503b824e06fc852539b83da07dc9f854f58a2e53d2ab7c5852add53d635394f4a7274e4ca5a55f78dee57dc7b893731bae3c1abafc23902e9540ea818e20aa7f4034a9f4f1180fa08641bd90c0aaa7115c0db825102860824aa95257809a4792a59c88d097614643c98f87089252cc97b808124ae3c442f985f7286e5d7cba5525f95ba554492f914f2a4a43caa85d37d111a5f1c689950b293d36ce5dd951f240a36ca736cb05160e410490886851cd952f656e94bc9dff08e477f4f7995ba3aac5728ea5296a3de4a4a939b299552f6ac38eb6a5770a4ca81510ba59a06dcb6d4dc98c7a223c3528dc89d4f446c8804f0d9a5638829c5d38b28ba3c1aac2c88f15ba43e488d95832cd62bc45728af915462a448a48ffd17763d948809103246a3d8cae19265175a47545e193ad2b0a49429e1d00d2786566aa9fcbad23aa2f0c9d695512a7e4942a78cda51b46148c81f50199b5218fc79553279ff64d72727c63f1c9d4996acd92651b62453ca799494aa3b282ca8e888ca4a3444c7b091df24a1565e505959711195de614e949b242e5de49935585980256145f955c395ba) (q (ReplayFast.packedGroup 6 0x3d9493291d51cd6106c9e48b1b112222347ae97cd036e2b7489681c3037e07048308c83183a433c510947918b63d0a735d3c91ece2ff45f78a0b21f22b747538ba31d66446c867902f2aba4f5c7b191112f9a06dc5788af9038628844468c692be239ac5488fff1e1658146d9512daf9a44b421b8757038a41ba896d7cd046222549e48f6717fa2fbc5d18a0b21f22b74753911b111e2a94917966b220a2c6caae93d71ec6444457297cd036e2bc457c912d038206fc0e1888d08423074959888f084244b4a4297cd038206fc83097bd036e095c0e1804f072a071444693c72a1211b47348fed0f6e21740a38f5726365abca6690112d8635f491152b3952247f48029149256654d45d6903123aa385c9e38c1d1ece47549d681c1037e4184210911103862fbc448879317461bdc9db95172a4a4c5cac88bf31ffe300464196972256494270bd34d1b6631a47ff8f9319065a5a896d7cd0462225455293c91ece2ff45f78ba3141643e456e8ea72236223c917966b220a2c6caae93d71ec6444457297cd036e2bc457c8f732a3e40c48ea81c1037e4f1c21b8891111a10847979061183a36cc7ff93ad1c96320c8968e17225731a4a3c8c5aa55b282c4468a21251243b27b9caa52b8a223a9c1d1fd25655f7e8fe97dea43b2ff490e4f6d8b923db2858c897216241a29e4d7cd038a070cb76c8970ebe217c9e396ed27913a3e7b38e8eacab59549c157cdaf9a2252896cf9322595f3644688912f9a3dcc3c9889710de1494956912b0c7a5c3cbe688971ee621bc4468525112218f489586a504724f043c98f872f160e543db885d0b9e4b74a1a8edb0ece3fec8ca8f5924ee50b471495052dbe4184b7287cb20424c7c7fc97db1a1e07d41b3973aa85b22347b997cd112244ac44b87b710de4b743b3938aae1f224c37b970f285a5d849dd8f85234a452ca82868f25aa211c3eb87d11e2642b27acc8910f2621bc2928f870ece46547fd93110b9e1edc1ca863d0d4a08e49d89497219a526c7ac928b06ce4ba471495052e1a4184bbd96e4a5d30cbc14e88910f263e2470f9197258258ecb29906125d2048c90b9227126a5b2a7acc32f10de18f411c88910f261bdc7ac97610e3a1724b65970d1c0d58e6b1c8896abef38acafb9302af17223444897cd112e3dcc895852510de1e4c5d18a0b21f22884944945d0d5618f49e093b117fa2a447568f0b1d6a46b48179101220a5e2c5f78f6721a22b7411c94b5183a3e1c7ae88931776518c9c5914b232a38a48eb85c92a0a5c34b7293c32f9a225c7b9886f111a149489586ab0c7a2244a2e90d10472282c9d88a9121f23ab48d68a2125123ad48178ba32202441456e94b528c64e2cbc587931f0e46548a595052dca1724b868f5d1126475c5dd8c1d27823d9c5f78bfd1eee3ef48af939b03e607d40f88209041a5784adf8c5b2ed63d94ae78f9310ba4b54a6c8c832a7e50d43e59555265a505c74e8ee72f022a8a9e1caf11ffa58149eb8f651ec64f0c6418f9310ba4b5494596af2e92517c3ed87cb287e020403b8c5b282e54fc8de950b20c23e84a5190fb1c46513c2048c691c66506c023839325e64d7aa31c89711221e4c43785251f0e51746d49261a4c2225a868c8970c7a1494437869321a2518c6e08f0709da54f2bc5c8970eae5e2cad94fd388ae106c14e8d0f1fa549863db96f6a257223c50590f9154a48bc7b988912f9a22343c9852520522b74572912b15e22be493088970f6e217431e886f1f0e4b743b391fd1eba480c4498a91072a4524a9a965921f6095c8e68d4b252a4be2b2ccba32f9a22344488793112e3dcc4378525183a3e4c3db965917de4cf444790290c7a2174a1a8f8725ba1d9c9308f5d19062a94505920315224524a5e91e1112552f66348bfd1ece43e491791ad22022b74b35910515ca47f4a5e93d71ec644445dd8bad20622f0c8ea8fa127d6316a895d261111a3dccbe688970f6e217431e889110de4b7481496af111e3d7411c889308420e548955261911e22347b997cd112e1edc448879310de14947c392dd0ece47f45d18a0b21f22a9491791ad22024cf48148add2cd6441457296591ece2ff45f78f93183a2884acb92891eba480ca5e889317762a44bb393d71eca2eb49308ec920622f0c8ea93ad1c96497c44897cd1ee622343c98525267a2ff444b87b72cb23d9c5f78ba3141643e44478aa5245e46b48148add2cd62b9442e863d10de3e1c96e876723fa565ca5e8a212512480cbb3903123aa3d745dd8bad1786224c880910527ae3d949308ec915223ba4ac382392d5e3e4c60e96b31f7a431ca288c692aa2320c9ad525f95e2320c92f8fff2e163d9c8ea93ad1c963ffc70b920f18b54cf644b875f267a591a863c88d2f9a225c7b9886f11223f545fe87930a4a1edcb2c8ba3111e40a460e8f5d112659f47c9829d218e520c62d8c832dc1596644b8757267a5962b70cf671eee43ec5dd8bef2a7e5ab4a28543faaf650fc03e91a92a7144ae95d912b2dc14ab6424880d25595c2e634970a9c2f317470b8f93223d4ac65e78bd12562386c7c196231145431e09790c721865b72afbce711f99520e22b808706d6520ca6490b69fdb225c3db8891101e3fb4afb946d0f92148c96a5509911e2244bbb8f2f1ff64d32a36c8910f261bdc68e871d28d95bd6a7896f4a163) (ReplayFast.packedGroup 6 0x368c38084cd2a061a948ca9759247214dc9ef55039e865afc75390d30e02404c44b8871036e3ddc62d97cd2a4e21743db915d29da22346e391a31ce231a444a92eb17de307450590f915ba446c5488ead2cd63f947b38bfd16363bfcaae8f8d2c52477cb0294b51cce1ea4074958d2a064dca869c89508de02348098897047221c40db85cf10ba1edc8ae8f6f100a468c7388ed925d65f3491095271fca3b9c7f890d320023f2ca668e29280e3b1477292e5050642342368391281253fa8aecffb112a5f34962915c9d4f173c809889710ba282c87c8f4315ba446c5488ead2cd65afcbe69527112a3f9477387b71d4e3d9c4118bb917fa2234510965b2512133c28c87a90d5e5f5ca5a84ff21765404bc4956f2b821feca9295db1ce21b4c91592b315e24ab487d95ad205e475c44a94ef2f9a4b1444685190f5255bcb2d85052fae133ca938fe51dce08e420588232026225c6d28e250e023874a4980772d4643bc7ad91a1079e450c7e5967927c24fb40989756a3af387c79091d71db62c6c425931729ce41bc7928c1d23be404c44b885d0f6e3e4c5fe88951e423b6c4258bef183a3dfca3c52b390e2197c22b94cd248958167c9911d18b6225460e901316365254926906f275a3e548888d912bf641527a1d0132d4151e69d68c012be33d847d0d0ff1ed5554680996a09fff477c7ff568da1ce364482a95fb1f2a43fc6348f612aa65a32975c8970f6e4f1c87e4fffa23a41bc87393ad1ffe3642746cc011ec24f1c6d94f6ba3a2584eafd91112c25448604297d29dbf1ac476f51e786520cb48f39492a22b44548908f6b1d1a4fa26d9d5732242439c6d993e8a4bb31a492e4f4b90ae3d2a739ce7325d55c9e82a906f2e4d36ce82a8f932bf53ffe6d69054a4bb55cc62d8f9324b93a3682a8e8d1f2631e2809c471112957dea7994cb06fa4e629bcc03703664312af2c893008a5792b93d3ad1b5b3e54afd55ab9e9a56aa750d51d1d4148b672b8ea0ab6356c4750551da45e56c2bbad7af2b614fb60b68d13058e0b249f65491a7c62b7498b94912b89500e6ef90e9a1d2500ca8f543b911e013ca1d83d72ee93a3e6d8914f29e5573e5fe8f67205e411cae75135a26a5654747502f9772224c81795cf2ba3574490254e79772224ca9894e69f1f525492654e1a1f2406c8d691fd2a6d410ea9d8e209e3f405c78f5113a226410ca704f7f97723dfabacd7591f1d55f62c2957c9e7f0ad4bdc5053ab264b6c829953aa9cf4f2cae894e6a26354bcae88f1eab1f3d9c8895091a03642427b6d3951ed9570675294b51d6e5704af0555795e25802958c88f154a47f487b538d95ba4e326d7cdaf1b724ac26e9cda31b56374a80cc8971b4a406276ccda71b563b62bbbd777111d33de67b9556a45f43e49179582af5f441c87097ae9ed731f47b54e8d98fa3a32888cc7b1ed557ee63d95faa22b317c63551f1975e47c2873cc8321cd5386a7091149ec73d8c88a55cfab9e4442817d4e12221444ea7091129d6b3ad48175537aa6e40baa73d4e72b1d5be6b7c888ca02b405489856d3ada6223a9c6d38d1e7d47768ee97cca7074e349c155c5ab8a547295bc6fd256d5806b00922c9b5336a46d6538da0364e32ac3d01b154a3ac49c69587111d576e88195da9f1b5574be795daab0f47f4ac354d78472535a9b7d36f0f4252ac3be4e6ba07a5ad409481e49edb3db470f4fd7956e2ae4ac98fd6a19f225c423885320c94abea5592ae9f173e2c1a1512d95ba223c50590f9154a48bc57295972705396e2648e5a9efb09447be4e83a9563a0a80dd01b2b05402e267900aa44302d49104e85af9a3fec15a841b29ba53de9df97b8a0171ea428c86af288e4d54783900b29ee3a128c6ca912f9a4ab4b3793171fca53ca792d17318b5461e7e491871e4945be806916f206144f644984c3096a4a9489e96aaa2bb53bc8ae5167aaa62bc2a77c3b529dd562644a841d08060ea4ac490869beb1e3c44b87571be953be09f81bf29dd45769d292211c3945ce20892bd22e608e48ae952721ae459c144844929264f84a3482c9231a51f28b7d16f17754f26aa98af11ee5562686b95889dc33b8444757cdaf9a070c9e457df911e2a94bef4f5fa2ee3d7a9e4d6a1279156e6447836506d245e4adc506f97fa3d9c8ea53c9a792225c0e197ccacdf4ab4b3753c9a792224c4488f5d11194f269e487572f9a07140e1906ea7934f2411897ccab93408421095c8adbf1edc4378edb21625b7c78353c9a79244b444a90cf141643e456e8ea722365f340e28ba3111a2c6c0e181b7037e07047598af120c230747358bbb1f1a39ac5dd8c1d112244b444a97cd037e070483081b715e2282c87c8add1d4e2e8c58d8eb303864f2486783951ece2fbc5fe911b111a0a7420d972726f257dc6878aa32b060ca49e883b315ca59aca4d922518b642cc57c955d25b64caca79949527ae2eb48188f63178644548ea91df275a320c843901328aa3ffc7f98db32aa254d4abd91492f2e2a427c6cc691f261edc42e85cf1db6320c7c68c5b1f423ab4af88a909f432fbc572966b15f255749eb8f651ec649949e38fa09f1b0e5499387cd00963e32735c8911eba2232867d7cd04624f247b38bef225a2ff450590f915ba446cbe68ba31122223458d81b715e2320c60e8f5d1776433c8178af92aba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d564028f54a02b404c7a1888f21de42445f78bfd14162a94750922f2a3a4bacbe58b1b2aba576c7b396292d422b745788f931772225c44a888d1442565c94485190f524e0cab7924d20de40547c08c69183a3d749d68ba51c96481488e90e71b224154afd95731ec2516c6005015af9a2fbc56e8aa5111e2ee4809889514162a447f2917323fa4ac4a928c69202a3dfc60e921d2e3a398c90f8e4b278e4452a2dcf7f28b654ba7c0d7cd05122254201841d0752435c84393c71f3e0aec76687812926450c7c05091912e1edc9e390fca1df404c44b87b7111a43bc43792dd0ece1d949019090a5372254be692c525363872848d013112e43bc31e885d0f6e4244b9397cd10de5abca1a888d112a149460e8f6717de4bac5788a0b1e862a94917888f20522b748e18c5b2a3a5f2c7508bfd15223f94a93840b23fa45748a497df2dfe4cec8d08eb718d253b471980812bb658a48ef911121f62c147e381d3293d43be62d8a0b1e862a94917951d25d65f2c5789013112e3e4c7508bfd112a5f344468b1b2aba3074aed96a115ba470c8778bef1ece58a48ef8e7321223d0c8ae888e9ce731a488e90e71b224154afd8f95275a4754926949527c639caa2dcdb11b723a3ca2d50efa026225c3db885d111a212c76d863f21dd424662d8a0b1e862a94917951d25d65f2c5789013112e1edc7c98ea1111e2ff444a97cd111a2884acb928921223bac814851715ba580475d95db10de51143d492dd17de55bc3b387651ece480cb148a911fca5d9c8fe9525249a43cc8378f7f223230047318c1d2be13bae62d90131636382cbe68a0b1e862a94750922f2a3a4bacbe5955d2bb62ee4446928920265a8489695ad2b9e2fbc926906f2232565c5108af115ba58047b38f93112e2ff444a8c1d1eba4eb45d29341240a439c6c890552bf643fc7b08c011efe5386a978e8f262d382e44685190f52225c44a878f0eae4a0a975d013112e1edc42e88951e86223cbe692eb0806382ca708eeb0c7a0a242248ffb10de49ac7668edb25ba53343e687d90ece3dc4b458e251f8a41648b18e712e26577a775cf4320265384975888f2d423baa7f0c4492026225c3db885d2f9a223476d94cd20d21f343ec933b0ece3dc47f0968aa9c34bac80988970f6e21747a1888f111a5384814863d0d4e479c44694e12026418c44b51e790de479c96e975527fd53865058a211e86223c4469289154a565ca7097cd112a4bac2019013112e1edc7c9885d1d422ee45fe8b1b2aba576c8b68bef1ece0a242249629183a3d74b508ba5225a4814926906f275a392c9358c6929da44748738d9120aa57ecab98f6118023dfca9794911fd549ae447841d2aa649ac1d48e7d1f5a5b8c71051e7911a146422497cd112a100c0db8fe52a4e4af49078239025e479ca0f933b29da4602975cf43111e094480988970f6e217444692eb0c7a21bc292967f1db64b7442487670eca5a3434a918523224abc783868d2efe36ec35086611ede3e5cbb1568da026225cbe692eb112a2174b46863d2e4e1edc43792dd0ece5abca66888d0a4a3d0c4479029036e3f94a93840b04724574b598e2126764684a768e330506020478c8fc72a163e7ca558ecf026217343439084ae4f225c831888ca5d75a347a1888f183a316c80992eb17de2ff458d8a0b154a547491796a115ba59ac7c68f672c52477caae88970f6e3e4c42e8bb92f9a4574b568c6929da44747f59726ad1b3d0c44782512026225c3db885d112a5f34446968d0c7a1a9ca7a85171db621bc3d494451f964b74a66956f0ece1d949018fe52a4e5bfc7198e2329da115cba38295230d5a367b38a0b14423d0c447888d25122a94acb94e118b63e4c7508bb92026225c5fe88952f9a2c6caae95db2d4245b48968bef2b5a573c926906f223230747ae93ad174a4d0490296ad2d1945b644b884b0f6e217444685190eae3b6c8b686590cbe132c9c351119f26447462d8c1d20262254926906f275a3e548888d912bf641529bac8952f9a3fec766840304724884097905926ea51f2b93cc1d1f26404c44b8895111a3d745d290e71eca3644acd97269e873d0cb5f8ea7217622349aa9013112e511c3db915d1db24f1cb7b50dd912e21743db967521ba4b528b6c89722da4ee2775c8952f9a3fec7058ecd080606dc12b82391dd6488409793a523ce41649ba931d051e458a85dcea71046404c44b888d099e42ecb2d84ff2e713a9e44a8f432d7e404c44b87b72f9a3f94a93885d0b9e3a9c7fd922125d645747b788052d525d647a18add14162a4475690d315e2470c62d85cf2026225c42e87b72d7e3a9c8ae8f6f100a5f34a9391a31ce231a412b889525d62fbc60e8edf21f2446cb358fe51dce08e47b38bfd111a2c6caae8f8d2c52477ca819715278e11bc2369605208253cc8d88283211a51ac18d95f6aa07316cbe688951d4e30747b38bfd20263d0cb5f92eb17de2b7450590f922362a44756966b16363e34b1491df2aba434c57891c30b9e225c42e87b722ba3dbc4029527234639c46348fe51dce4f1c237846d2c0a5334a7995f70506540abacc28920b256d2b54d013112e1edc8d18e7110ba3b9c41197cd111a21bc29293110c7a5334b5783612dbe4cec38096a8aa070c6c84650d3a026225c7a196bf1d4e457476c85cf10462254be6888d21a6) (ReplayFast.packedGroup 6 0x4b14955841b278e421c7f183c72a7643dc58d97450c7a5944bd096af1c3a5564b7f50f7983a22349448a21141643e480d91ad15223ad4ab090132d422b74a5a8f772bc2440c877923517fa3d9c44b885d2f9a225444982b5278e3f8c5f7962923be0a7420d94e308da11bc7c985191546411c5dd9495201a41bc9d6934121ce364482a95fb21fe3d84600952f240a54c45d290f72906414a74ecc69278e225411c888d2512288450590f9203646b45488eb52ac2404cb508add296a578488190ef246a225c3db8f930a3230747b3888f0b9e217455197cd0816224c8238bbb17fa3f8c5f7962923be44748738d9120aa57ec7ca93ad23aa45bcacd94951d3a3d9458d96fd174a18f4b1c8ee70f263e1ca2e97a12d5e1d9c7f791951e0e5c340b65167825e11249e892bd28d25cbc0f893f0ac273e549a096129d1b3d9c5fe93cb20de4eb4725952f1d1940a67c98fa0aa0331a4b798c5aa1df5f3480990ef2a0240a48b388971c16225431e885d10de42c43b28767111a480c7f2952722e63f82877d013112e540470590ef112a457c44788231cca3a146e44e65911e1a9441197cd1e923994b798eecaa03225487795012122095c9c49013112e21747fd8e0b2f9a4f1c3db96f3266e3dbc82c87cd1c4a4b52848ca0b21f228844469289203646b487797cd0a321ea480988971c1654049e388951ece2c6c20182b517fa4244b50956f17de2b74be7966b2aba5344b9c96f3266e44b46348c1d1eba0eec9ec916f174a54ecb14906f275a392c6d98f6118023c7ca5c8449036e5b6aa5ccaf11ee652e49cf54d1912a1124be6823928d25344b425501911a223c87797cd2a024d547059013112e1edcb7993c7288e3b64b7b55019c1643bc44a95011ff65f3444788230512100c8098897257a4c9c82c903b2b6a17443db8805079621743fb55019e2a382c877889527a25f3420192bd23ca223428c87a9111e404c44b95012d42483a705d0ef2026225c44a888d0f6e382cb8d906310de554412b885d0c7a4b749c494352d5e1d9c3b29203112a5f347f2952722ba5bfcb1f8f6eaaa3225470590632026225cb8d90ef111e208c7428dc92aa25ab4b548895111a3d74bad4dc9911e225c3db8dc910ba18f42f796dea0c75c6c809889720c62232b8dce0b2026225c3db97cd112a43bc15a8ffb10ba5c6c210804f04ae5c7c6fa97bd1c6a5214237846d2da649c41ca97cd112a0ad496297772e4a4a6c6fe93a5210e0b4c89352719ede2014a9d839529ba456c93880851a76524c69c4df5912a43bc705971b04ae013cb8f8df52026225c4468823288e4d5478393c721b95c6e6fa9013112e223444788230b9e511c9aa8f07278e43726fad013112e21747058ffb2f9a225487783950f6e0ad444694dd1bea1084027825722ba3f94a93971f1ede2014a9d8e212e3638841ca8e710e3e1c9489088712d0d5c6eb8d94532f7a1c9c3909271278e34ec9b98e1d052e44826facb1b141643e487797cd20265a8456e911b15223ab4b35955d2f9e382c6fa8bef29ba22542058c1d1ece316c5fe888f278e552c11c889521de5f3480996a1112e21747058395056a22340db94972ace5a742998e710e3e1c943c0877d25a2450c8908de4aa97570c9ec962923be5f3444a8e0b183a3fec8778f9318b60ad48098897111a45bc83793ad2682439c6c890552bf63e54634841b277e421a6fac88d278e37d2705d013112e1edc4468e0b10de552c87797cd2026596c70591670f52225c437888d0a2e225421087b7056a3f94a93885d0c7a50d4b5796ff1c6654ecaec94ed078e49c28b3c89720c62232705c8952cb6282c87c888d2512288480d91ad1f26316c8779013112e2ff458d8f672d4214643d48e0b15ba55bc5f7966b2f9e55748b39739154a44b479793d9183a45bc5d2962923be41bc9d6934121ce364482a95fb1f2a43fc6348f6118023c7ca48889508425f3415a92712eb60f1ca92953b262e4f2471057398f52223428c885d0f6e208c2e786af1e925ce4bc48dd0a2cf2c6c50590f9111a4a24510901b235a404c87797cd2d422b74b35955d2f9e596c7058bef1ece22542108f9318b60ad444b8bfd15223f94a9391fd1e16500c9ec96291e5e30748b78ba523be41bc9d6934124e2439c6c890552bf63e5487f8c691ec20f1c600953b1e3e38848b3918cacb7223c26788232026225c3db97cd112a43bc15a888d10ba3c542e786af0a321ea4b2d95772f12141420d87fb0da648ac75c83cf2f7155de41195770f52223428c84cf1bb253ec9754eb984722254be6840b111e38c42e28eb9209e48e49c293790062048c773949326594bae9b285c51f9143be87792eb2026225c31e8f43111e40a43db88952f9a2234437944525ba1d9c3b292031fca549c8b98fe0a5d74f1c8098f43111e43bc8488a0b154a48bc9758b1b112e21743db96a115ba2bc48e190152b124dd44468ea11eba2e929bad7cd05122254a4a93e326ea0ec467b8f552b693a8680990ef1e86223c44b885d0f6e5a8484890152b1253b46348895183a3fec5f78bfd14162a94750922f2a3a4bacbe58b1b2aba576c7b3962908925f341448bb9249a481483793ad1c9636cc7b08c012a5e2f3c6d8914f1fd608e49108d6d20b20b14ada90491a8a4f4c8f28e71065e458aac4cf43111e43bc80a95892f99)) (q (ReplayFast.packedGroup 6 0x225c3db8ffb056a0a24224812f22cd371e62d8ffb29ba371c63494471776411c58d8a0b15465474ac18add2f9e4434b35955d0f6e3e4c60e8f6717fa22347f18bef2c52477cb0993ad23aa566c7b294a71749559e9e390ef11264ab4b978ffb112a5f34a6e888f1b8e31a45dd90471636282c551951d2b062b74be7910d2cd65574ab395c32b5a573c11c840b1f2630748098897111a3f8c5f7900d20de4eb47258e8d2c26481462d8ba505124f44224812f2eca4c9c28c8f7523ca535ca958ee71c52545481f4dc7af9a2254a7bc2b5083653daab3caa314162a448a490ef17765f34449904716365474ac1972f15ba5f3c88692ad183a3d9c5fe96ad2ace4f1c7f18bef2c52371c83793ad1c96525a6e3cfe317de43bc44992ad072a5f342998b1b14162a8ca8e95832e5e2b74b35955d2026225c3db885d111e411c5dd888d201a566ca018f652dfa478c5d28dc70f263e1c9c68ff71cce4aecac68e20ac1f048c9f8572fa0265a82a4bcf93036e4ab47fd90ef1126525c634808d072a5f3444a82b52026225c20594dd0472584c62d828927a21124097972f264e4164b0783c50ba25f14a4688051e895116a2288969fc7404c44b885d1fc53a768bb931ea55b4ab480988971d3a21bc44686950a2e4e5c31e91852c7217ac3b39672a55b22548778893255a1084be682b52bce404c44b87b7141643e4510888d2512406c8d6904717762ff458d8f6710e244f422493d12d4243f456e946917de59acbe7955d221a58a47b9913d089243bc44997cd20264ab4b509469112e217444a93d1051221c411c840b0f6e3a7444694472d0a0ec482c846f08da529c77b8031254208bcb9696b49ee744b4ad68c1d1ee61124a3490ef112622549e8823908425f3415a81b72d5a3f14bb495f49ee72bc47b990d704722254be68d6d0062479470e81332e5d435e86b8c692d0a3a341dd95312a76585a86bc44928d204bc11c88952f9a435cb6e8ef7045e4df289ed7cd2026225c8778893255a21c47b38b1b112a108415a95e70f6e3e4c50590f914422234944901b235a411c5dd8bfd18b65a8487e8add17de59acbe7955d221a58a489e8aa5225a565c806906f22325a1460e93ad2682439c6c890552bf63e5487f8c691ec20f1c600953b2a5e53cca989491262e410caab513d9ece2ff480988970f6e5f348778893255a21c487e8bef1776411c5058a21111a4a2480d90f9235a2c6cb508add2f9e4434b14966b2aba217462d8519112a108415a95e71f263a74a2386af2d0a30748ef94a7174a3d94acd906f275a4d048738d9120aa57ec7ca90ff18d23d8414e8c01227a54bca929205292a470c57896ad2085529e28c94a7112d410e44a90ef11261084be682b52bce410a956ce9d111e4ab4809889727622232956d3c7111e223480988971d3a43bc44997cd255a5a848c38bef20b6282c5109289203643e48d68aa32b2e54dcab08b1b2aba440c91a8bbb271a56b4ae7944710ba14643db9047183a5bcc634919b1d19461e809889710ba21c47f152ad911a404c74e888f21de3d9c82d8a0b14424a2480d90f9235a2a8cacb95372ac22c6caae9103246a2eec5fe8c5b255a2fbcb1496a1271a40348379119278e404c44b8e9d111e511c42e888d21de224cbe685191ece1edc7c9904717762ff444a8c1d275a4d048738d9120aa57ec87f8f61180254bc8cdd205174a529e3c992551f0e4002956d013112e1edc9e390fc9d3b225487788931d3a1084be682b52bce102c44685192026225c43882391f763b9c42e87b71ffa4ab431e86a72c725abc83697a10eca4ce442496ff273201f47198301052654ec40294a707020df47a096ab2582466c2bc91871f9216141e48d890b8e4d94a0487f32a664e14745812f0dc63a4480793cd265e384487552ada0265a8444b97cd21de224c74e887104722254210840b056a4ab495e95cd025e11249e891e527f651a49af81792e5d4ab69568af11f26316cbe6901321de224c74e8897112a1edc7fe8bef17fa3d9c44692891442282c87c901b235a2a4475a95612d422b74a5a8f0b23fa3adc88192352c522eec58d8df9201a41bc88c8c1d275a4d04823968521ce4fa482a95fb1f2a43fc6348f61078e3004a9d952f231a54c2956cf9318b65f3480990ef11263a7444b8895056a1edc7fe8bef17fa3d9c44692891442282c87c901b235a2a4475a95612d422b74a5a8f0b23fa3adc88192352c522eec58d8df9201a41bc88c8c1d275a4d0420593e50842579c438968521ce4fa482a95fb1f2a31a4821c3c72aa6410a7fed3c721f93a7644785cf2026225c42e88952f9a102c8778893056a1edcb508e9d18b604bc2248289257a51a48b34e9da78e5f3444692891442282c87c901b235a2a4475a956120265a8456e94b51e16223c74e8af11ffa440c877923517764ab4a5195ad2b9e30748ef88971eea225411c87b71f2614647b385cf10ba102c44982b5208e2ff47f18bef201a41bc9d6934121ce364482a95fb1f2a43fc6348f6108363004843952f078e4814a98953b174a59bc3c98f8716363fdc8ca863d04624e2c19796af29ae5c3468996fea2cf416484383c5100a505a74ed0132d422254be6840b21de224c11c81b71d3a459c62d4e9da0265a84b568f771d3a404cb5096ad112e1edc42e88952f9a102c8778893056a) (ReplayFast.packedGroup 6 0x2bc7d5827f1f52225c42e94932c4e5a946a78e2529263eac13f80af1f5245ac3de9633112e2174b1396a507060ad492a92911dce45c49e390fc9a9f353c7128fab04fe02bc7d4916b0f7a4f1c87e4d4f88420a5c13f82b5070601fc9f0903724fe4e6477384471a9e011c9ea839307fe56e2849ce2510ba589cb5280af1f5609fc7d4949307064d74bca916b0f7a3b6c96282b5111e52b484995c72a9e00e4205979f02624f549ac940d1dce3afc18487ff0ffa45c471790fd1e1e21ac433870d21c645d2b19c3832a9e3ff48b093e0a127223c92a979eac4f0e0c0e281c3037e4794a49827f22d65e543de8edaad4b3eac13f8e25292645ac11496a1112a08ec03f96a5259e1ef4aa48383056a111ca32976d24aa4f1c23783f12c4e43f472f90932f3a40f4b19527990e25a84055823b00fe553444a96a510ba4b3c7e587b71db6369c210946524f208a474d5279ad42519c44a823b2a920e0c31f864100fe4b3c22384452a9a5194264925524f2061411a803908164d3cbcf5279a38a1abc1c182b5246e108403f8191049a096493c935f0f52402cb12951300764d2484a83ff25915e3eb6493bf258e3bba8b4d46716362bc4b5093e315ba2884870911b2f4e557444a8bef183a3d9c11d807f2d4a22447c491692f1e5a8411d807f2d4a21740e28f4526025d946a88227112a108474d95632e5d5e3e11a92cf049a0964222844727425e3c92a818527ca10047d2945507e65e741c78fff265631a4a0c92091bf95e3e5528f3127ca5154bc74f31901e5e3aaa6cd431a7e4fc2a32cd4728c95e3eb50807f04764b3c2248bfd2c522c6c9f18add1442438488d97a72aba40c48378c1d275a392c9a096a52df6340c87393e92f1e4154aa695fb21fe548478f952f262e4814a9a8bbb1e623ac2724d6a1047601fc9f28129081210040ee8e49042a584a8b4c89115e2225421096a1047601fcb52885d22d207147a2822526025d946a88e9b0d5e49540949563283a19bc3019784a2d3519c05788911ece2ff4b148b1b2d424f8c56e8a2121c2446cbd3955d206241bc44a8c1d275a392c9a08e25084208ec03f96a51a064b3c2248fff21ce31a49f493bf20aa4b1cafd8fab20c208a487f91692d025db4a90932b2f1e495478f8ff32a9a2a4499a4f45838a3f2c76d54678f6e519abe2d14b0ece42c2a33c8950c7a2174a33886f10ba18f4b57807f2d4208ec11892cea8cf43bc23894669fa3350c69f81dca60334fc980573580fe4b3cb9a91e5286a3f4481b5301ad42350c7fb81dca013340c67f8cfb048a04a40ee821720124c02733d6cf0cdd3fde3db96aeac27491ca1257659a8e5d92979cd151a32425aad5d2d32b5615fa778c891174a411c778910ca61f47949878e1cac6b58d418692f2a21f316c8879612a92f47f475b537fab3e3ac4548920314193c0e7818d0f26fd57763c99542a89b02aca265699a23659acbd396992f65578e6818cff2bc6577272cc38305064e64a6a8e58a07f00cc0cb975eaa575a848f7828123c9535e6f39094aa27387c91b95129cc34a5c90091e51cc2388297ed37325fa4262819d6a1037e40ca9a9d1e526a54c9e7d580dcab9b04a422495cd2ecb35340ee55cf81f60dfc06e4f1790de14c478b55e9870657a444851179eba1bdc88b8531065e57a4b485267836e499a7a4c891101e1bdca2386af24aa3d24783914b1c3e4bd4361871b283145965108add28065254758963da0fa58f2a63c1bf298d52eea5d812f22c9529e98b8f1f2a41411675691c32d422b7287ad0f52202411456e911aaee700ccbb957c7881600e40b5524b880a492a96bc245112200e4205915325ae5f1c862539395224e4a7f1c6b30d4a08d2a8ec8a12812103c862516780fe092422381e2a78b43bc9e393c508e222529e2c8970f6e4f1272ad0ef111a21c472a4dc7a01a3834acd53e9a78e4fa2a98d5312a1f3c7ca87952e9cf34794963513597de54bc89a521ba43639e289cc6b30452087c2bc854522713d6eb7c85511eb553dea7b8894aacf1bdcaa255a1807649029c9d49527265254a0195a129695bfe7c995faaf8f3b3481c55e5ab3e500ab49c53326c55da610081ff2659429e4498823214d5b667b38c5b2a2e3ffaad0d5a12aa95726a2391c52cc55a86b508471112956be3d495aea88b0a74bd14d7f9afe393c91b552197fa3d9ca904e85a75a22548ef96129c8b14cc72254dd9d56470aa77d4ef1f563e6277ccef911295e7603f97b1088a5e727ffcbfd112a58a48188ffeaa8b1d5caa2501385e20bbc92c54c19dce5302b97c6af25154726acd90311eca52548e48bbaa54f1bdc95392551c3d4726bd591c2ab1f563c8ef952f2392584a956cf932c2543be44a90ef11264ab4b9783952f9a0ad4bdf90131ff60a5ca6e823923ca387409193f1112a43bc44992ad072a5f3415a972f264611bc236903ca027404cb50572fa1de224cb9792ad2026225c44788952f9a21bc7428395056a223442e863d288a173c35293b108165724b979013112e217443796d8ab9308e43db96392f425abc3b38765232a572480988970f6e08e444a90ef11264ab41ca97cd056a5ab40db92bb2ed25a4ca0355c9ab925794a9482312f8e5bfab97d3c72026225c42e888f0b9e5cbc44a90ef11264ab4be695671b8e4ab4be690ef1126537444a840b2026))) (q (q (ReplayFast.packedGroup 6 0x4d1e67c9347242e3472be0c89308425f0281cc891056a4a42bcdc42121de01fc11d96a1036e094423781f503e607c40ef932d088e3b9c8bc979aab27217444a90ef11261d5c19787bd106e3fdc72ece25084201fc11d96a103be06fc0e091e520c240dc811929f045e4cac7f98e5d22865a4268cd6a121de01fc11d81e703ba071442e8ff69a2b345468c80dcad7f1acc3539720ab972174790906ca15f4f1c44a8471112e42bc42595cb28294f5642e8896a15f225485793d5112a4f148fe96bf2f9a0ad4877888f04722adc42d87b72b26071481c955523fa223c9e296bf2b26071481c87b721de216c44a97cd056a102c446823915722adc31086252df638bc27e92db1d7e478c3af96f520ca433c236846f259a5b1c424837d02be3b447eb93f1268608747239714aaab555403e96f50ebe11b423790651f96517c735815f2d8d42be2388896a3c713f46db91e31f8e3d1a81cc4711129564e877885b2b261d7c858559388e222529ead3d5112e564c0e281b710ba3fdc03f90392dfa5bec7738349234222441c491fd111e173cb50823915722adc310862523c647d46fe87b70ece1d9476d8849108e1abcb978f331e965d24a27850511465554711917703ba43043cf87450262041cba690af286e38142ff87faab274f5444b903900fe5a848fe888f04722ae455b86210c4a564cb778fcb1a5e225c1c188910ebe5a4c9b54d2fa84a35cc69756ef912e1d7cb774d73a84a35ccbca5593912a564c55c8ab7036a3f8c22297b508de491abdad7b510ca3f8c7e591fd111e416cb7e96fb1dce4f5444b96a123de1edc81c807f04720d2c99595231c6620048d78e0325b61f8c1ea83cf07a6515409890a5293a3da46ae9086aa4740e403f96fd2df63b9c1a5932b2f6a3f8c2228fcb23fa223c9ea9523273222448fa91e31c4611b4b5091ef112e08e47cc87b715722adc3108131294a1f8c40687ff08de3f5c71b8f4b2b513e669f891f710ca07d42e786af09f219a27a5c8211e955ed67f184451f9647f4447846d2dfa5bec77393d5112e5a848f787b7207201fc11c959315722adc0da91f52f6a11b481c959315722adc0da8f9923fa223c82d82391fc607549898ba31122111423696fd2df63b9c8fd8bfd27aa225cb5091ef2a2e316c81c943115ba395c03f8bef2b262ae455b81b523c647d419f97a51e9a5e444498bb9205a1bdc41190a91c5e4b6c6b790cb1442429cbd78b1b2cd655747c68c1d1eba4834b148a0d20de477cae193ad240a54bca9090ff1ed53e66237979caf6b4fc4098812302be5ed4222959315722adc0da846f248d5ed61a5932b0fc645dc4008e2f2a46522413d97b511223eacbc88f991eba224a7f1d1fd111e11b4b7e96fb1dce4f5444b903900fe5a8411c959315722adc0da903303c60d24760837f08de491ca2196031b1a087413d973f10ba173c7d585051fc619a2bd2d7b52f4a4b6a9eac471112940e619583292072225c1978dfd2872505281ccfab29262ae455b91fd111e06d482d8239065e225423690392b2601fc6fe832927aa5bf4b7d8ee722a63dec1978dfd00fe5a8411c83352066078c7d594931c4a58e41bf88970f6e37f42368239046a11bc3598d992886491c6e9821d2de2173c78d86fb25ea14147578e3a9ef7225c3db96a1005a494c06e87931ef608d42378d7b1f9611148328fd7233a21946c0810525b6521c28c8893216e0a4c6f5958b299135ee35996fd2df63b9c197807f15722adc0da81e31ca234ac96d8d6b1af6374c80c8f892c91454eb5088910706454a6bdc1eb288607a46bd835aa073225c3db885d20d14f5655b91fd111e2ae43128621047201fc1978dfd0652225c3db96a12df65bbc9ea90cf1f962124a678fab02be05849b58ed111224bf41c18f9f01ba34ac81c536b912e37f411c96ef299e057c42487b7219e01fc768930d25fa1bf4b3a4dfd838637f444b52d7a2963fc2ba0caf103ea07ccba051539122454c01c840b112e01fc11c832f065a524c6fe92d726d60cdc6af92ff1a564c9a697cd2f25b537f60e2885d2161364e22281e31b260d229f2c847112d558e3af8896a69f0714b764ef99df2225c7fb97a10691472644b8ba311222c6caae91c9183a4d3a964c8970c7a5e64bd09424ac4b1d7cb77534fa7ae3a1277cc43d06560d226d9cdb31ed631a487f841d1df2316a9b8d0ef2f9a22347cf82b526e24dca833c85d20cd439611d90e4a0cf3c848335791871e5e4272fc88d00fe08ec72f92cd04fe3982bdfc893072a5efa7b4cfab29264d4ab7ac897111a43bc3db930d0ebe5bd29ced39d1ed145d6b508add14425ebc8e191fd22c955d63d284c30a0616028ddd1bb2ae955fe7d2957ea1c7547ca4a963d21d93c3e9e58c691f26563a94cc349240234bc94c5393a0624e4cacd507b807641eaa4bcadd292d4e4e74790faab872a8c548959f220e223c56e95c31eee4e4aa07c4f9281d4d66bec8e1c9b33354c6c68d99114156e644b8b1b10de56e487781bf0f6e50e4bccd799112d56e69e08b1aa7ab225ca1c96eeac67225c3b3864520d1442e44882b50816442a6a7cc692db15746299853104695396acd94e51c1a5742742cbfd20de3d9cb148e84ad4b59ac7c6579990ba5e62849c8970c7a21743ab886f2161454e20591529f5302bc7128fab04fe3ea444b90931c4a) (ReplayFast.packedGroup 6 0x2fbc87a9103246a58a48ef93f90ece217403f81df1f964b5caad8447042a083c724949524ca481483793ad1b66519c87790e52ab65a8403f823b1ece495437e8aa52eda09649d08f309b67224482382b52a5e54846d9575faf5e2a9492a88910072102c0bb4e499d0e1d5c4499467163621749f188950ece5a8487793f900fe08ec56e8bef065e2a44ae3965d2d5a4ad45d18c5b2ab62bc488d90f52f4e3accaae92351c923074877823b2cba316c5fe8f671126519c58d95c717462a4495a96a12d5a2bc487a8eb327c62b7488d97a72aba48d4b1491df17763d940c9975f005a21749fc807f038a06fc0e093ef20c20a5cbdf8a211d56470c932906f275a3fdc0ee944b255939260ef94cf21ca4b5c5108da51d563fdc8e18837292a45a2a25c20f00fe08ecb508d5110ba4c049df944b08a61edc72494729d0f5a84877807f04763a1c68c8a91256a5a8456e911b22021d5c87788952b8e2e8c3b38765183a4fe411d889317de0cbc72e8757207e3b9c2368893084201fc19781bf0382073c9f7906106920a5cbdd925706fe580c1088d272a8e5f4a72ed429299e397467995b923123acc63487b71b364a549378af12f325e9c872955d144248d475591c3292a5b6272ed0ef04765a8403f81df088a533c81f8ee71126564c7108e5d049a08140ca94df04265d7c1f983f110ba00b48598e1d1f565afc84f97210a0a18f43364e5d912643bc81f8e21052608ecb50807f03be1114a678ee708da10849fc8e5d24b20d841b1850510ca4b5c74a82bf04f644bc237979c9d2b43bc578823b2d42556ca28942918b6533c54892b515ba446c88095c7174630749fc8f6717fa2fbc7128e1d1ff614bc5108eab2cd64414bb5962923be3a543db97989d2b5a8456e8a911c3a3fec5108eab23864ad488d966b21de3eac44996bf047650a462d95c7174640fc60e93f917762fbc8578b1b2aba3d94932906f275a4d0487393e920aa57ec87f95212a5e4814a4a90e921c65494acf8a0d2afa2a92743c1e703ba071442e8ff69b3743bc7c987b718d208ecb50807f03be1114a67903f1dce11b49fc94511c420a4c6cd8e5d24b20d841b1979921ca3a1c74a845f08de5c126cdd6a121de08eca148c5b15ba2a4495a911b08da571c9fc8bef1b3e366c6d0820529962bc4bd397992391564e877846d2d424fe41088d271cba0d8414b87b72b9638947b44e5d871e551e1c9957fa81255fa68cc8950ece1d94b50875721de4fe403f823b1a32551c68c88950ece1d943ab90ef065e397419787571126225468c979b15e2564c42e8da508421d9c3b28c1d2d4243bc9fc8bbb15ba2fbc7e58449039e5abcbcc8c5b1636439451090e121ea37c42828d2728a24fdc7168cfd008e5f0488788911746450c258880f0dfa4954759974d1c124134552910d1e9a484418c97af2d32420c8e1955d2aa94fdea288a2121c243d456e911b0a5e43bc03f8f6717fa2eec4498bef215e3884aad8e332ada22445d192551d662a9488697af2c5259ac8e191df2aba3d94932906f275a4d0487393e920aa57ec87f95212a5e4814a4a9165160e41f4a928a0d0ca212fc9fb4df1865e1d5c44988951a325e6c57881cf21de564cb5093f91f965e648728a2121c243d456e911b1636112462d8e250ece1d9460e807f17762fbc6f890e121ea11247e58da5183a5a8487793f915ba33e467e97c11746353cbe08ba321de33f44498047229e33e4b508add21c2446c2248c5b1f96108460e93f900fe08ec7b38bfd17760cec19e9039101e1bf492a8aa52f5e5a648e197cf2aba5dacb1491df1eca566c83793ad268d353e4488eb30962203c37e92552ed62a94bd796992386557488791432e9a38247a68ebd219a52546a74df19dce37c482383832d62522494a8f692f4e4624aae8c69220648d47c98e852b3640347b29495174a470c92a95fc9be33b9cb508add1442438488d8c5b1b4a1d9c3b28c1d1ece43bc5fe8bbb11260cbc4488ba3101e49547598aa52f5e59ac8e1955d246a3d94b14926523be41bc9d692ad27ba5d346eb9143141a54548ba932b240a37c4adf8f932a5e3e8272ece251b4a224c210807f04765a840ef8e5d038247946b18d3d206e358444892ed2cce4ca4781974caa8f551cb5093f91f96452cae5554783be0cbc8778f071c5211b403f8d871126070483081b7038a1084a2395471a3a316c92b94710422086c10c804d1e79551eb508add036e511c5528e57245a224c71481c120c22bc40e28421183a43bc03f8bbb17de0cbc5d18d1d1dce495c1a392950422349c10d954704325e9c8828f3d009a013c70e8a21052e3584bd797d3210e470c1c99791044e36146c195e127423c7463a92351eca566c86f8e849b0f5f048d04f3da1de01fc7738349288e2174449935f1e7a361c23792469e7b3cf484786b324253476449804726be346c1138f3ca4af01fc4498ee71c420d1cbdd92572bdd3c0e7a68f029f4354847d052ad98b631a4956510f983a453cbe08ba3177633f487096a115ba224492a8aa52d3255747b2959b20de4eb4bd791c318b62ff47b38cf921ea3accbb5962923be1bf440790ef1126011c21093f900fe08ec9a3d34726be0afc88786fd101e2e8c60e889328de3fcc68e879320ee3d343d586c71cda5554b29510fa4023eac887918918d15556a4a829d1a9d)) (q (ReplayFast.packedGroup 6 0x225aa17c757112d45463db88969a7f212444b531590de4c52ba7c4711129414635384ff0cd940de81b803920a1575e96795d6a0a34144ba75299a59e4a627c5cebf26bd397e7308e5f05060ffc7c54f2d9e5a225ab9bc89308365cda761c0dd0b1642627ddc2451f763b0ab12d625112d501667c8cff1a0250126a3cd471a7e423a766c1c1037e01fc11d83831d9a5b5c8f28fab22a250bc94b802f258248ec28c80dd0b164b4a9fcd6a10eae4fe46d9832f12861d943b391cb015e3c1c37b94ab0e02224471487c122963f2cae54f07a3963c1c6d289430ece5a849fc823b10ba4b5c11794ce9e0f1d7c11d96a1065e3c1c0db93f1040e5e6c44a4f07912a3c1c5788f051b7e36cc8e580ab0f52250c299878109964b4c2a28a0d0eae57a4ba2923318b61d9c3af8765183a0cbc95b8af110ba5a8456e80ab1442438488d97450162316c7b393f904762fbc85793992b8e589c7d491c5299e46245528c692f6645d4b4c87b71f265f3caae93d91ffe2e942f89154a56f224495b93e3220252548ba9045154a415c5485101a39602ac51090e12d422b7488d91012e8a2e8c7598af127c65e9caae93d72ab63c1c9198c5b0eae1d7c3b38943065e1edc8b452b7ae8a02bc05880ab045e288487096a115ba446c8808ba31d6622442108af1141a3d9c5fe93f900fe08ec5f790af27e2077ca678d93256e46249df8e1d20c25a04912827b26560cf48ed907520361cdcb3591c31d7a5574a4a93d7206258a483791df275a564c8e28aa51d6254d498b8f1f2a4240a2ac9d03f2b26388295bc23b2d4201fc0ef8a2121c22b7488d910117463acc5788a0d10ba3d9c9fc8bef18d21edc7c98ff729da55e480d966b23e655749eb92b71442438456e911b22023accb35955d27ae3d9c5f790af238a3ffc5529164a56f2a448718ffe9e0b36cc8e580ab0f52250c29987811e0e132c969854510ba1d5caf480b10ece1d9403f823b065e544c01d909d1e0a043495b956d2c4e49e295bc32f0eae250c6d991cb015614ccaf487a90f02132c9698545047600ec782807f213a225442e923311224adc383941d22c2456c1a494252a2a38cc13d8ff71bce53bc41b8de8a3971d9c4a196a127f208ec6d9832f239633b467a81c1213e533c3d4885d25ae14bc26596bf234d472e3b3876512865a849fc8db3065e472c41b8833106a18fca558f072f32389411d88950c7e10840e2807f046a439435987a9246e132c3c085790aea57a46ec91390a8a196c7ad920121724e049439189277e418470e908722d6489413d94552aca473a8a5c07f206e3bba8e5c9432d4201fc11d91cb037e077c42e8ff6a397250cb50807f0476472c4a1875700fe0cbc42e914b07063bbc7fb96d6a297217444a906124661d7c4a18db30eae0cbc8a58231044e11bc2368b1b1fee4cac44886f717462254b5093f900fe08ec0ee8fa723ba1c6c39b873d1e3a2174210807f04765a8498097651d0e3a6c02682ef009e5a747a4944a9e3b47dc0db8af12c5a43d475996a115ba446c42e88950842316c7b38bfd183a01fc5f790af160e5e9caae93d72c52477c78e86af23553c7655297b323863c74a4a8d572a32539483793ad2da62254210976f27de358484356d3ada64ab475483492a6a0dfc98b8fd91e3e3e828e5c1df10ba3fda78ecf1d0ba2472a7d3c23b2d4201fc0ee889110ba10848a1879326625a4490091792602083c7438e9b1f4e013c7a4514b912a41840db8af11b662244b1690f52d422b7488d8ba310ba22549198c5b0eae1d7c7b38943183a4fe403f823b17de0cbc8578231044e2c6c759914b23ca4894a8d8c6907e23e4c7fb964526520db473a8ebd2f4e55749eb8fff292a470cbd993772d9e5cbc552514b8ece250c3ab807f04765a841978e25009a55648a596af2c8a0774b338e871c4148ce4a196a10eae01fc11d832f28521124a63968f038a06dc0e081dd045e22549ae90612ab248ccb33885d04765a8403f94c708923ee4710889526025d94bb65233ad4208eca14828123ca01349194e8780fe08ecb50889526025d9421081909b67250c3af8db29e8b0cf49484db391265a843ab832f21de01fc9fc885d1b6606fc0e08f45112636cc0df889503823a1c42e875721de08ec03f81c5260206dc724946716364f8c6818cff08421d9c3b28c1d2d424fe45f7906d1f9620c40ee97651aa2085c63a976d18b65cd4712804d1e0e511c8475735ae6a2e8cbc796a115ba2bc4751885d112610847b38bfd177642bc3598257280219bc51084f91af24384abd911b2f4e557488192352c52477c7b2959b20de4eb4ae48aa52f66470ca4a92052a5e548487f8f6aaf1f523c0c892c12b9141b66d9885d21de0714b5093f90f6e41b27a2c8911dde40dc8b587bd1e895db621093d126ba5adc02686b32516423a6d9ce491d0e1d5c4499467163621749f1889508421d9c60e96a121de4fe403f823b1ece2ff45dd8add17de0cbca1493f103be5534a3290e518b6081c7e5844714422bc496b90e121ea3894297911b2f4e557488192352c52477cbaf91c3292a36cc8068ba5174641bc92a82b5275a5db484786b304b24b0481e92ad053a5e3cb5580af2c5536ce74387571126519c58d93e32d4243bc11d93f1040e2bc456e889521ca2884870911b2f4e55745dd8f65183a50a462d8bfd1ece) (q (ReplayFast.packedGroup 6 0x1464738967520e2396a793c7fb263e206c8388f4724624f1c83251b7a1de07140db91b6a0e3039c0749070aceb350c87786db22a2558c9e39674afbb03b41cd80e51e224ea2abacd43111a43bc28c95750b9e1abc3d295630a063b548bb97dd09923c9c6a190ef27822c6c7ea888d0a3255d44009211292a2eec9e28add2466282cac18d43111a146487787a52aea45dcbee84c9258238bc40086af100646ec44a97cd0c1659c473886db1e825e5ca9356719a864544be696711e69560eac1966b2bc256b4be787a522ee5f7426492c11c5e1abc40191bb1f8e173cbe68893208e558c8a88ed51f2622540db9069261a1b6cb1d8395174a52a4ba18c1d18d24c649028de117de3afcba78c5b0892100ca248289048e3b3a793cf271bc658bc79050699a8643bcab19151278e59d27ead3c71a8643bc9e291511daa2254505888d1faa558c28c87a52c4a41a49b893e726863f2c0e291f325124f1456e8a0b21f25f446a190ef2c4a3f2cab1888d0a321e949a191511daa41a47ea889515e2406494b910b1d06224abe8d1c32fa2282c9178aa51a8608e44468a21112a45448778ed52ac641a40e296251f964dc49e297cd2782402c77f889308de11b40748e6b264547ce5488ead23e65acc11c9019252e3794ad152899a864f1456e889521de282c44692892b0e52d480d8a912386416c57881b70472377c7588aa304a257449e395630f4a4d8c94196252016450c7e5910b112554b69828fa49d2f0fcc74b5073912658d483994ca9a8711c444a4d4d9a9a350c847544f805a00c4be654a1a94243ba889d1131ffd47d67e594049a0b224c5dd8d04aaeb1614aba511d80fe0914bad95d6aa2f3e54a8b911c9bab203c6ea56fd95ba470cb4c9403160a2c1cb7e91f5289d436e86d8e1c9a0b22445d28d049ec749947b14fdf9fbe49927ddd15b1f754a9677394f32a4a0a4c26192a50b0a3d346c74db99b6236e4747952caea343bc03f80392ea23f948d0564ba1fe592cb7f9054a43f487cafd55e5954a5ebc54895e4a707438488d966b2f4e58f480d560195ba58049c1920529c254c2af2c88f154a47f4af24f8b99f6342c7c5545981e25162b06cf4d2c1a50cabdbc0ab2f6d3bee8188efa9c3f387c9ca9498a2ab3eacac7c07f070603726d6cc5b275a44646348c5b1f2636b27f8cdbf2f8a3fc288ed11d2b1d3ffe5f78f671df543ee85795351eee43ea695d1c32d314f5611d94c69efb3df4447532f87864cbab06c893060e58329f0c3152111359e7a685310f0154e6a9c81df1ace47dab32c1291dce5094b3293e0accf599c0ee51efa3de07149ea90b0aa3b58248f5951ca4ff0cbc93f52499c3a3eac712924901ba3fc47108fcb1a555a6687d90af2a693ea6ab1832f22b243babbec893057e5df27c5c893056a3e2a815cdbf259139ee0268e7a9b2b01fc6ca838706913d3e02680471e9e387268fcd1f2d7e40aa6b2cfcb2872359470e5325865e4fa499287e0ab5709140919312ae2f3b5ca6250e7a3b2151484e555f848a065caaf4dada23a36b482a558fabf64152ba7d59b2e9e563a94cd2990689436e0578cf521b5583e0df96a12c1d415682a974f21cd58863c99620a22f559c88b88969e1f3c3c44a4e61ad4239826f2d6a11bc9522ea459717112d46fe8df95aaa2175a848855165a45e4592a1dd43b11253db62f28f6caaeb1abcaba52d79b7e4b5c44b530fad424c3a9a9cfab26a5544ea559512ab9b5a84ae6538d847647e2800cdbf20013d4e2388f53112d4d3e475934ea89b08eca264d7380fe35cc44b539da73a225a7fbc43d1fee225a79fcf3f11295dcebb9888ca9d31eeca745545aa8a225a9c1d3832719552611d9548af1b1144bc688969fe336fc7f853e9865e4fa2b19d66d2c65589e1609248a98f5a84a63512da78a44b2a34d6a128d14e9eb5093a6a6c35a849b0550faa1e3dfa9b8d3711129525eb509496aa6354c47bf56adad425ab29f4d32b0ed64f82b0dc0e314415f3eb3597cf2c35583e11c960ea71b2a8c4478eb12719415682a93e89bff2a94b508dfea56f2a94b508add1cad48ce9e28add141643e488d5055ae9e415298ad315112d4c069808896a7f34fe444b4db39b66225aa33d467112d5f16be28896a0cf419c44b4dbf90ba225a72ace55112d396672c88969e2f3c5c44b5567aace225a7adcf5b112d3d2e7a58896a243448444b4f0590e2225a805d00b112d3a0e7418896a5774aec44b4fd59faa225abd5d7ab112d393e72788969d533aa444b5797af2e225ab16d62d112d47ce8f98896a28f451c44b546fa8de225abc3d787112d3cd679a8896a7634ec444b517fa2fe225a997d32f112d5356a6a8896af535ea444b54c3a986225a901d203112d5e4ebc98896ae335c6444b570dae1a225ab91d723112d48c69188896aa0f541c44b5439a872225ab4dd69b112d5a3eb478896ac8b591444b5311a622225a6d4cda9112d5096a128896a6d34da444b4f5d9eba225aa15d42b112d508ea118896a88f511c44b53e7a7ce225a970d2e1112d4d8e9b188969de73bcc44b5287a50e225a945d28b112d3c2678488969e673ccc44b4f759eea225a7c3cf87112d3ca679488969e433c8444b579b8eca225a73fce7f112d435686a8896a99f1d9c44b55cb9066225a8a5c82f112d3c1e31f8896a39720dc44b52978c82) (ReplayFast.packedGroup 6 0x545aba8d0ef21260e0cb50807f1e0236fcb3690b12f36533c19793c1112a3fdc8a897512dae46148008e250476480c11991e525314e66877838327313966877966d26a2454472c5399865e50bc9cc5511aa2243ba898d13123e2371caca53cba796444aa7bd4f71b593e1e6a18f86accb350cb324fa99a863ea298acd4326294cbe6a1932e9acb350c6b2502b9a8640aa924cd4324913fc66a18ff0a3df350c8f753019a864c029fccd4327f136ce6a18db2a8cf350ca3356339a8658cabcccd432f31424e6a190929d0b350c74257c59a865f126b9cd431ae54e766a1939ca5af350c96b525d9a8649729bfcd4326fe225aae4cd432b92225a833cd4320cd4b266a192c89b7f350c6df51179a86445a72ccd431cb13c5e6a18f16aacf350cab34d7f9a8635fc44b4f5b9a863d6a7a5cd431e9544866a191209d1b350c74652a79a864a9c44b4edf9a863b7c44b55459a865512b97cd432e5e225a8b7cd4322de225a805cd43201542c66a190b0a4c3350c93052bb9a864aeab39cd432ce558e66a19638a9e3350ca788896a717350c9c58896a033350c80c57ab9a865eaa727cd431c9d3aa66a18ea8ac5b350cb1651479a86451aa37cd4328dd5e1e6a19786a763350c9d8517f9a8645faa6acd4329a95ea66a197a8a987350ca6156479a86591a901cd4324055e4e6a197929dc7350c7718896a783350c9e0570d9a865c32a45cd4329153b566a187b7112d4d466a19350aa0f350ca8354399a8650e2a8acd432a2a225ab4dcd432d355a3e6a1968eac8b350cb2254d99a86536444b53119a864c42ad9cd432b6536a66a18da8a84b350ca1253699a864da27aecd431eb950ae6a1942aa847350ca1154359a8650d2a0acd432829511e6a19446a7cf350c9f353db9a864f6a87ecd4321f94d966a19365112d4c1e6a19307112d4b866a192e0a6c7350c9b14f2b9a863caa779cd431de53fe66a18ff9112d4a1e6a19286a517350c94556bb9a865aea800cd4320013c266a18f089e67350c7994fc39a863f0a7bacd431ee95c266a197089e53350c7944f219a863c82796cd431e595e6e6a1979a9cff350c73f55639a86558aa67cd43299d572e6a195ca9e0f350c78351cb9a86472a780cd431e014a5e6a19296a85f350ca1753e59a864f928a8cd4322a134fe6a18d3ea76b350c9da4edb9a863b6abe6cd431286225ab36cd432cd939066a18e41112d43be6a190ef111a2254be685191daa4f1c86a4ed59a8643bcab191511daa3ff49e390649ffb350c877888d0a323ff4b768d4321de5c8c94b8f0722964dba7fecd4322a23ff46a18f051a86224cbe695eb0d6655d487793c1112a223c21091b71a825b4475f93c500fa5c6462d8b1b15ba48cc5058aa5245e59acaae8bbb111a4d3c89695ad0f4a3d4c28c95632c4a4d0c7e58f0f2e4a421c1658e50a36f350c87787a527822c6c4498bbb2aea4d3c8968f53112a223cbe6804d236e3f2c88c8c5b266e51a482c51199a86223428c934f21de1e9496092d3236e4ed49e08b1b24664f1456e8a0b2aea2a9491797cf177659acaae912d17de40347ff888f1126011c2c295252bd65f348238f932a5e565488c95c51a8643bc32c96ecab8b2bc4ae293172ae244d49a090552bf643fc60e93fc9ea7223444a90ef240a3d4c5d25571911a22548778f532ae13c3e6a18b1b24664f1456e8a0b154a48bcbe797cd1126411c5f78c1d1e1d4d3e6a195eb0d66224caba888f21de4f0402796d1269e350c58d93c515ba48cc5058aa5245e59acaae8bbb1faa224cbe68301060e53cca4a95ad112a223c21094851d7e0c0c1828c1d009e5f3c82390ef0f4a223428c9563278e11bc2368f532506589481e8ba5227601f47e592052e32078c62d97dd28763c3aaf5cd4321de4f0458d93c515ba48cc5059575154a48bcb35955d2f9e225444797cd1126411c5dd87a5111a14642818fd52bd65b44180830729e65254ad68c1d1a9a39547be8bef2e323d4c62d8ba5240a3c3a6a6cd432f9a224caba888f111a146487785032bd65b441838301278a3b549e088950f4a35342bd82572e3e19a47dc8d47183a1084a428ebf16362b749198a0b154a48bcb35955d17763f54a7994952b5a0c0c18297cf208e558c9e38f53250658945d2913b00fa3f2c90281e32e325f7462d93671e1d351e0e281b70ccd35366a190ef2ac635347828dfc9a9b55d4447888d0a32224c87785032bd65b4444a8421278a5f346a6846f112935366a691b7278a01f47e5888d2f9a224caba888f0a3243bc28195eb2da222546a38d43236e4ed403e8fcb111a162cbe688932aea223c28c90ef0a0657acb688303060a4ea41bd8f1106ae4ce26a3c1e308da40f26a6cebf1a9a351c6a0821f27e15b4644988952aea223c210935eae33350c44a888f084243bc3d2888d0a32558c9e28ed52f9a4cdc9e39719077a11bc2368f532686380481e96d127e23afc10f8d40a36f350c877956322a23b547829064aaeb55d411c91b6aaeb350c8a890ef1daa22542e788932aea505c3d2888d0a3248c4738967528b2396a918cd4322a243bc76a88950b9e224caba94171e962234ab185030ff64c7c40d94591e8e48c49e39064a36f350c87793c1236e454476a88950b9e224caba94171e962234ab18503046a3c9c6a1915121de3b5444a85cf112655d4a0b87a5111a))))) (q (q (q (ReplayFast.packedGroup 6 0x59b485894cf2f364644a749709231e4b0497082572d4208ec7c490931fee0cbc03f92031dc615c411996952c9a5a42a5dc53121263c046df966d1fee43bca5d965d2abe048c87788952ea259b4448807f2cf63e440218fcf21de5d44448807f2cf63c5a7e7c89308425c04bec8ffb1c3959ee8a1967aacbb43bc44a94bb27823c046df966d21620cbcb2e8f6717fa5a8403f8bef15ba2a4495a911b1f9e091460e97511746224498083672c8a504cbdd83491b2a4cac6b5837f219636340918e531b2e432a729cf9124b20d845788505011238747298e2527460124a2788931fe23e7cbd58d3f0f0259ac8e187a7220a4424a658f9f1b7e2244a2a83ef2caa42b2a65d62902de0664a0494cb089657526c6d0ef1e0236fcb3690b1065e4f0486596a100fe2254122975103ba363479b8d9728113cde877824502ea05cca0e94551e6e55047cf97bea60343bc7808dbf2cda42c419796a100fe52ec44a8245260252ec87780f52b1a5984699821b00fe5d448288890a60338847dd93010252354420084092bc650840ee915120120854bcc841f2616491ca1255d5abc257546d64f91872a3e42b2ed0ef2d4201fc122965d2ba61014097844923fe4ccca6f838706fe47e4a2b957f0732365cb3450518d4e3c046df966d20a245f4337905d216e1734bcd93312e9952ee7808dbf2cda52eca6790b0a97743bc7808dbf2cda424cbd094672976470487788952ea222449b48bfd1ece424c5f794672d422b7454892b522363f3c5d18a211d5659ac88294bb1a0252d4bb5962911260a4c5dd966d1b7e3c04bd083671b2a36c403f86a723fa307462d91df1c663d3ca4b90ef28ce52ec44a975111220d9ca5a8893052638cc7808dbf2cda42c4bcd97a100fe4fe40988ff722a259dcb2293311f12502c6b88d670076594c0bf90c4a92f2a94acf94971eca566c83793ad1b5a592ca90952f240a3fdc77c97bb06fe4fbc9d3974121f634ac8d490032af24dec506968308de50227a7d0ef112a1084b5090932cda5d4444893691b7e3c04bd08d95216201fc5488a211d56091456e91c315e25da4bd1925907264fe4713825126c2048ca048ed503225abc7a74e33a1de2254ba8889126d2224c14984212d42424cb368dbf1e025e841b38d9521622a445108eab15ba100471991c315e25da4bd192590726510c9fc8e2704a20fcc1f8960f02c251fcb5b4e33a1de2eec4498db119fa519c8498bef2cda5d4444893691b7e3c04bd08f672d422b7454892b522362884755966b17fa1a9c8fe8ba31c664754acd8f652bc23adc83e959f2af22a9475292a5141938ce877889528aa5d44448936917fa3d9c8498bef28ce5a8456e8a91256a446c7e78ba314423aacb3591051a025dacb148c1d18b6477c4498293084259b46df8f012f420d9caad8e33216201fc35393ad26824154afd8f951fee4544b2293312f324cac6b893e51a7e4fe4997930910061ff4835921b2bda3d346f58d8eabdb352caf69610a96b43bc849966d1b7e3c04a3394bb06ce01fcaf48ef8a97743bc8498bef112a5d4444893691ece5a8456e8a91256a446c7e78ba314423aacb35910517fa47f41228c1d2cda476ca5d837f228657a44498bbb084252d48778bbb11260e1c8ed909317de3c046df966d21625e6cb508add15224ad488d8fcf2ea22e8c5108eab2cd6441444a889126d21a9c8fe8c1d019603349258c5b21124a54ac68af1238657849eb90c126fe2a948ca938b0b925c349fc5089a1de5a8444a924b18b6224c2108bbb23b6424c5f78f011b7e59b4858979b2ea222449b48f6715ba2a4495a911b1f9e2e8c5108eab2cd644145fe91fd183a3884a28976b2abe4224b14813123be5174552967d1da64dfc5788ddf292e3d94acd906f275a592ca90952f240a34ac12c9634a96b2834a5a8ea5292e4f5c7b296292cbe43bc94a8cf92ea22e8cb508add15224ad488d8fcf14423aacb35910523b652d4752949727ae2254210909317de59b444893691b7e3c04bd090b10d4e47f41228c1d27f204bc62d90c11a4a47ac6ee92152a2e2bc4bc681b723e937766a18ddd112d597e710965f28a2011c62d959b23be41bc9d68dad2c960a74a90952f240a500cba292f326be4db4b2954bba1de59b444a9751112201fca5d90ef00fe091490090ef2cda36fc03f902b06d63b54964502ba1de2254ba888911eba224c21082bf048a3884aaf804702624d7ca2e8d1504563b4a900d20121de424cb368dbf1e0201fc1b58ef8a40338841199200a97752ec71296bb20563b9caaf813124a63d74a2e889308423b4c1159626a4a743bc03f9252a97743bc44a97511122424cb368dbf1e025e8403f8245297642c4bcd86a722b643bc849966d1b7e3c0403f836b1df1456e7108fbb22b638b4aaf9455081204c40918e1d1fee454477c8e5106d20d94995932f22ee13e49828f5d28ba569c449967d1c3d4c1687780331c5a5a841228dbf260a5dcc69097310afe54e46bc8672a42b59b444a8c6927ba112c22983cf1a964852860d0ef17fa3d9cb1491df1eca5634578836b252a01fca9a96992726481483793ad2c965484a9795bf1bda14148d490c0a0035484b25545d9e0236fcb3690b12f364654a2e938b2d765412a8bd2b522363aacb3591c32bc23d945fe8f671f9e44149eb962923be43b49c9906f275a) (ReplayFast.packedGroup 6 0x8d4264807f21b258acac587792b423b0abecc893072a4efc20d829d2c765f64841906123ca4b1c90b4dbd8e024904877966d2d4250bc03f832f1c4a36fc11d803b1b7a46643578def07064e64b6b91e521ca4b2c29f9095021a3fdc7864def8d5e36f426688911bde36fc41191511e524a2c2e796a71bb637cc7af50aba1562242b6bd0ef00fe5b5a8ccc6af099a4662b6bc3831fee5b5a73cd0ef277e39e47d5566dacda52ec78094671b7e42c4a67979b2daa3694a7c56d5a1de3c04b3696d51b7e42c4a6794bb111e5e6c8ca96a100fe0cbc11d86a528ce225496b97c52e123f2c7b68da92a0a172409887d10cde5d247409141206a5074be388910dee5c5ab6ad6a11e0252ec447966d1b7e42c4a67979b232a5b54780966d1b7e42c4a6794bb2f36519c6d294f8adab5f14b8490ef1b7e5414b5796d4a8cf519c78094bb111e59b46e085ed0bde5c246df90b09b8343bca5d888f0d563704780966d1cfe08cc11d807f1b7e424cbd090b1299e5e6ca888ba307063edc93d92d72e125f147b68fcb2f52541cb4882d90262595aa88d0ef2976223cb3695112d422b7478090af2e7e2bc498a8dbf21625e6c5108aa3299e4dfc877966d29762a8ca88888f1e0242bc29896a115ba5cfc51097af15e2470c98a8dbf2162533cbcd8eb71126225460e93c117fa424c5f797a11ece5dd4b35807f2b6237045dd8c5b19fa34046d8939905260d9caad8ba3220a5dacb1491df26d259b46df8f011fed4da6a09834906fe0e1c9b48f650836566c8378e85275a592c7718f092a422a4428292452a5e567c9ee8453242a48146a58d9f20e634aa9bfd1db26fe54d462d8893183a424c5f78f6727822ff4bd795b12eea59ac8e18eb7220648d4b1491df2f4201fc3558dc117763d949c9906f275a36b4b25829d2a425a64877931527823074a888c5b21262fbc7b38bfd2c52477c83793ad2c96548456e90af15e23c04b368dbf21625e6c51094bb1546533c9bf95352f5e470c03f8dc11776223c747952f240a3fdc7718a9129462834a2e82312b495a66b4c92052a5e3f6c8a794512b7e3b9c8608ded248a47ac229844b248e3be293dd27b2f093ade8778a212f5e5dd4b358eb72bc240949bf573fa1de59b4b508f01047606dc6df9093278242c4197973f1fee590ab9fd0ef2976223c78093c11b7e06dcb50807f0476224c355973f1c5a4d84780966d1b7e3fda9b0c1e3041a07cc2e7915126c2536474e573fa1de36fcb368f01036e5a8411d8ff7280d590e877807f03c6590c0f981f52e7d4da698a955b26d252ec551951114425ebcad897752cda5a8456e966b220648d47808bbb18b631a49a88e5917de2e8cace8e84a6d34da46e05361a1de59b4a5d888f00fe08ec9b08dc111262254b5e90ef22a259b4a5d888f1e025a8403f823b26c206dc6e08893112a508c8bd94c308aa078ca038ee32f4608147d2846d00664d149a556bda91a5af41c9838f2f263b8c710846d00664d149a584011f4a510cbd6920aaa2343bc78091512a22370444994bb111e59b46df94672c72173cbcc96332f3601fc8ca823b046650d4149931f1d8e1f2c3e487c72bba5a6ca158ff31f1241e484b5435a1de224c78094bb111e59b48a88dbf046608ec03f943528ce591c9888395112a3fe41b08d8b1dce01146fd9653049e096c18a92471a2954468778f012cda4d4444a88932a220e0c03f8e59204e09149d895ab292636fca338ff7206d4ec6a5d93b1111d409e877807f22a20e0c6e0966d0476409c16d94d52f31370629890ef1b8201fc44883831e0252ec447966d1b7e1a94a3390b1299e5e6c9cc91951d8e1a341198fb69b8343bc8498bef29762a8cb508add1cae01fc44883831776224c7788f01262a316c447966d112a2884bd7966b1b7e4f04a3390b117fa0cbca67979b27323d9cb148dc1215e08cc8ed8c1d1f6e4dfc8ef8ddf1d6e34148378dad275a106cb259521240e3e2c8778893053a01fc4488383112a115cbad94809f172bc4b4c92951f1653ca7d1c89308360a747d15315a62a445aa87d50f27fa44cc8e89137243e415288bd0ef2cda225488b90ef2976223c298966d112a5a8411d97872942224492a91b5228657a47c388931e5a457c1189429026252ec447966d1eea5a6cb3951b5a1de52ec44797872942224492a966d00fe46d479d832f1c0207140db90191eea59ca700d0ef21e25a8411d83c32851445e09795c7249e22448778245089201fc11995cd298e51a488b935d1125390ea239708a36b2404877807f2976223cb50823b089246d411993b1253146d687794bb111e59b411d807f038a46d411994672d215e1e877823b2d42112403f889526d25e1c4488f9f0706100c1448e431c024a3c6bb82312bad3c369678f0ca97752ec7808dbf2ea22244b3690b1299e4ae48c28f88a5733c046df966d1fee43bcba8889129764ae48c792c11e0236fcb3690b1299e5e6c8c8853124e612c47128895212653a44499467084208cc11d92030d4e0cbc407807f2d22450c3c08d671c1215acbec91e5274e47dc33994012ee14ae6b3694bb1e0236fc85891852e1153a687794e929763c041198dbf2cda42c4a67979b232214c411d92030d4e0cbcba88891101e01fc37b92b92bd21ea47ad96bb2e1242e4b578da9281e5c5aa74d0ef2ea22244a5d8f011b7e)) (q (ReplayFast.packedGroup 6 0x5c24a2392b7215e2a944488db32c5a5eccbe5955d241a41bc9d68c5b17fa3d9c6ff8ba31d6640b45dc910d2c52477c57896a115ba470c37b880f0b6636fcbe694cf2f363c84b5796bb00fe0cbc73b964b2a424f3ca4a907d23da3af49088ed7282637528acd0ef2d4250bc03f832f047636fc224915911224ddc7189631025a4b3c9fc8db3038a1bdc95f92c11fa2389491d97091dba173492d8ed69fa343bcb50832f285e45644489377025a36cc37b8449047601fc96781c51fa23544af1933319f6515cbb2908b2c62225467f846d1b7e47941408fe921e24bb41fe915106fe491c76d975d238e38fc9f28d3f271e523c78986a325154afe877823b2d4250bc03f9377025a1124197933319f6515c7e897651aa2422c967889508da4afc87796a1089208ec03f9377259e0714b188dbf1c4a5c242e6866b123619ba95fd1e505023fa487883fd06fe5d748e38190a6ef04bca17832f1b6643bcb508449047645644489333112a10149bb8ee71c424ca495f952b0162513c7ae9096ab8f43bca1788952d4201fc197823b2b8e04bc2249333298e51a4b8392c303ba5cac9c655c7912a11bcae38129024649fc4488af12d422b7444a95c702463bec8778a912f563aac4498a2108423fecb808395009e4d6277dd1c32cda2c6c77d951f1df62e8cb368b1b1522571c801955d02525edc87788952cda2c6cb508add15e25eac8e19495160a41f40e690e514423cbcabc9636af6f2eec7b2956317fa50bc5f78f672cda2c6c5788a91256a43d45d18eb3112a571c801955d27ae58a477d96a1025211bc2368c1d15ba224c21097b7285e225444984212b8e048c0948c5b17de558c60e8cfd1b620d9c149955b2b363a1463495e514423fec1ca977d1f9957968778a912ac659b458d832f2d422b745788eab2bca470c35785cf292a438cafc8a0d0a324a92bdbd7b7229e33e4023959b07e641bc9af8dad2c6a58eca6e527fa1de50bc44a846d00fe0cbc11d838327323f9401c948924fe4b8c13f951d22a95ede877966d16365a8456e8af11c4253ccbdb94dda92a2884a6e4efb983a558c5d1942f17de59b458d8a912b8e400caae903120de4eb462d8af1256a43d475993d71ece3bec8ef900121de2e8c76f8bbb240a224c8a8966d16362bc454896a12b8e04a40988add285e2fbc857952f1e3e2f3c5e88e8f28a256fc98b874b2f6e54d4510959f154a200c7a5940d2b9634fc6d7972ea00743bcb508add256a446c578966b2f4e3aac5828a21039a439276fd0ef22a259b458d8af115224ad487a8ba31d665a84ae38129026250bc44a846f18b62b7488d846d00fe558c7b38bef183a0cbc37b97ab2f9655749eb90311df641bc8ef93ad1dbe2c14583907d23da400c0e682131dae43945108f2f2af228347528dad2c96548478f92b1099e208ca5886d30fda3af4a068367284a0dfc9238fa5281238e2752d3cf2a42592a76fd0ef183a50bcab18ba317de59b458d96a115ba2a4495a911b2f565f2caae903120de4eb462d8af121ea3acc9eb8f671df6477c8a895c7025204c444a832f215e36b4b259521279e3c7c14e93172a6a3aa455285cf1dbe3cbc3578a0d1d4a0d9c8ed90ec9d4b43bcafc8a211d4a4d5cb0a9579100650347e593e51a7e4ca499595a8abf343bc1ca90e5038a5f6a876d0ef112a107454896a115ba08ec5788a0d21da28840558257009e5edca3d95f8ab8f45448778c1d285e558c5f793f9112a5a84ae3966d16362b7454892b5223636cc44897ab2f965574906906f275a316c5fe8f672d4a58a48ef8af123861bdc81f846f08da01fc197823b215e36fcb259521279e52548748b05160e41f48f693e320063aa41098ed71dce55fc552837f27d250946b491dd1a864a8a92ed52124b935e6b158d791a3d33e68778cf919fa3eeab1ed0ef262e58f489456afad765aba6d3cda7099235fa987d0ef047601fc7fd8281261d368e877966d2d4250bc44a8bef2ac60cbc7128da71b4636946df8af115ba36f4264914d015602bc51090e122365e147d496d71f5656acb3190731de15e16877966d2d422b748a680ab1442438488d84c9285e2254ab18dbd183a2eec7b38bef17fa2bc458d889117464954bc29197152200ec5068ead2b7a41149c197cf18b6438caae9629201a481483791df275a592ca90952f1b7254c2839d107024636ca778d0ef18b6224c60e8bfd1ece2eec778962923be0ad4b508add163659ac8e1955d1a0a41bc9d68dad2c96106c14e93bf2a42421c237846d240e0ffc8399494a29b43bc35784c90a5e50bcb3688952ac636f44498c1d17765a8403f8f6717de2ff47128da71b4636945788add04762c6c8a690ef285e22546de96a11b7e0cbcb6b8e2523ca0e0c03f889324f64e647fb911d1df145364488ba31f124954bc2927b232e2a4401d914d141a4ad475690972b7a5d34822911b2cd65f3c62d955d2c523d94932906f1b5a43bca17966d112a558c4498c1d17de5a845dd904516362e8c56e92b522363ab4b35955d1eca499483793ad17fa3d9cbe7962923be3d341c38891065e106c14e8d55037e47940e090612d3e48941d98fa301c24cac19c8d5b2d0242b46c784530896043c9044d55a1de59b4822942f112a2fbcab196a115ba08ec58d82351aaa586c2378f2321c64814a9795212c954366877966d0476) (ReplayFast.packedGroup 6 0x4f5cb1491df2f9a533c6df979b1e425a84b5788911d9a01fc1978add215e2bc47ae8a0d22ea40c483793ad23ca5afc8778c1d285e558cb368b1b22b2571c84e9709288e4adc5528a212f5e5f2caae8d8717462fbc57888911eba28348ba903120de4eb462d8bfd1ece37fc75993d72c52477c6df97cd299e5e6c79096a12d5e0cbc56e90af2f76476c75895351ced5afe87796a120fa07346c388911eba1bdc84e97091c5236fcbe694cf285e5e6c79096af2b8e203c766807f065e08ec7d596bf1c3a4a6472091430a0a19b46f686831dae3b2c90c51e5960a4e9c8f297bb23b63ac4a9a93171e3e5484b25526591262eec7b2926520de4eb4b0090ef183a571c8ac909d2e12558c5fe942f17de3d9cb368b1b1b0e2e8ca238dff1d664adc55297af2f9655749eb962915e25a8456e91c311262eec7b2926520de36b444a842120fa38a46df97cd299e5e6c79096af11223b3419785190f26058c0b4816726524cac8dc8f9f0ef25a246bc95c711262254210907d076605a48434d79a77e47947d596bf1af23902994d0ef112a11b403f966d26523944912836506d23b9c06580c52e424f848e35601941a45d4902960123b65eec877909d2e1238a4a178ecd22b2316c5f79563183a3da4a28952f2a42592ab00cc1d285e558c57896a115ba4564ae39709288e2a94bd791c317de59b458d8d8717464adcbe5955d1eca499483793ad18b62ff47b38dff1d664f5cb1491df1d625804a90964a9cef571c8ac97090b66533cb5d8d871122203c5d18c5b285e2fbcb368b1b2ac6307473b964b1d7a529a83ecd87213a41f284dd0ef112a1074448807f047602ac12b8ec708de11b4aee909b1dc200ecb739328a13b43bc6c38ba31122456462d95c7285e5a8403f95631ece2fbc5fe966d16365f3460e832f15ba08ec8578af124aa14bc55292b71bfe3acc84e93f91b662ee47ae902d2c5a57a4506910d2f6658a4be591c323be5574906906f275a592ca9093cf292a459458293e3015643940e79690a13b43bc0988d872b8e22448ac880f00fe0cbc84e8b0503aa454473b8ebd2c8a504cba9509da1de59b458d8d871746571c44892551bfe3acc95b852f0dfa12c48ac880f1d9a50bc44a807f2ac63d9c5f78bfd183a0cbc57897a72aba4f5cb14909d144202ac7fd825721ca5c84237846d037e07440e694c52cc2521420e8ee1269a4cc49ce54859b5a41bc9068421052e52141ca804f20c2485c17f509da1de456462d8c1d2ac62ff4a178bef1ece59b458d8d871746571c44892551bfe3acc95b8af12f4e55749eb962923be2a94297880f1d9a2254b50807f2f9a0cbc56e823b2f5e470ca4a903120de4eb46d6964b2a424f3c0b381290246454484e90ef22a2203ca2895bf26a65b34af9509daa5e48145dd8f5d2bd2426484e9665045252fa6c3cd87025243bcae391592f36558ca1788952312472c9628c692cda2c6cb508d8727c62bc456e97c1038a439451090e122365e9caae807f04765194790955b18b62fbc60e93f92ebe5a948e18f8ea31343bcb368b1b2d42361c9f18af115ba50bc44a97c1038a439451090e122365e9caae807f04765194bcd8f2122b2556c62d95c717de558c60e812123124fe4baf8c692d4a470c7c7cf8f1d09472e877979b2f823c848e581c509961ea42978ecd2c555f068778d871d9a50bcb50807f2f9a0cbc11d8dbf2dae47947fb92ceac573eac70e96bf2c55472e6c381291b65361e877942f07063b348ac95c7112a01fc1978d8723965f04ab68ee722e23da469b90ef2cda361c0e290e527320e0c03f979b1e0e48dc79097cd0f521c04265878125a615148ec94d29a6f224c6d98421056a04c469b929f26495f06877979b1b0e3c1c44a966d038a439491b8f2127320e0c03f97cd047600d4be087a90e02439a6c3d42f2f9a0cbc6df96d71fee43bca1788952cda3b348f290e504760cbcb50807f0706364c9cc95c72f9a361c99c8d232342077c3d483652d725064ac796bf1cc23b0c68a8d0b1a2e1464805857b07ee423c2828d3521b53456877807f23ca4e9cb3683830476563cb908e611a2a356412c8f5d1f81506687787a927320e0c03f97cd299e08ec2998fab1c525c24a5590e789961e0487392d29d9b43bca1788952d4201fcbe694cf2f360cbc11d8dbf1c4a02c479096af1d9a4b3ca0c82bb20bd5066877966d112a02c411d8ecd046a0934359846d08de5a8403f8dbf2f9a533c712979b1e425abc9d392cf2e122244a0c92090e6e1cf48fb94010cde13e4b99520991261084160804d26be485c10c9208a83343bcae38891101e3b346df97cd299e50bc71296a12f363c84b5780b100fe0cbc11d94191f3e1bdc49d922911263b049d5932b20f5506687795c71122203cb36942f112a02c411d8ecd046a0934359846d08de5a8403f8dbf2f9a533c712979b1e425abc9d39709288e0cbca0c94c526561b1c25c93291d825ec48fb9179007e105cb204ecda1de4564ae38e252e12511c6ff92b7154a36fcbe694cf285e5a84bcd8f212d5e316cab18f67112a2fbc5fe966d163630741978add215e2bc4766889117463acc9f781cd160a5e9caae93d72c52477c6788893241a58b483797b3275a470ca4a93cf2a42592a9f7ce2520f933c6877889519e24fba83ed0ef183a50bcab18bef27f259b458d91592b8e))) (q (q (ReplayFast.packedGroup 6 0x41bc44a96a126aa47c44488bfd17de3d9cb368b1b15ba2a8c9168e6f17464f5cb148dad29362a4495a9149141a1e4cb808ffb015608ec3bc856f1e6607147908235095e03bcbec90aa9e67571c799888eae975d2c6eb8d4b1e0e1724b5797371cce5f6a95ad0ef27a2558c7548893072a2eec62d942f254e41bc60e93ad17fa2fbc7b3966d16365a8456e95c7154648b4737832f26aa47c45d193d72c52392c05590af15224ad4bd98895111e5f3457895352dfa513c9028297057e36c48908cfb29e65144b9b952f24b93aa662d942f2ac64a9c8378c1d275a2ff45f78f672cda2c6cb508add2b8e2a8c9168e6f065e4d549e891f117464f5cb148e4b112242bc54892b52f66223c5788ea92c9636b4a9a96fd2a424f3c78f8395053a4c5c87795c7111e208c2e793e3065e50bcab1935527a247c444880ab2f3608ec35784cf1eba1ea49f9947b2b02549486697db1b9a14146e28580a7a343bc57896a115ba42bcae38aa326aa2a4495a97b3238650bcab192a720de223c7b38bef17fa59b458d8c1d065e288468286af2b3e58a4a9a96fd2f3e4f4405880af2a565c44a9095311eba2834b1e8f7f1e3e53dc5d15531a1de558c60e942f2e225484b509355065e4f44a9580af0162571c44790af15462a4495a97b315e259b458d8a212b3e5bf456e953517fa2fbc7b391c31a0a58a4953906f11262eeca9893171d1e54bca7b9262ae2350bcb509355065e4f44a958c5b2b8e558c953906f183a4eb45fe8bef1ece2a8c5788add215e2a4495a97b323863414b148e4b2c9554ae87780b1112a1124ade952b2e214f4687795c7111e4d54357979f285e558c953906f183a4eb45fe8bef1ece2a8c57896a115ba42bc54892b52f66470c68296291c9659b458d8a212b3e5bf4a9a889500fe08ec9e88f5d141a49b4b1e8ba31e3e405ca90964b18b63e4c22494c7249e51a4a87935d2a194f46ae3888f26aa50bcab192a720de30749d68bfd17de3d9c5518af12d422b748578a91256a5ecc8e18d052c52392cb368b1b1442567cb7e9535112a0cbc4498bbb27a243bca1788952d4201fcbe6832f04760e0c9cc95ab00725524aa79313056a563c68b8ed5234255b477381d123a645c492453d1974648146d8944f27a2316ca79914f2a5e5484b25544fa1de2eec9028db119f6224c44a846d2d4201fcb36823b289e33bc0df93d525fe048cb07972118b611146a9846f29e600cc689817508023e9468b92f11a36491cbc890a2a89f43bc5dd9205112a2fbca27924b18b653cc8a7952f2a42592a67dd0ef112a01fc11d8cfb2b9a316ca794db1a1de2fbc6d8952f2a42592c8e08c5aa9e72fbcb368b1b29e64c5c78f95212c95513e877944f00664d4c710579fa1de50bc44a846d00fe558c197823b11220e0c9cc95ab00725524aa7979f2b1e4264761960923d6345c28c92cb234255b47738893088a349499682b51b2e49f29aad0ef285e558cb508add2b8e2a8c72b889517de59b45789355016202bc0558a21220e3ea4ae38e43111d3ea64488fa91e2a3bc29aad0ef285e558c953906f2cda2c6cb508add2b8e2a8c9168e6f215e2bc49aa8dc721de5e6cae3888f299e4714b50942f00fe2254be6966d065e08ec1c194472e12368c0e282351b26093c12d846d0072102c6fb95cf296e2284a4481a9295d4d56510910723864d549ec8ffea6ab43bcae3888f0d5e5e6ca6791c500fe5f3411d93550706511cb8492371b46071486c8f5b2b8e223ca178fa9288e5c247128c1d112a36b420d93bf1e7d3d6e44987011eb653f29aad5c7111e390c4484f15ab8e3c52682d0ef2cda2c6cb508add245a39bc85793d9a7ae48d49ec8ba51b0f3d746c34dc79122571c721888ea54f50bc19792a71b8e47c48778dc7015650bc95383832b8e223c03f8bef299e5e6c11d91c5288e390cb848d0526aa5be4a8951f1a1de02ac1c1807f112a08ec01c8df72a9252dcab64dc7a1de5a84a1795c71546223c5f7966d16362b748578af11442441c8e18dc71522511c7219709174a34149aa8d872061371eae38a21220e2a8c447942f17de59b458d96a115ba42bc578959f2a6a5bf46e3916f23e22834b1e4d87941a4592721d2551c854a9ea178bef174640c444895c71546223cb50966d16365f34bcd8add15e245648e196fd292a3a3cacd8f6517763aa45489447254d4566ae38aa3111e42bcbd992b515224954a239708ab8f43bcae391591b0e22444078ba31d9a316ca1788952ac63d9c5f78bfd2cda2c6cbe694cf2f3630741978dbf15e2427479097092d5e38a4a2392b71bfe3acc83e91df1ff6439470e81cd2f762c14bd3955d27ae58a4b27934d21de558ca1791df20fa2254b3690e5039a59841978dbf2f9a533cbcd909d1e425abcb848e291d9a3fec70e97bb183a2fbc8ac8c5b1b0e571ca238b1b256e2bc458297a72aba2e8c6ff8eb327ae593c710920d084240129a6d06f1b5a4d347ae909aac9f095cb2794db2ab610749068c691d09477e83e812921de456462d8c1d2ac62ff4a178bef1ece59b458d8d871746571c84e9709288e37fc75992b7154a2884bd797cb2aba4f5cb1491df15e25a8456e91c31b7e5f34a67979b1e425abc197926521de456462d8c1d2ac62ff4a178bef1ece59b458d8d871746571c84e9709288e37fc75992b7154a2884bd797cb2aba) (ReplayFast.packedGroup 6 0x11b49e395c71bfa08ec9ed8fcb00fe078c81e90fd07064b3c15a93070842407cb368cf5015e395c1268e5f2c1a43bca14889119ea224c983943929d63da2b06d60d25061514749935e9ddf3bbc13f8e50a873454487795c7278e06fca1c93daa8534f1cae394291f965052a14d0ef183a50a4aa290e315e25c0451090e121ea5a8456e94f1141a4e0cb368b1b2aba440cae3901f20ba1ea491a8fff1b7e42c478392971f124c84449936320de3d346fe807f260e08ec9678dad053a4a34773834920660cb444990611cf6524aa14d0ef2d4201fc80f95c7047636fc9e38dfd2162551478392971f121124990942907863942871d0e3141a4f1ca78c793203e571c6df90b129e23e1c79050e3a1de438c5dd966d16365c0451096a115ba2bc49c1955d22ea40345f793c72a8945d6877901f260e59b458d97012b8e36fc5789175208a2a945489255288e4f1c6fe90b1252e3c847c496211c564c84b5d50e3ab8e407c3d493c720b94116877966d16365c0451096a115ba2bc482290e2a03f14bcae393c71b7e42c4790901f112245fc87793070a6608ec79593c70a5e14ac96b93b52d42146403f95c72ba24324aa18fcb12464bf46888f0d233e53546df90b12532224c80e95ef21de14cc11d8f2b278e14bc29592d7276a5a8428c901f1f9601fcae395d1233e4a6419688912192248c97e8d071ac957beaf7804d228a524a80fd0ef0a6608ec79593c70a5e14ac96b807f0a32571cae890c92a865a847e593b512464bf4688901f1e195746877930704763cac44a95d1049a14bcae38533278e36fc8588f211c5614ac96b8fcb2d4201fc96793a7276a11b42378f070a323e7c37d94ab1122224c1c1903d1cbd3cae297852b2b8e07149e38f2aa60f4f1cae38dbf260e224c7ba90ef260e224c44a95c71b7e42c494b8f0715e25a8456e97011442441c8e1888f0d5e2a8cb368b1b215e52548b28b07141a194c28c96212afa5d6ca924f759eea3f0c5f74f75a1de571c6df90b1252e37f47ba96a12e02223c11d916f2f96369cad992d71e423f2c03f8e2b07064b3c9028e61228a3eaabe5d0ef22de571c6df90b1252e3c1c6fe8f7504765a84be585330a5e48dcad992d71c563f2c03f83831e8d5f2e8778bfd112a3dd415a95c71b7e42c494b8f0715462bc4b508add2e02288488391c32cda2c6c870911b2f9655746828c1d208e2eecad6900d1ec6481ca50951920de36b482e841b1f460b3416a97a9210e1ef49ed5307a1de571c6df90b1252e3c1c6fe8f7504765a843d494ab260e43249b985330a5e48dc8a195b325ae38ac7e5807f1e8d481680f90ee9e8f4b3c80f8e60a40f571c6df8fc2a2df571c6df90b1252e3c1cb508add2e022884883966d1636438488d97cb2aba223c28c962122de481c87797010a32571c28187a51e8e15143c15207aa32411eae387a9260d5466b368b1b2d422b74b808a2121c2446c88397cb2aba2e94a8c8f75208e2a8c57891c31a0a30745dd9207240a56549e593ad1c96548474695012c955bf623688949eeb3dd4ae38dbf278e3f0aaa2d5450dfa56ca7bad7011442441c44796a115e259b458d8aa31eea2a44acf96fd174638349028add21c2446cbe5955d215e54d444891c31a0a1abc5f78fdf1ffe54bc7278da72e7954be87788952cda2c6c60e95c72d4241bc9d68e4b2a5e3a3c98b8f1f2a42592c8f78c5aaa5f43bc44a8c1d2b8e5a84a978d7e9c1b43bcb368b1b2d422b74b808a2121c2446c88397cb2aba2e8c4478af115463dd4548959f2dfa54648579535112a22448e18d05183a571c5dd8e0d1eba2834b1e90172796559c5f791311e3e4eb472591471aff5484b258c5b23df11cc8f75147ae02133c8a38d7eaacf4f1cab34f75a78e3dd27efd0ef17462244b368b1b2d422b74b808a2121c2446c88397cb2aba2bc48e18aa3215e3f7c6c390309eeb224444792552b8e3dd40e28f07252e3c847c48e2b2192467c3c996ba9eeb224444792551ee95aee877807f2b8e08ec6df96bb2916059c091960a9fbf2eec44996a115ba5c0451090e122362bc48e197cb1fbd5c06b808fcb2b8e4f1ca0a5701a1de5a84b80823b00fe4b3cae393c71bf93dd6ae38f751e5556ce9da95c72b6636ac8335701a1de5c04763944d00fe02acae3823b2bba4f1c9308f07252e3e248645261a78e571c6df90b09de73c848585701a78e5c02b9ed73d0b9e3bcab80d5c7289a36fc8588f07252e3e248cf90ef289a571c6fe88952e0243bcae38dbf21623c1c6fe917f282a4984a1c8d731c4a524ab80c8932e025054a1c94931ae551368778891070601fc05595c7047651347da82832f523a7ca0a4e57a1de571c11d8235278e37f2a26d0ef11220e0c01c944cab8f43bcb508add04762bc4b368b1b00fe571c5518e5726aa5574b3597a7220e4a549f18a2101564f44ae396a115ba2a8c72b966d16364d54aae91592cd54f46448838327323ed29aad0ef2d4250bc03f8895065e08ec9aa93d11ece1124ae695bd249e4c3c097968f0066599c7104f67a1de558c5fe942f17de3d9cb368b1b2d422b74ae38aa3245a39bc197935527a247c45d193d72c52224444a8a91254e41bc447807f2f9a533c60e823b1b7e3aa44498395256a452450687930a321abc6d6829d2e9643bc9e895631d52224c1ca832f285e3074bcd95c7254e)) (q (ReplayFast.packedGroup 6 0x2bc058853300fe390ca2391c511225c241c196c9099249047ee8e79237e00ecab6810d21295e7ebcf96ad08da4aac70e906128223f4c7108f4d268a00cc3c0946f218a450ca965365a03e43bcb3692a90d5e533cbcd92670a6601fcae393651b6a36dc27c8e2f1c86511c8e288912e120e0c26492411fba15fc01d94d69c5f407c87793651c5e36d48258f9318d259b444a92a90d5e57a45dd8893285e2fbc19795c724ce14cc9f38c1d2d422b7451090e12236316c03f90af16362a44bcf96ad1d5656fcb3597cf2aba3a14806959b28063d94acf8ba315463f94ab65365a03e43bc9b290ef203e50bc19795c724ce14cc9f396a100fe06dc11d8e2d259e407c877966d112a4aa42618e2d0d5e57a444994cf2b8e499c2998dbf1f963fdc96b865f0afe15d46e785971b963d343ba958d1c9a4aec85585e72a923882967d2cf2c86501a9b2c5cf20964544af48893285e0cbcae3889524ce14cc9f380af016236fc11d96a1036e3ecc03f936522ee408498f846f2f4649647738edb203e43bc8a88dbf112645dc98f85cf26ca4084b36889525521abcbcd95cb0cbe195479094ad0992388c2ba943d1e9a5e7c68780331d2e503276dcff71db6077c9d381f503e652347a6878122860d14995932f28aa11b4b0393b325de390cbe18d6526bd4bbe8778891056a4bba773d01f21de0d9cb50807f036e08ec77395d71c623f2cbc18ff6a4b343bc80f966d25521abca67942f065e571c9f38dbf24b23d343c09143284a3be496b865f23d157a6877901f285e0cbcae3966d112a4aa4933853327ce36fc3d495e91dba404c3578fe7099e464c96595af0cbe198c6e690ef203e01fc996825108de10842369179250e43bc80f81b704765a8417882ef008e5234b748fcb2f194a1e0c8813902863b9c71692869b9b373480f88952b8e499c29993e7065e3b74bb990129b9b4a1c4118dcca65b407ca12978d2659404e80f888f04a211bc210846d2c3e5da4809933e9dbb43bc80f92670a6659b444a92a92bd21ea4a67832f015e02c476e846d1ae64b5c26592d324d2407c8778dbf22a253b4b3688952d4208ec76e888f08da4aa451095c724ce14cc23782510f521e040db8fb31eee2b7458d8545141a5ebca4a9587146a55a4abc810f2e625534b0e57afa03e43bcb3692672b8e14cc82592a91f2631a462d8c1d27ce50bc5f78b1b2d422b7451090e122363b7455297af2d4a59acaae8bb9201a3a12934c45721de407cb50823b111e11b4237825100fe06dc9df92691dea554c8bc94651a1a54547108d6b1aea51da6b9d0ef203e223c128823b2d4206dc7d9807f1f9635cca129405274e0d9410281f12e62523a76ed0ef203e59b495487a92b8e499c2998dbf0d5e3f9c26792cb2b5e198cbb992871b9e3b72bb9c457203e43bcb3692672b8e14cc44a92a90f521e0435792cb0a8a133c9f391932bd202bc05890ef203e01fc11d96ad25565dcca605267a03e43bcb3692a91b7e5a8403f81b7047608d493386b303da223c0f18fcb298e533c96b852f2b6e43bc80f966d04765a84825889524ce223c95481b700fe08d40f681e31f96531ca6792d7099214bcab181fb065e4e6c098916703fa095412586b31b7e3ecc996836506760cf48a88ff72102503432f8801100615fc6f38fc7253956de44995b70cbe3fdaa63d0ef203e59b4b5081b7047601fc11a81ed03c63f2ca0a504ba1de407cb50807f036e08ec82581ed112a407c877966d047601fca6395c7036e08d429980b1015e3eac82c82812046224caf48e4521e1571e80f90ef1b7e571ca17889504765a840db8fb300fe558c71394cf2f360cbc7cf9443203e43bc6df95c7285e389c44a94cf2f360cbcb5081b704760e0ca5588932dfa1bf47c48f211c525abcb6b96e92ab23872b7ed0ef203e52ac44995c7285e5bf41c1823b2d4206dc7d9807f112a0cbc7cf9339203e43bcb3695c7065e558c44a83832dfa52ac449943927324aa43bc877b299e3e7c7e592d71b864b4c8b881f503e63e6c7a2932ca2e3407c877942f112a59b40db823b046a224cb509399070601fc1978f9f22e2407c8778893070622540db823b06d637928b8d1711f563ebc8ec958d2dd65ae41f68f9ca673501496793a726725ae4102836508de49f2a21c8910dfa1bdc7c48f21112638a4b5792cf2c864e9ca03820503da07d40f99559265a38741b28297291a0e4c23694432766105474c961f2582342468695c91f4a4d2aa1cd0ef203e08ecb5081b71f6601fc125825503da07f40fd81e3265a0d9419e9080a95743bc80f8dbf2cda571ca17807f299e5e6c19781b704761c04a558f211c525abcb6b93a71f5607b411a55c7ab8e1c0437f8ef2aab343bc0589558ab8f407c877823b036e571c448838311263e7ca1c8de511295bae877901f0476224cb7588911d7e3e7cb50807f070606dc0f192851f96522401a9291284e4d22a44d0ef203e5a840db823b00fe079c44896fd1f660e0c4498e2129120a4ca94828320fe3ec41a894e3069e00bcbd68d31292550e680f90ef2d4206dc11d94051f965052ae3c6fd0df63bce6df8ef2a52343bc7cf932b0e0a4a4280fc895203e571c6df93c728721ea43be87010dfe3c848585439a2a243bc9e395c72872224ca148891260e4f6c87e8fcb00fe0e0c77790ef08de224cb5094291122) (q (ReplayFast.packedGroup 3 0x56626b9d01f21de36fc0db823b2d4207d48a89598a33f407c87795c7112a499c29995e90efa1ea4449888f04a2467cb50823b08da35cc0589493027a1084b62961f203e06dc149835506a657fab0fc46f2c3e36fc0db94c922a207ccacc4d739ae65052af4d0ef203e571c44a92670a664f9c05780b1065e57a44499365111e09442378db3084211b4b0f976921de407c447825104765a840db8fb32c3a048ca2097a2a6cb407c87795e911260cbcae3966d112a4aa4933853327ce02bc058823b2d4206dc7d9807f0d5e4d9422b93bf288a5e4c237979f203e43bc22b9793053a59b444a92a90d5e533ca17979b065e) (ReplayFast.packedGroup 2 0x13c721de407cae3966d2d4206dc11d8dbf2552499c29993e72bd21df47078f4d0f561ea44498d73233e566480f8d731b7e42c432c865d0cbe07b40f881f3291a4544a0a8e71053a4c7c3f78d3f0f92408470c90bd0afe51d47795599a2a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00800000000800000800000000800000004a000000820240000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00800000000800000800000000800000004a000000820240000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00800000000800000800000000800000004a000000820240000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 45, 53, 59, 85, 87, 90, 123, 159, 183, 219, 229, 231, 234] 0x4a00800000000800000800000000800000004a000000820240000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
