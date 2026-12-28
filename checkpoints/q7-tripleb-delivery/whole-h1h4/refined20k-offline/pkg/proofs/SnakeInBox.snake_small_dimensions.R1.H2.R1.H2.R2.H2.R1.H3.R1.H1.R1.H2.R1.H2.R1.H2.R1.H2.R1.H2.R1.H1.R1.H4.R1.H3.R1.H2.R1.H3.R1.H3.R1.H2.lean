import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e23bc678af)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xd4da2246)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x20230440841)) (.fork (leaf 0x16e2d4598a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x13224444809) (leaf 0x107607262)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2b45588b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xecdd2254)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xb5563234)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x11e635270)) (leaf 0x1ce394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x146685286))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe0dba372)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ee39c5b8a7)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x14224447889) (leaf 0x11161b434)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfbdf025c)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x11f88e)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x1b627c4d88b) (leaf 0x12de54278)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 17 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(prev h 27 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 77 [79, 69, 109] (by decide)),(inc h 35 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1822844e899) (leaf 0x142854))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdbdb035e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x10ce12266)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x87)) (.fork (leaf 0x1622bc558a7) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xf45e1258)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11d80a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1b22e44c889) (leaf 0x125e44274)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe65c5388)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1b235c6a8d3)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x116e2626c)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x101dfc260)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xcd593242)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x13a2544681d) (leaf 0x134e6227c)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 76 [68, 92, 108] (by decide)),(inc h 33 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 23 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 78 [74, 70, 14] (by decide)),(inc h 37 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023c4778e9)) (.fork (leaf 0x14227c4e891) (leaf 0x1418d2))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xd85a9248)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62d4598a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x15623c45883) (leaf 0x109e0c416)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2023fc60881)) (.fork (leaf 0x1da2c45682d) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xf05d9256)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb956b236)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x12263d272)) (leaf 0x1d2394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ca2d452825) (leaf 0x14968b514))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe3dc024e)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ba354668c5)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x11462126a)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xfedf63ea)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x120890)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x1ba2744d895) (leaf 0x13e84c)) (leaf 0x1e23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(prev h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 18 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(inc h 32 5 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f63cc59873)) (.fork (leaf 0x14e29451883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdedb624c)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x14227c4e89b)) (.fork (leaf 0x17a2e45a895) (leaf 0x2b7))) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x134838)) (leaf 0x1f637c6d8cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x73066)) (.fork (leaf 0x1de2fc588af) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xf85e925a)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x11e88c)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1b62744d893) (leaf 0x129e4c276)) (leaf 0x1d239c71867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1722a452889) (leaf 0x14785e))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1298a2)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb155b2b4)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x11a62d26e)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xda19416825)) (.fork (leaf 0x1e22c457831) (leaf 0x1518f2))) (.fork (.fork (leaf 0x2022043c841) (leaf 0x103e003fe)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0xd159b244)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x3705009d1342504601c) (leaf 0x137e6827e)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 77 [78, 73, 109] (by decide)),(inc h 34 6 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(prev h 23 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de39c6786f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd65a5348)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762d4598a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x19226444809) (leaf 0x108e0a264)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1762b45582b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xee5d53a8)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x11b806)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x139842)) (leaf 0x1e6394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x148689288))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xe2dbe24e)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x17a2ec5a8b3)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x16224446889) (leaf 0x1358ba)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x18620c21803)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xfcdf23e2)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc758730c)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0x1b62ec4d893) (leaf 0x12fe5827a)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1c22844e891) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdcdb2362)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2d4598a5) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x10de14266)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x5b036)) (.fork (leaf 0x1622bc5388f) (leaf 0x160eba296))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x12d82a)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xc05792f0)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x13b8c6)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622a453889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xe75c738c)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1d239c728e3)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x11862926c)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1622bc54831) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x102dfe3fa)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0xcf597242)) (leaf 0x17e2dc5783f)) (.fork (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x136e6627e)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 23 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1822844f899) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12581a)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x10ae0e41a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x20238460881)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xf25dd256)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xbc5712e0)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x13a8c4)) (leaf 0x1ea3a4728a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd619431823) (leaf 0x128820)) (leaf 0x1da3346588d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de39c678c7)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x11562326a)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0xffdf83ee)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xcb58f240)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1ba2844e895) (leaf 0x133e6027c)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 114 [116, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 78 [80, 74, 110] (by decide)),(inc h 37 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x16629c51883) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdfdb836e)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da394568a5)) (.fork (leaf 0x1ea2d452895) (leaf 0x2bf))) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x110619430)) (leaf 0x1f636c6985b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x610a212422843084)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x12e8ac)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc3d802fe)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x1762744d81b) (leaf 0x12be50278)) (leaf 0x3d8770e81ce31853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d22e454889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xeadce252)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb355f2bc)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x11c63126e)) (leaf 0x2023846c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c456891) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x105e04262)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xd2d9e33a)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x14227c4781f) (leaf 0x140850)) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 77 [78, 93, 13] (by decide)),(inc h 35 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(inc h 30 7 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd5da4246)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1538f6))) (.fork (.fork (leaf 0x19224444809) (leaf 0x132834)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1762b4558a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xeddd4254)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb6565234)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x11f637270)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144858))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x12789e)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17e2ec578ab)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x111e1c436)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x12620c09803)) (.fork (leaf 0x15e29c4782f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xfc5f13e0)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xc6d8623e)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x17627c4d81b) (leaf 0x13d8ca)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 17 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f63dc79873)) (.fork (leaf 0x1422744c821) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdc5b1360)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1de33c5788f)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1578fe))) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x10d613266)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x5602c)) (.fork (leaf 0x1622bc5582f) (leaf 0x14b866))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xf55e3258)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x126e46274)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14685c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe6dc638a)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x13a2644a893) (leaf 0x11762744c)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x150870))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x1025fd3f8)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0xce595242)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x1ba2744a81d) (leaf 0x13f84e)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 95] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(inc h 33 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 74 [73, 76, 78] (by decide)),(prev h 29 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(prev h 23 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1c22844f89d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xd95ab248)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x2023e440879)) (.fork (leaf 0x1e62d459893) (leaf 0x1558fa))) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x10a60d418)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023e460881)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xf15db256)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xba56d236)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x12363f272)) (leaf 0x1ea3b4748e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ea3945a875)) (.fork (leaf 0x16e2bc548a7) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe45c124e)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ea3946a8c5)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x114e2226a)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0xff5f73ec)) (leaf 0x1e634c49853))) (.fork (.fork (.fork (leaf 0xbe1442780f) (leaf 0xca58d240)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1ba2744d81d) (leaf 0x13365f27c)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 18 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(inc h 32 7 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [121, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 78 [77, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c629451883) (leaf 0x143856))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdf5b736c)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x2bb))) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x10fe18268)) (leaf 0x1f637c6d85b)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x79072)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xf95eb25a)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xc357f23c)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1b62744d88b) (leaf 0x13c848)) (leaf 0x1de39c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722c454889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xe9dcc252)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb255d2b8)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x11b62f26e)) (leaf 0x1be33c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x620bc1682b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x1318b2)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0xd1d9c336)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13866927e)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 9 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 38 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x124898)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x11e23445883) (leaf 0x10960b414)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1762bc5588b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12b826)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xb8569236)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x1ae2dc4b817) (leaf 0x12163b272)) (leaf 0x1e639c718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe35bf24e)) (leaf 0x1a23346584d))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ee3cc5b8b3)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x16228448889) (leaf 0x113e2026a)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1322240c809)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfe5f525e)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xc8589310)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1422744d895) (leaf 0x130e5a27a)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 75 [91, 107, 11] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1822844e821) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdd5b3364)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ea2d459895) (leaf 0x2b3))) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x10e615266)) (leaf 0x1be3746d85b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x6a054)) (.fork (leaf 0x1622bc5382f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xf75e725a)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xc157b2f4)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x13e2744d81b) (leaf 0x128e4a276)) (leaf 0x3d0760e81ca388620a4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1d22a453889) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xe7dc838e)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3cc738e3)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x13783e)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1422741081d)) (.fork (leaf 0x1822c457831) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1035ff3fc)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0x122894)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13766727e)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 12 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 77 [78, 79, 13] (by decide)),(inc h 34 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 23 6 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1822844f891) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdb5af24a)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62dc59893) (leaf 0x1568fc))) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x1338b6)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x85)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x12c8a8)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xbd5732e4)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x125643274)) (leaf 0x1d239452865))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe5dc4250)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1a233c668cb)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x16626c49883) (leaf 0x13683c)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x130830)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x121812)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x1422744681d) (leaf 0x13466127c)) (leaf 0x1d239c54869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 4 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 78 [80, 70, 14] (by decide)),(inc h 37 6 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe05b9370)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x17e2dc578a7)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x110e1a432)) (leaf 0x1b632c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2ac4782f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xfb5ef25c)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc4d82302)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x1b627c4d893) (leaf 0x12ce52278)) (leaf 0x3b8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15e2b4558a3) (leaf 0x148860))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12a824)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb4561234)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x1388c0)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622b448831) (leaf 0x1528f4))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x106605262)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x123896)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x17e27c4b88f) (leaf 0x139e6c280)) (leaf 0x1e23bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 77 [79, 73, 109] (by decide)),(inc h 35 5 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 79 [75, 71, 95] (by decide)),(inc h 39 3 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd55a3246)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xea1942a845)) (.fork (leaf 0x16e2d459893) (leaf 0x153876))) (.fork (.fork (leaf 0x15224444809) (leaf 0x10760740c)) (leaf 0x1ee35c63897)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15e2b45582b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xed5d3254)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb5d64234)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x11ee36270)) (leaf 0x1ce394718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x146685508))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12781e)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1622bc568ab)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x16224447889) (leaf 0x111e1c268)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x11620c05803)) (.fork (leaf 0x17e2bc5382f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0xfbdf03de)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xc658523e)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x1b62ec4f89b) (leaf 0x13d84a)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 24 7 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 17 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844e899) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdc5b124a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e62ec59893) (leaf 0x15787e))) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x10ce12422)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x4f01e)) (.fork (leaf 0x1622bc5588f) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xf4de2258)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x3605c0a01322584a018) (leaf 0x126645274)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e2bc53827) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xe6dc6250)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x11762726c)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622bc56891) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x1025fd260)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xcdd94242)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x1ba2f44e895) (leaf 0x134e624c2)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 33 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 78 [74, 94, 110] (by decide)),(prev h 37 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822844f89d) (leaf 0x13d673282))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xd8daa248)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x2023c440871)) (.fork (leaf 0x16a2cc51833) (leaf 0x15587a))) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10a60d264)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023f460881)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14a864))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xf0dda256)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb9d6c236)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x122e3e272)) (leaf 0x1da394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe3dc037e)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1da394668c5)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x114621440)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x13a2340e80d)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0xff5f725e)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc9d8c240)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x13a26c4a81d) (leaf 0x132e5e27c)) (leaf 0x1e23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 18 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(inc h 32 6 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 78 [77, 74, 14] (by decide)),(inc h 37 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16629451883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdf5b724c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1722d452895) (leaf 0x2b9))) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x1348b8)) (leaf 0x1f637c6d89b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x7506a)) (.fork (leaf 0x1622bc4782f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xf8dea25a)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x1762744d88b) (leaf 0x12a64d276)) (leaf 0x1ee39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023e4748d9)) (.fork (leaf 0x1d22a452889) (leaf 0x1478de))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xe95cb252)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xb1d5c2b6)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x11ae2e26e)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x15a29416825)) (.fork (leaf 0x1822c4568a9) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x20220430841) (leaf 0x131832)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0xd1d9c244)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x2f05009d1342504601c) (leaf 0x137e684ce)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 77 [78, 69, 93] (by decide)),(inc h 34 7 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 9 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 38 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de39c5786f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x124818)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xba16c2a853)) (.fork (leaf 0x1762d459893) (leaf 0x154878))) (.fork (.fork (leaf 0x1922a444809) (leaf 0x10960b264)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1762bc558a3) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xeedd63aa)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xb7d68236)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1ae27c4b817) (leaf 0x1398c2)) (leaf 0x1e639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xe2dbe37a)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ea3cc5a8b3)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x11361f26a)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x12222408809)) (.fork (leaf 0x17e2bc4782f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x12f82e)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc7d8830e)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1b62ec4d88b) (leaf 0x13065927a)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 77 [69, 93, 109] (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f63cc71873)) (.fork (leaf 0x14227448821) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdd5b324a)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3545a895)) (.fork (leaf 0x16a2cc52895) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x10de14426)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x5d03a)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12d8aa)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1b627c4e89b) (leaf 0x128649276)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1722a453889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd219431825) (leaf 0xe7dc8250)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3cc728e3)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x118e2a26c)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1822c457891) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x1035ff260)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x122814)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x3705e09d1342504601c) (leaf 0x136e664ca)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(inc h 29 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023c4688b1)) (.fork (leaf 0x1c22844f899) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12589a)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x15687c))) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x133836)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x12c828)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xbcd722e2)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x124e42274)) (leaf 0x1d2394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1288a0)) (leaf 0x1da3346584d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c6b8c7)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x16625c49883) (leaf 0x115623444)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x1005f93f0)) (leaf 0x1aa3144a855))) (.fork (.fork (.fork (leaf 0xde17c2780f) (leaf 0xcbd9031e)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x1422744a81d) (leaf 0x133e604be)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(inc h 33 3 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 73 [75, 65, 89] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 78 [80, 74, 14] (by decide)),(prev h 37 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x145683504))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe05b924c)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x63e))) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x110e1a268)) (leaf 0x1f636c6585b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x2402803004003004)) (.fork (leaf 0x1de2fc578ab) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xfadee25c)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xc4581300)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x17627c4d893) (leaf 0x12c651278)) (leaf 0x3d8740e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xeb5cf252)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11a804)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1ae2644b893) (leaf 0x138840)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c456891) (leaf 0x152874))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x105e04406)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0xb215429815) (leaf 0x123816)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x13e26c4b88f) (leaf 0x1408d0)) (leaf 0x1da3345686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(finish h)⟩⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 118 [102, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de39c678af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd5da4346)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xde1ac2784b)) (.fork (leaf 0x16e2d459833) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x15226444809) (leaf 0x1328b4)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762b45588b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xee5d5254)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xb6d66234)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x11fe38270)) (leaf 0x1e6394718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xe25bd24e)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1722dc5a8b3)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x14224446889) (leaf 0x13583a)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x14620c11803)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe618c29833) (leaf 0xfcdf225c)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc758723e)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x1b627c4d81b) (leaf 0x12f65727a)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 77 [79, 109, 13] (by decide)),(inc h 36 3 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1822844e891) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdcdb224a)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x10d613424)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x5a034)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xf5de4258)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x13e2744d88b) (leaf 0x13b846)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x15229c52889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe75c7250)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63cc6d8d3)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x117e2826c)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc56831) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x102dfe260)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0xced96242)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x1ba2744681d) (leaf 0x13666527e)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 78 [70, 110, 14] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023c4768d1)) (.fork (leaf 0x14227c4e821) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xd9dac248)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x2023f44087d)) (.fork (leaf 0x1762dc59893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x10ae0e264)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x2023c460881)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xf1ddc256)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xbbd702de)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x13a844)) (leaf 0x1da3a4728a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1458da))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe45c1380)) (leaf 0x1ba3346588d))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1be35c678c7)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x114e22442)) (leaf 0x1fa3746689d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0xffdf825e)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xcad8e240)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x17a2844e895) (leaf 0x13365f4bc)) (leaf 0x1f23a4738a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 18 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 78 [80, 74, 94] (by decide)),(prev h 37 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdfdb824c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ea2e45a895) (leaf 0x2bd))) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x110619268)) (leaf 0x1b634c6585b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x2102202402803004)) (.fork (leaf 0x15e2ac5382f) (leaf 0x14c868))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12e82c)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc357f2fc)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x1b62ec4e89b) (leaf 0x13c8c8)) (leaf 0x3d8770e71c431853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1d22c454889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xea5cd252)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb2d5e2ba)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x11be3026e)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622b454831) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x105603262)) (leaf 0x1ee3646b8c7))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0xd259d338)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0x14227c4d897) (leaf 0x1386694d0)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(inc h 30 6 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 79 [80, 77, 75] (by decide)),(prev h 38 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c4e899) (leaf 0x141852))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd7da8248)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xda1ac32863)) (.fork (leaf 0x1762d459833) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x13623445883) (leaf 0x109e0c264)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1762bc5582b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x12b8a6)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb8d6a236)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x121e3c272)) (leaf 0x1e639c718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16a2b452825) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe35bf37c)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1f63cc5d8b3)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x113e2043e)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x15222414809)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xfedf625e)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0x120810)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1ba2844e89b) (leaf 0x13165b27a)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 25 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 78 [77, 80, 110] (by decide)),(inc h 36 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c22844e821) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12681c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2b5))) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x10e615428)) (leaf 0x1f63746d85b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x72064)) (.fork (leaf 0x17e2c45788f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xf7de825a)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x11e80c)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x12964b276)) (leaf 0x1de3a4738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622a452889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x129822)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xb0d5a2b2)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x1378be)) (leaf 0x1be35c6785f)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc48831) (leaf 0x151872))) (.fork (.fork (leaf 0x2022043e841) (leaf 0x103e00260)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd0d9a244)) (leaf 0x17e2bc4f83f)) (.fork (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1376674cc)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 5 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 64 [62, 32, 128] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1c22844f891) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdbdb024a)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62dc59833) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x10c611266)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xf3de0258)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xbdd742e6)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x125643484)) (leaf 0x1da394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe65c5250)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c678cb)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x1368bc)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x4207c0e81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1308b0)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x121892)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x1ba2844e81d) (leaf 0x1346614c0)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(prev h 33 4 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 78 [80, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe0dba24c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de39c578a7)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x11161b268)) (leaf 0x1f636c4d85b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xfb5ef3dc)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x11f80e)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x17627c4d88b) (leaf 0x12d653278)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762bc568ab) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x12a8a4)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb4d62234)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x11de34270)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x106e06262)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0xea1742a815) (leaf 0xd45a1246)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x17e27c4b81f) (leaf 0x13a66d280)) (leaf 0x1e23bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 77 [79, 69, 93] (by decide)),(inc h 35 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 79 [75, 95, 15] (by decide)),(inc h 39 4 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x54c0ac86450bfa19f216cc8a5092a250c249429982b6003c43182d902a611f42208298860f22c4403862310c60bdc182c6cd0e090c0e42d886111810c063a98759115a07ac10d42ff8e1a259438342fd825605620b1cb3102c62cca17dc69112ba1a3a17cc17911550a9615288ac85ef22c4160820285eb05d445541b98372086410e890b0eb222b41f583e9075e03040a982b30c7a180434142f391521464432855285e31b440a9406f80de0e3445442ef84aa096c10188b485cf05c410682e685db06e40f9821d07521d641f541b98e920edc1f541b3837206cc0a742eb82b20acc30b869685c71c1408a870a85c322a4433855285bf057c288844108750b76424883485b713cc27c81f685b3188438242d18e1a256c38542c9859217d2167c47d05310b3643b88430ff2221a164c575058f15cc15942c58d26256434b42c3916a20ec4b3883685831e343c7815285671a8c34e8158855b07bc0f58705053b218c45a41f78e2a0a720fac1f503ee053a152c1190dc60a7638c8158853311743c7843a852b136c49f84d48527033c0688156851f1acc35b8152850b092438a870e823322b436f81190dc50a0e0f681e9029d0a060de820084ff34ac69d41d383a62e5213dc1d3172509e60e98b9084ef074c5c7427383a62e320c5c18b154d09c60c58aa484df062c551426d83162a82131c18b153d03960728a9884bb039454b425381ca2a52127c0e51525092e0728a90832f065c53d4247832e29e2122c19714ed09060cb8a74847f065c5394239801629aa11ac1f11429089e0f88a12844307c4508421783e2283a10ac1a713e506c60d889e2842706c44f041c3838627520fcc1c313a506764e281f9033a26da108c1f91365080e45888630c461eda100c22d043507fe22b84d883fb137c223849a83e7031c45141d3971200045c541af94fa113c53f41a993d627b40d1c377114d065e537815f14e103965468a8f08c6119445480e51161064653e88f314fd06365548aab01eb03d424188a483172a6c0b58a9c81230ee404888aa8157296c52c88ed145d025e52180ab1489002e0058a5514862914058800b03c607c452a8097140a2854513800b03e2069c52a809714ae28ec51e8a2f1446284c0fe8a02816328644758a1a812f291452189fb11ba27f2005c1ff012e07c450b81e31412074c4fc81b113d202c40c68191032e068c0c5800b1a7234dc4bc400b8016261a0c5c18b1329068e0d4899e832f068c4d64191832e26f20c6c18d139902c60d789da812f07c40f181a70362070c5158a2d1432286c50a8a05140e27ec4fe89f513c62754058819d032226d44db89b1134a025c4d140b1938a26fc4e080b103e507fe0f881e3034e28fc5208a2f03f6289c50a8a0703fb27cc4f588d913d907ee5178a1911ca286a0fcc1f91342056c4d141f9832226920f9c3fb114507c650581611419078e0d381d313ed069e0f181f1034e06740c889c7139227044da89b71362269403989a283e3070c4eb41e3836227920e9c1d3038606bc4ec41d38362279a0e1c9cf000627420d8c9dd02ba277a0d7c18d034e272a0c6c197031a26ea0cbc1a3032e26aa0d1c1a9034626720d4c1a9035e34dc69a8976835f002c4c241a98316264a0d3c18d033a26e20c6c197031a26a20cbc1a3032e266a0d1c1a3034e34d46998974834f002c4c141a3831626420cec18d0322269a0c6c197031a26620cbc197033a34cc6988972833b002c4c041978316263a0c8c18d132e06440cb8d2f1a5a25ba0cbc00b12f906460c5898a831b06340c88d311a5e25c20c8c00b12fd06364c6818b913e2622005c89b12f500260048919001505ce0048917001505c60048915001505be0048913001505b6004890d0015001e00489010015001600288d1000d05ae00288cf000d058600288cd000d000e00288cb000d000600088c90005057e00088c70005057600088c50005056e00088c300050566450889d1179055e44f889b1175054e44e88a11171053e44d889f116d052e00588990011052600588970011051e00588950011051600588910011050e445800a82832224005413f910a002a097c873001504b63bc800a825718e400341298c6e001a093c635000d04963198006823318c400341178c5a001a08ac62b000d04463148006821f189c003410d88f2001a081c473000d03fe238800681f711b400340ed8872000a071c435000503761d0800681a70e7c00340c1873a001a05fc39b000d02f61cc800681730e5c00340b7872a001a05ac391000d02ce1b08002815f0d6c00140ad869e001a054c34d000d02961a38006813f0d14003409d8682001a04dc33f000d02661888002812f0c3c0014073861a000a038c00706160012034c00706120012032c007060e0012030c007060a001202fc0070606001202ec0070602001202dc00305fe000202cc00305fa000202bc00305f6000202ac00305f20002029c00305ee0002023c00305ea0002022c0dd0001010e02f8000805f0164000402d80ae0002015c055000900a60158000804f00a40004025804e0002011c025000100860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x89c0c681a9042906361fd8a0281f32aa407c8aa9031a22ac2448aaa81f3229455580f911650ff65d3862517510fee4fd806f13f90fe652c8a5b085610940ac43f597e6301c6048bf917f62fb44848be487cf05840ab43e5863a12721f1c45709ad0f862b2856305650f7e2a188a6850f32dc1438cb887bb0e9c18b831287b70f5c2ba832887b31b7445643d78aee15ec15943d5892e229207ac0f5091222aa1e7c8a3080a0f3c1e9c41102b10f460478243043905d64558137020e06540ba426780f2228a040c07d0102053a132c26704ca053a1e7c8a3080a02d420043c98dbe22b21d2c70f05fa1c121cec42311810dde65b87cd19710a8e15188b282d32cc40b48b3286b70dac1f5434b89f613e446042f18da60bc21a4c64502a50d1e3eb87d111810b3e45585b7059d0c1667d8cfd06ee212c45642e38e561c940ac42cf915611fc1d485dd06a100ce4588619072200ae3e787d51181008e01188b5068d009e3b4839c804b2b8c57c4023873e0094011802b0066009c065800302b61db418241a590c61b2c31080cd8e1e24b438440cb8196228a013c027116a0d1a060c8ab08fe16a201cc6e7115900d640583c68053188c40382fa804f00e40d288a902b6009c2f283890181009e0ad81a5115200e401280350056008c01988a3019a17a40608387114a0e7c454886708aa009c014815b11620b04167834b0c421edc1a442cf916222a4433845502b6003c2ad80ff021a0b3c171434990160f1a171c3a50c42054a060c8a910ce11542a985550a3a0d2c086839f116218841d24039834a00e40ad80030ee222a42f2838905c500e60d288a9006600d4452802b0006009c0148023004a056c45180cd0bd200e43fd839f11660a5c458825b1016118443287bf0f6e045c0ac838101820b8201cc1a5006a00ac0128023007200cc0ad80031146033445283490b7e229a1a4c8a90bd21dbc17183810566056430b88a504860dc431e838702a60b6422088a6818318841a540bd818202f41f4417782ee22aa171c8a905c60d6c1a44289851222fa171c8a910ce0b8c385870502b2187406e834b0ab10e762f6839c878f0f1c45943618d5e0d821e3c90f052d0ee612688b2874b22c443182c10f750c2e672816f19cd06960128035114a0c2c019802b0046056c00181a50ee20c14459824c834b229400188a3074203340d288ab08fe0d441d788b304920e4c12643a391fa05da182c305070a0e4a1d0c8a3032a03321cfc24d11650e4e4588305100e188c43182c105ee1f0422e845706861c3c17ec0b705f90e3631087b6871732dc65c87db0fba05621b0c4150ef90c9e311886307190c2645181a1019905e606688a28177056430386e6806f1d8c168403380560094011806f0176056c1938347116a229c0128023005602ec063833b0052009c01b8035114a056c0018039006605e4459824d11621fec14b880f04b600441ba836905be22b40a981510c7a1b4430f85fb0ece0c22193c8a9068e22cc45a824d064e17942f481f2864f0c9c45443098cc21a6a063c8a311b6031a0dcc837129e20f20bcc8a50616229c186837506de22b41848151843a242c10c4033804a008c0148027006600e40158035114a02ec0bc830d0372054445485e900de056c4598255049a0c9c45a434784aa22ca193c8b108c20c9a037c06f0716228a188cc1d1861054645588db02a2228c188817685e731f40b68c7e8533341c14c41b9804a008c0148027006600e40158037006a229405d8179061a056c1a388a300de236c2f088b304aa093445a88b103720bca183c55d115102ee183877101750cfe1b08d1085330d846874205840a22b205dc33f060e0e2c01a88a5004e00944598255049a096c45a88b1017617942ee85ef115222ac17a813d114e0da416f815b06860a6205dc307071602ec1c942df88fa117416f439d90fa223a1cdc7bd11610e661cc840686130da41844399924210221cbc86508b21eda1cac87f10be178c447439191621ee44b687bc869322a41a4851b05c10d9e4318366867f0c1c01a88a5006600e40148025067e22d4459830707210e4e3ba833b06990e463b8838b02b60c14126438f874a0d8a19fc2ed067e0c3a1c6c3430e090c1e18388b3116a09521aac50908750d064358354860f228c037815b11661dbc182824c840f218c16882e3017e0562102c2051206081a182c8b1060e188c431830506810e0e27084e511810df665b827d19710de645284af0972125a1bbccfb05ae33f21b8c699124a1a5a1b3c6230e090d8668581711a190d7e32286d10bfa17ea1aec4610f6d0d361a688a2869322a41a1886706910d6e22d834286b3148c290815286af0b04419435588c2154a1a1c6cd06850d462d1894f0b510d3e35087ef0cfd0d36200893108050d2e28e851b02a50d262a987050a3a146c30e8152868f16dc1d483ea868b0ec41f54301915604ec17a42ed8e920c020dcc8a9114a16dc2ed82ed1152146422f886508b206e42ac42ed916209320bcc30d02f216dc17643438d96054a1a0c45d10c6188c0a986cb0e090cfe2df88a6865b030407f815886531a7c35088c0864f22a44588865100e154c28e851b0582054c30f87b682f322ac0bc81f306231724187c3eb12620fa2186c7590e920872185c5bf114d034e06981588613229416c8441088e)) (q (ReplayFast.packedGroup 6 0x57e245878302be1174222835484ff1b341b4815d0a2a0e141c7419d833a12ea0fcc19d149207e41858a60847f067411f827f14950a8e15182d2896f0a8c25b42f385e612da28fccb31989147665a8cc28a3732cc66145139922328a27dcc91194113e6630827889ef310462a44f39886314a273cc4118a5139660e8c3289bb307c61844db97ea302a26ccbf71815135e5fb8c0c89a709bc5f041d396b2074a268cb5b03a5133e5978b42899b2cb45a144c9965e2d12263cb01162d13065818b188017002c57844bf80162bba25dca49047d067625d819d144112ee50e8a34844f345411342719a26089a12ecd151a31091e6898d1880f701ec56c421180f62b5a005c07b00162b6a0d8c211158101ee25d824704e2097403d81b1151112ee1088ac48973084456142279a2e089a19fcd09067d0b4e67c82d2896f33dc169440999e61022151cccf05450bce66682a284f7332c13d427998de09e213bcc6d04ed092663582f3049231da179c2f3190512ce60984af97fa10065f383ff860a2f4a137cba504dd09b65d1826c84a72e8412943fd973a093a182c1e3060a0ffc5cd83fd17550ffe1ff8bb8860b0c145e341d396d6074a120cb690481085e5b3821684e72d8c10941e3895a09cc2008b6103c62dc2200c40116fd12b65a584ab966a129658f84a39612100e57b83f795c2098e566824b81f22aea11fca5f03f103e618580f904c6092c5408a5d047d03e607c8aac8617291c13fca1d146106a64d881a8846b26bc0d4422784fe089c11a8d20844f089c694427f84fe0c2c11a8d1e8617089c69342a38616338c1518cd886170c2c676427b84f633841518cd684f70c2c675427984f2092463d427985e6321a13bc277049231e213bc2f3190909be137827707fa2eca13bc3ff178109be1828bce84db09b413783fd176109be1ff8bbe84db0c145e6425384a609b41fe8bae84db0ffc5de4253860a2f2a127c24f04a60ff45d6425387fe2eea127c3051791074e0e9824f03c62de2127c401170d090613d824103c62dda120c4011709085e13c821703c62dd210bc4011705084e13b821303c62dca109c40117010846108826f00f62a14129421181f22ac20fcc1f904da093c1208a8283f303e455741a9842e0fdc0d4821303f2084420142c999b6065c66e4007800e0b22000c0010c92187c2fd43e389be0f8a1f2c8a509c60f921eec08f026e0654083817e86b7056c1ee4027875e0d6a004c009004d0d7e000835e85df0934177439580120e520fec1fd1149128652d841714b1031e06380ca85bf1e3c16f435186a222aa24ec55b1151126e2ab88a88933150445344978a7e229a24ac545114d124e2ac88a8892315544544489800e17d2241c49d114911ee00085fa82df05bc40e44798f7222c223bc7c1116111d63dd88b082e305c443a4473800a18ea238c7b7116111be3df88b085d305cc174446d8b4a22aa235c5a1115511a637288ac88cf1b8445644658dc622b21a9c00306a5118e0b5847a88a30574031444b82b600c2090c1211149047608e88a4823f047c4524297852e22ca21dc15f0875110e24c88a4887f126c4524439892a229221bc837116910d6004888e886720cc45a44318b4e22aa205c53d114d101e41e88b4880b20e445a43fb906a22d2062c0c51145030e06188a282f705ec455417d82fa22aa1b1c407114509160ae83628443102c45141c38b5222aa058c405114501ee122807b14c602ac52c8a5b14ca105c4518a45149228cc0e18a190122286a03dc3fb0442291452180b10442290c1fd807b038628d450e821707ee06a410981f9080608444d788d3136102c65178a330162070a03dca1900f6286a171cc4505c6311a20fc8ab0b4225142d2411b823622920e2c1c50396053a20ec08d0112053a20dcadd09ce2b7a20cc259029d032606488a28627056c3208339062507fe26f81fe8807100c4e1422184422932169c2d31a0110261698cfe87f7088452741a9835227ba1fbc3fb13fd0f36456860d0eaa1b7a170c8a70aca15020f3cbf903ce2fea15ccb310ad22cca11cc24d11650856622871b188d07ee277813502b207c6002815683c72dbc0728b6c834f2cfc5a08b3116662c9447f8b1c833f2fe43528bfa8333154c454419790120ae4458419190862104460418d8e2e1c4c460418b91520e2417040e58bc222ac0cc819f115217ac45140a784161c6c456409782b60c4a005c1910812062c07281b11516065c10a818d0016069c0f181f114d629645368a1903f6025c50d8a5b079a27b204bc9f3140e025c50d8a1914b629644fd89fd014e0fdc4514097942a280c5098a291476025c528418d831a288c11c80ab146d085611c80ab042a28ec529800b14d9102607c8ab483232b245638409156e064455c440983622a1c12e8271048f03e455941b1848e10241108a530362085451e440994d208845268a43148a299c52d88ef14b108860d88a39146e07ec0e1c19d143d06c60ce818d144906761108409083206c40e18403033910660d489f088130fec5004403937e0cf44e0440196f6001c5be43ff976a00145db43059786190c5e24249860a228c638824918e50c16638877118e50a8e66882a319a50b4e1828cfd05a633ea182c305116908d668d81731a39089e69180091a4908560c68a29046a0fec0f18a04831b) (ReplayFast.packedGroup 6 0x3272062c0c311be0312338c06f0e0919be3af8704890f01540238487115519b64588477127e11d2335c5b306ea0faa243c5b1090e11aa333c8490815198600181588cbf188423d465d8ebe00a2308c807040515463bf8863107d047e45280e1023d141e0cf8c02877b08c40f78584827b0ef42a841358a0e04f4454413395ba2b7c099813502ad0f4e20783d281630cec058453f8bba14fa1abc8b510ca0d5a2c6c2830b2513e63a787571181119e40086a10b8500e6456803908cd12e645583b71106107a0e1c3a9038508d611a858c84e7184427c42498c2209220d7c1af0971078e0d68272835306bc0d681a903c62fba129c1ad04a50b4e0d781a905a62d4a136c1ad04d9134e0d684d2842306bc10841b1835e06c207cc1a9035e03e203dc1af00f5084e0d781ad0352084a1ffc1af03520ffa131c1af0352098a127c1a9035e06b41278c1486ab06a40d783548a2706a40d782d3169906ce0d781a9036505b60d781a902d908fe0d781a9047d02ae0d781a90155092e0d781a904962c9a263c00b098d130600584c0860b06bc0d681a906090bce11a82f2854708d415144b7846a12da13dc23504f50b26164851289f70b2427d42778c2209da13cc61118c609e232dc2c9191919661648c8e8caf0ebc1d981528c7722ac45981770126025420c463981ea229407988b28c6322b40a986310c020f2231bc1070212053a31ac1a7160a2c3a1e7c8a300c20cbc1e745798afa15e40ac45c98c3e1722319c46712a21192318c6c10d86054a2f7c8450bdd06fe19d88070d1d06ee0dd81bf029d146645a851910ce10ca317c8a910ca118424e441794b6105c52c462d94320eb450d462b915604040c9817c887316fc21c4629835206bc0b6841b0049189e15380f30c4b244414b46138c9612463af8740833312444a381988a6718f432081528a0f141c45344bf8ede1d7c0a8400b835e12fc3098acb0b5a14cc00546138422002a2d6c131156d0b26459825b191106be53e8a7f059206bc45342c981c2229211ac2c9116506a60d48325046906b62d681ad11591846633875918c914ce0d8807a81cf22ac03b819b01cd0f061e083350a65183e20d8ab8809302142c940238092008c225460b8bfa185423d4117822e11ba304c04d0ece228a302c3bd0782054a2b7c56f115100ee01d844a8aaf104418f85570bff249c1f645fb882610544604039925200e22fcc8a50fe6113416c45f7864a0c8c22585f581e2229207fc40b01fe12622b8c8a70b7e15c22f9c03f089517c645183890699045e08b84708bdf1dfc21b45ed8712157a031c06d00c507f645284df088e07f448f84828b3322ac0c985988bd7137c0ac40b78e0a049c38780b702b1125e43383890e090ba665f8cc106fa329465542d585aa0ba20fccc39189506764538497126e1262055c19d015607e22f4cbd917d904c656e813115bd179e0fb80cd05a2186c1bf81588bc30e140a945db993232aa2e9cadd09de2b7a2e8cb07161d173e0cd82f88b93180423d45c5826e04e40a745c38d26255c34a40e79156061407382f88b83308c61445bb95ba13a456f41ad972e06b45cc45ad972e183c5cc45a98e1e02dc38245a78312060c45f443d887a10ea2d1c5610b45150645485630a81169608183de8b47159c46045a1987a313a2cfc2431145166e455819b0b33040417a41278c2e1c3c09386988603065418045978566056430b86988b2708c410d4591926e0f522c7cc9d195e32fa053c0a702ad1636179827b067e1024123829904e1162e2b281588b0f06544514585843e241410d458388fa12040a94581961e2c922bfc36d048915ee19d80288ae3111c205456f8aca0e04249456d83ee056430b870e8ad70da4122455d91560bd447b817a862b0c5404b455b915211542b1849c8ab3088449680b0817722b415281f706e602ea2abc31f08220fc22aac8a3081e0dfc1b14553915a183442983c88aa30e14122454f8ea60c8c2a6c3750b7e0faa2a4c8a908c20e2443581988a8f228c047819501850b5e42b82d711590f364568853079915162d880c08a87065c14b454188b2127229fc5b108fe16aa090c197052d0476452811d11e2048229ec197056a1a3a29dc319012d14d6246848b02a503be077814e890f121c24281528a670c6c04b452f82b20acc30c869881bb22b41b9849901ba1192296c10101d622942d880f5038514ae3e487cb02b1106612b84188a5300ec04180e90895149e01e8105089514861dd8244847708ec3aa88ac897707340e7814e89671e1c3c48152895f141445344ad8f0e187423d42cd849a22ca0b9c74702e617041664305860a30ea255cc25187512966128c3689472ffc60a444597aa2fa21fecbd517dd09ce13983fc88072cdc5a64401966e2d4a1ffc24b16410fde5858b20871f2c2c59341b383662be207cc0f915a90d8655e8ad486ab03e4567430b957a2b3a182c3050966309a182c24f095e305a127c21308023002109c1e307fe2faa0f1c3050426093c0f18b9e860b0c145eb42138616084c2568b6486170b4c2558b4e85a7098c2528b3884c7092c2518b228497092c2018b0c849706cc1fb8afa836705b41318ae482db03e41258ad081f308fc07c8abe8063003c006815b009e06cc018407d8e9e05b41b0406382ba01f4033813900c507ee274813303f5))) (q (q (ReplayFast.packedGroup 6 0x2bf458a82791652074c31a84d316aa090436b839300a61da412188a31486331c20b816906aa085c5a88125004a183c0bf439380c20e4a076c8b10c861d94403820301da054c1a1847a894f129c2588116815f045405788b08c2b19e465744038c92192c0a94097812e143c45a4097812e229a077c0f701dd02be30d80ae86bf100c0f140979162025c380861506bd025e3c8850d0d8e1d5c09a80968da322ac0ca86d10ab9025e1da88b3116222ac08a806100e21e0c30d88a30cda1c241d2819500de1dbc398825704b21b442ae80c3114a0cf404b47918d8e143c2034661876a192c33044a186721a52094c6190d29044608881290cd905fe048813515e6229c00284a10eae229c11f813515e622cc0bf802506162b2c28788b50a1a1ddc31644a1948a1284451823f0eae04d41858acb11661ddc286850f11691286012841b114a04cc06a86be82ff024409a8af308362294250817f14861afa3c5cb3102ca2cca2c7c167160a2ccc587858e8f1322ac0ca808f0ab905fe452817f0f12143445347898eae04d445581950f1105fe28788b482570654079818500ee05fa08ac115025619b23c4c55d010e022c20c4785826a253c31547839162186c336812b01991df6121807904391dee12a88b28ef3054c343847a8eef22ac04785988c5b02444518a43082e05b211fc23f0123286450d862d0122228a092cb11164a1c6a087c10f024a19b2287c255116504d609a850f11551dd619d876d0d351dc636b8bf087b322b43a9837507b11da629983708ecb071c40386430672170a059c23100f2087a057c0b3015e1c222cacb490b2a2d1a3b0c5090a16054a11fc23f0156105c5224757916222a42308807022d1d5612a88b28783191c1e042a781e60a9c14b464f8c9e194c1f5439b8736256c237422b847a08ac10e4549915217942a4475186720ed429d474d915616cc20f474b9156143420f4747842e2cec5a8473d86a60562304c60908651a4e45683750d25085e164821683c70b240f1424185920902268c2c909a1074e16481d284270b24109424f8592093a349c8ad10920f22304c94b080d014619e80510c121a4a27dc8a706ea13ea0c9c8ab03260bd239cc08d009a112a39bc24d11651cce45a88490d6a10da26ec1c707eb0afc1e3416997b22fcc1fa84d71836137461684e7187a09cc627851b0db605a411a42dd916a1af416e472d916a220c36384328e570ea42d985aa8ba32cfc0d382b90ba11c9612d88b28af315e4453462b915618ac470859889fb2b7427e8ade8d5b2fe43568bfa8e372cf458283f68e2b192c19c868e8e2322c4238896908f11c362f284610abd09f665b8cb90fba09f221fc483123e10fa070c0e1114d16e62d785b911811c0e441850d0a7d1aee2e380e502f901ae03586ba8e03144428a815288bf117c21d46ff916a1b3c21946fd8842109c1c546fb9146090c027844b014207ca164cb5f0b8e2d7203dc2c900f61be4569407b80f62baa37ccadd15be23ec565427d996e09f465c46f7876614ea379c1eb0b251bc62ea85e50be222aa36fc08502a1143e28788a68cb31dbc3b682190be3023c45144fb914e21242df85110dbd133e573841b02632ae41b088a515ce2ba40988acb06150e8e4558085030a0be645583a305f10c0618088aa893b22a443285050a82162c24e426184be098431344c991461db42f84279899e13245988b3316522c7447f8b1a81730fb405c83ea84df09e4137425384f213ea10bc21704a508461088aea859301ec576426f8cb20b22136c659193d06b613681ad04de2f8a377c26d17bd1b5e1368bdc84ef317c13b462781261b5a1d6c091075a228a172c86f05ca22a22e3c5c7114d0f1604883c511450a3e02b828e81bb0374453413d8d620db409e44818f1a186c1af41c3915617740e143c189020f021e7c05f079d172631e85c88beb189c45945458b6622ac2e385bf0bea0be2293c545115512b636584ac8a43142c1b685208383070429340e9809a03a2144c33505111bb6364813c84fb0a3413e467f8cfe22aa319c63311590d860d783608193228c03580c88333066445446eb832a22a2373c863080d1b9642484048dc714341fd46e1863e1a0a36fc441081517be45a86b510c617ba36ec86305851b6e62e82768daf02540a744538d6a22d221ec45308791b5612182248da7024c22846d1810e022c0a740cb9146032446a80ca84e709cc27d40e980ea03a401d437786ee22c235fc16d036600940988aca8d571aac10a88ac8d77228c06488d702f1196e62582498cb6316c12446af87de246c1f845eb89c617aa355cc45041e311a06aca5b14b2035420b88a28d530df41c588b089372fe44848bfa8693191c1a44493892624f424d42d785ae229a34bc503070e15aa342c3b106d2140c342428f851e15fa346cc1103de303a345c8a916360ae42c7cb25167510e64528323087105a632c858e82c705a40b188be86830d0445446878d8a1b240a946858d920e1c1224681821200340e0803d0cf9069e5a081a716362c9233fc17d11c20bd21ccc39911450d6e2df835a8cfb053c040844a8cc30ce404bc481062e025a1adc74906460fb2144c48106b50a1e65b8cb9050e0a22227cb310af22cca070c0e1089e229213ec27d051622c40ab87db0cc119ee6278cbf18ba32bc13b86798cb2) (ReplayFast.packedGroup 6 0x301c24d470b86be0ae445343ff914e0ffc15c835e8de30d8434642c997ca067c164455d81ca1bc42ae438d9162123429a82c10719018603081588cf70a0c33d4693916a1414399425d8ea61a4a113c25d044d1c2638589570e11115615984548af71db42bd41bf8c461db40df43e788020f9c10b46f786721bda0c7c2b3031d16961b985a48ea3017c0304277989609da36ac0790da90e8e45580f307451c6e3778bf08d2b313413b445586661a52183c8a908aa158c18345978566165c19985c28ab70e3c09242c788c2045a138c8b110c60b1a123c24704e11396458846109c912e6455850d0b6612e2288c36b0791035e06b8510860f0c1c497855a8d171a2c2f8466b8ea60c6433547118b66070a381c0ab06151bee5f88683980e1302340cc35094907ae0f5867b845a086a323c06d08a11326451833b0bca1322234cbd108d11396458886b0c461c42269cc3f189d11a61fe819f0cb1059e495846881af2c74454816701ae1c6a1e7c67b15b90e9e56e83cf15bd072604181c90df50cde32083a7066d074e008800f0d0106b60e981ac89a31344269433f83a6134a12ec33f04b9091e19f82468937126c272457f893630ba260c49b1859084610884c080f701ec260424196ae0902258cae90961104e20988b489bb14342bf41c1838222920b4c3b702d104ae09d812a8933191c3a842a7854e22ca1e1c3c30e0511f626e88b2851f011c147443d893222b2078c47d087900c6078803083c71a0c0f143cd84620f3228bc1eb01650d064548517070e17541a0431586560c52204c4091971143e28781e287af0f5c65b47578fa632e2398c5d509fe16aa21ac86908690e7659d8400830332dc65c87d919720e2c37e87d3073904960c08124844330d461c40619146018411042d383d6080210bc2d3042d1bae11882830b090096012838e8d072c1428744138e021cca1cdc41307a6105422b83470735163e1c28398833322a443583890bca11840cc41f983f209da098c1310961133e60284ce83030f9c59d40dd914e04640c080ff01b9035e01280050b1e04ca045ca5b01ae2962018c08b0061036e303869d0d05036606c80da8dc7212445a43e785722c72145ccb719720e2c146828b07cd174e0d080c282cf2c7459d871b0ba6113a0b2cb311666113c0b3816503e11ab61368cae85332fe45fd86ad0531174e2e980248d7f1f442fd40a5814a0faa283c507099d1ae65f686588d4f2d54120468d95ce12c233dc1fb15bd196660184ce8c6b0c2c01243d787ae32e211acc0709ce126c1398c2d0a3630f411a4631804a2c42314c02507ed186660184cf185108d633d82348be32d4410b4449804a2c4459240db81b622fa1ebc28b051a055a0e0c4df0892110a03ac04d00ea0702111c3d70445177e0ed803a8a430e1429042c9888a0b22281c6010cbd1406280850302a5169638c8632818b0314451459f916a2124371459b82a218ca2c5c2551169043e598810f166510d62ef84348aff22ac09a85050dd60bd206ec0dd02b115a60ca808f05e9129e25385ea8877116c21d40cd8c3603322aac8ab011e166a2a9c8b108ae1f741cd454b80de15fa29dc8a509c60c741ea45139596144a052c0a507dd144e1aa851289330dd424c4513804a183c04844ef8aaa05621e7c4e909de0562110c3d3079e0cbc49682208a232cc459d44d587a60fba054c09d015213521edc7530c61046e35783f1064a046a0c7c3db02b1060628885150c6105f64558181031e05f2251c09d07d110263e987d911810d663af8658866f0cdc29d42998d4e056206fc4090531025e06f86268123025c04886be85cb025c0488628846b0b9411a42c986b2128a0d4c09701220b240d442d38122025c16944e586b21392188c359062103e604880f887ff024404b83fe84c7024404b826286ab02441aa450f8122025c28941b38122025c0d9416d812205b2055c0910155009604b80248497025c048824a898f025c263400b812e002c5808b18860b0d6404b809105920c1219fc2e5067d0a661728298899f0d6460c44c1812e2bfa258c09715f9126e1ac8c1a89331d4c2a943db8c3214bc4918694858f188c23b422387b60b1c194421b843623a4111447b8486023c10c410d9162115c086839a88cb22c422b87cb0735093e2b1858a806300fc0184213812e0d64048821309460e4c127440b8ec2149a200c401042d101e45a86bd0dc90e4e24d8be485cb0b944588d0310da3412172cd0305ca34121accc0f06b2303c35c8c1086b322b40f78c10834f2cac0d342ff914e1a7435182b306de03b40bfc3ef123a0fca0b4c3c50752167c0a84111821a1692087c56902ce22a2076c40b065a1262057c8ad0d621d14232409795e604d457a404991522c745948634807300e428788b48073012445686b5021e045401c80499166012428788b48093012404b80af0a1e0eb420386cb01da14d41ac8319062503b602488ab012a024c20c4097929e20b445587830be101260878111012e02bc458861b01da045402486cf0e1e1dbc0a8404980921434453404981221d5c458861b022a025c0878111015e03b410c876f05fe152c58e870f0d6a308c140850f19de2f4403480610cda14ac64a8c350d1a315c623813515e634141c58ca511562d242cc8acb009228bc11f81af00f62b4c57f84cf0982)) (q (ReplayFast.packedGroup 6 0x26c25141458b9a0512119c233037a087205bc09f016d07ce0f9876f0ccd0c26385850e8097012c184448b84aa22ca244c701027901ae4518077032a01aa22dc8ab0a6a1692067c05b0686033a1a8c4f5078a0d42222c4590a79027e04f868e887718fc2cb40b9864602e2100c013001a0a0c100418b82a6110421d414b8cb2133c1c984448293122c39541479152179422d818a828b052c0a48147028a13842dc84888dc31d4c37047b990c61ee23e0c643038e0b1615982c5100e0ccc29743f581d60fd22c7c58f1145101e45a82dd12da101a2ffc2c111690fc62ff83f082f7171c2d8817a8af301c42bc43d1838e0f42372c8b50d6a1b9214dc2af05350cbe1978352881b0cec20647bf846606d43be47bb81e60be23d5cacb08361e723bcc5d10d4d078619e81e105f50b9617283f68e2b18843bc46358c6a029a337c623100e1c5226cc6230cdd135e26b84d907262fc2058c0b111450c2e11f830a881b1db420642358dae136c5f883110469035e06b85f08f430ccc22f479d95a61a321b5c74507620daa23dc6cf0d8e11ea3c9c0f3011e13744534791832e0a9a3aecb29167d1ae65f2819f0d71157e1e9843888ef06dc15342758e4a065c13a847686730cc419c4249849222d221cc5b30871027e04f8698849f056412783810abd170610a85c08bdb1b243c944158bae17b21efc8a70a1a0f7a1b1c8a3082a1d741b1478b8bba1d422adcb0507cd15662ac88a289eb024c04a8419116507c63c581f1089d10e61b7817e88031fcc2268438842f16c445341338e4611ca098c2c1049100160488b0507ee08fc098855b114e100410b810f089e001409942db85b613d23c0c4030ebe1a3a3bac1530a661aca0fdcadf15ba2cc4599810f0afa07ea163c2c7116110ee2c1843a8ee712bc4584711836e0fd2382c8b3020211f234dc54f0b7e0dd449887688d03229419185f88cd30cbc27182948c971ad41de88ac8c271db431185a90e0a0acc1c285330ee9013e19e804f0cb914f6458886b0c4611e224cc6c70491000e1718003014d0f2e2b782b281d3073c07443398d460b12165c1350595092643181eb129610ca085c1e103ba030a04cc2490d023132039c499100e01cc455875f1166192c311809902161a3c0e383cb06720f1a1e5c80701321d7c32586230d361a7435187b702b10ce6311853d08ae1c9430842cb859610ca189c339005101ce1e587110626220c36383cb0c26192c311875f0cd201cc403869a8e23015402385348def1bf4204439590060e52289c36902fd0e563b9839485cb08fc289409185ca024445246718ede077417d4587867a0cec2c380c28ca701bc33841778b8e16cc0bb421184222b7403d81b115722adc47c8ade86970d2c45246518ca2181c329879c87cf0f9c453416782ce22b210bc125042d117e121876f0c460bea0d9c7bb115504960d9812480a7014c22f46e78b921e82360c1b30f5511ae23588aa88ab017c22a40cf80b2033a35bc75f0f7d0e5e1cb88b08cbf1e0432f4431886222aa2dbc5b711551ace24686f68b4b1c4445545218b4a22b212ec25d1159140e12b88b2886b201421a44938d66140a202c493115106e60dc88b487df1b04202437b8d6e1482053c0a7188904c63c8813083d71b9c45a4021837a07aa00cc01d003204ca00fc021003e04ca08dc3ef0b8e046a11cc807047222c21b2c36506f505be3ff816e8e3b1dfc373463582d60b8a289c5130c690fee1fd88b48e1f218c387407d8e3a1d7403e42ff83220bfa3dfc76f0eda099c10f40a7988e1aac05346178c2e0bea23dc1c708f51ef61c087068f7706542e282f48f73143442384368f6f1d7c43186230d8e16a2247c0f3091e22aa31acacb114a2adc20d86348cbf180c32f47b587820b7c0a947b38e92155a3d8c13502760b0a3bac8070ee91ebe45a850510ca0b0a3d5c1250be119c63af83668ccf19c40bc42f18cce229a069c0a501a50006160815305e200022a8c8470d8e15423d4c5c7030a0faa2e8cb0f00922cac2e844e59162201c272424b86ea1d141f74125847e06bc569868d1622092c09288a68f4f095c45947a5914a11fc0fe46d584621b52122c50b04890a6e14d82968dc31a8c37043e784c60f9a287cb1d0a1d10262048cb68ba7228c03685d28f471c9412a84368f43053c25d8738804f1d4c013479b849a22ca164cbd105911cb6410881f08ed0dee1bd8244826704cc20d88a4895f22d4431872c85ab04d40c984af11510aa615482d482d3071c0b4459f8f36095445a88a70e4a1ad42cf47698ea60c8c1f4445f8582117a2dbc5b70ed11e7e18884e686d70dac357479d8bd60f523cdc7250f36095445a894f10c61ccc453479b91620932221c4e308851c5e42480ba86971c5c1a540cd83ee03340ac42dd916a143444182dc8f3322d4286879790920fea235c5b70cae11aa1a5c71303ee0c841a546e5916a14343724167817607dc0b345c9820a172227ac4f503191e56663827a86970d2c1ea4793870a1c123c8c36108361a32067c2c10cbd01ae45180cf00d51d5e3ab8cb68b9303f40a744318a1a16c4218455b960a2c3c2ad88a6880b1e342e443fb880a25b41fd443188d624cc2184769876e11aa3b2cb3b04811bee36b86fa8cd70ecc33546f1847e1bc2203c8b51106101a0cbc19711650f664b083d88ec3) (ReplayFast.packedGroup 6 0x7b403140f981f21a322bfc31109e515f615587a48a2f1dbc3af85168a0f2f44283457990fe178c236456b8eda0bea2afc27f08b5150645a88670dc90f2e454886b0a820f2a296c8a910d615042b787c08a5311743ba428f875e0a3a211c6f708461bf21e2c31f0789144e5e88be5033e1bea283cbd90d710ca62ec8328899f1d1c1aa808b08f20592262c3a900ca157a1c9c6ef072615fa23cca5b08562962074c75301d202920c7cb31166609942be818e82530acc0948158878b10ac1f842ed97b62fb42834265966615e45984235849a22ca0d0cbd108d20ff42bf417190d60e1c364411d839e14a2074c6e10c02195a062c8b510c61cca051c8490d6a1ba2023c0a3116622d428680471162212435a88630f45028e12a88b2813722d43bf83430f7101d60e3815080af0c9408e4025804a1d02023c8b10a26011c33d80750a26011c1d784cb0a1622cc296836902ba16cc04d805704c9026e2d9868080eb0cec4514057839e03a439c808d064a0bb41f540478a260ebc1b4850b02ba22b445884cb0b661ef445a886304fe1b3445984cf114614b43e380470f4e0a8412c8419097603a42a18171013611e2023c33d186a144c0ae850b06d232543de88b519de22c402b8047075e1a3c13f88a3148a1b3426588b30a5a22b42678be50b6601d45e887c71152068466388630c46308c6528ab701560314392825904ae1e8c39386e7083a201c39681f3074a028c04d40c5875e142c366856b00de09fc52284fd0d1e22a41b2829318ae067c2d9876f0ed61bd42a380c5188e2d1c23683c5046a21e437e44798d1222c44318623074a131423c47c791660c3c15082590a0212ec2a147bd84aa22ca33dc8b5108e218c366877f0371133e26788b28a8322a443585408abf01a42af45678fde0f52289c513116a22c440385670f1e1e343ba4567898a080a289c2551165133e0b4852d08f9130628688b4813b2c7404e42358e3206b4353823480eb188c45a8863116606f414f83c70832150c13a808d00ea140425f83a4857306ec15c8764837718c41204015802e00540dd867a876f19642bf41718c46150c12c80b7083a12fa097c623099e21042b38171005604bc3de815885270edc1494491915a1ad4289429391061242120cb1d164a0a4c120410f8e8e043c3a0449597b2125204ec6310f8d01d619888a300ea026e04e809a83031aa40c08438892b1b5c26043f3868604c21cec4bb078d0a4e5828628823f0954459409b81360fca025c11f0929001652280ab160a2c3c59288a7114600141ce801d8116059200dc01d0036228c1498079009512b631e84ac89231b1c24840b18bba02c2258cacb0d860d5425846458c8a180406746fd8dfa1aa421484088f8f2c943a047c58d6202ea3b9c2550b6f0424455848f116a220c3b980f70b6e22923d2c1ab03a11dce45a81091156143445347178e4a09343b9400f8026003c2d745138e2e22b21e2c5b30a25030627a83c5018116c6212836f07d10c3e45285b10f4900be0d1802f02ee0c3a248c74909210d76432835c8f8722ac28685268f7722cc12a45cf915601dc2e7460387ee18a406a83ce8943201c25044ad8c0612b2247c0f5091e22923d5c7610726126a37cc07f0b191bc611f87ab15711b0e56586f089831a0c260839387262fb206ec8a7115a0dd4424831f06320372288c8ad0d86144218ec31d061d039607285dd05e9008e0848022896318c4307836088d7015c02c852308d508fe11f868d09621be418547799156023c0cd82f48e832c1445387470be20ae458e86288e57228c521841706a91c9e1a182488e4718a42d683f68e3b0da41d783ea8e33156c024417182e21c9c39181588e2316fc34046c98d92136221dc75f08750f6e1ed88ac815702ac34684b10df21c0a378c4fd15a612c43d58ab90e050f661ec88ac8b73229455b841b0de10f66306885307b210f2263c4c70b7106b61c7855b04f201240d640f989fa03e2260cc09098115fe604857e8937302424d46ef980e15fa26bc6ef09ad1b5e3778bf28cbf1b5c26b4241967a09022f8cb3d0be108461088b128ca3084458a400b8422002a03dc07b1625156e03d8b14871f01ec005409181220e3a1fbc09107ed0d860488b10847f08fc1b041af847e06ba055c0ab06c1143e3f9865e893f019424f4125824a156a284c65111491406392850e829314240a44131826222d20c5c501031516be20c88b28817102c45543e7824a0f9a243c487115516ae23f85cd0b5e16aa22ec78f08b90a6e14d88b28e170934459470984aa22ca1fac3f511651b1638e88b488ef11dc45946b38e2222ca325c6c70c95184630888b08933126445a445580ba1152067c055019d182630488b483c3065c0f045ed8ec617b2165c725059519c60cb86708c831904359457980be15e2343c7630d0e1d0232fc44d0a56183442987ac8bd71914362865e892318fc248449f8bd6111c24f44878766121a347c6cd0d2d16e613c85b88ccf06143dd41ad8d4e06b22dcc779035913f605581ae83e322a458d82b90eb9043e087801909fa07c2242c38910d61c32029c4ff00ae121422080528a330d0c28c43098c461c3a131c263061110fe21f88a48a7b065c15b82f68a6b071c3be40b58e3202d4384450f849a0bbc07d827088bb117430844cf865223043fe86988947)))) (q (q (q (ReplayFast.packedGroup 6 0x100620088a4813312ac04c42218442189228bcc3509ed134e0cb8464892f1dbc12180b687a70f4c3eb8496894b28bc52183970e450e1e2738299992a1aa414c8386892f1afc1e943fd84c60ff2112c283045a0892219c76d0d96125a1fac5230d9a10ca059cc95186a13dc1398bd117b2329445883f50a0e30a411e8411187232dc65c86ab0c4a09dc3ee80b282070d0c30940fd984630a445a810301fa220c62b4103984630a41498c57020511f60e38150882330d465288b11872189421a41c591660afc08081c487eb0fd40e388b280eb220c121807483d71ad40f5432f8822138c197428d80f609e20f2ca5b14b20fe4216828c80830794020444781161682222c1c7073110fe31b81c5838a0f1a0e5c1cb02a510d664a86db0c2a09cc370800300ca09f2206c3b508190d0639f83b506810e66047824302a10dfe1bf8398847b0e4c11e442f848610740a8423d89ee1b8410f85c10b41076611e821c83af07640eb80c2881b0ec416043ed9162160c09081cb8c42072a085c65302150f861c1856711810dde517837687bf2b2c51788a515720c2c0344041808215f21e5c6250db63254652821f196e18542a9800280a730a40294397945e1caa1c3c6830dc901a6314860f00d10dde4518a43082e0b921abc76b08690bb61768c2886971b6c64a84f30cb6094c13d4053992a30d410a84e70b4230e413986db0cb6014a1a0c3b106ad0ca61d485dd065101a651780690c510ca61bf840f081901a62dd83f70c0601a41fc408b811611e431a417f881e05fa193c37d06ed0ba6458861f11620b04458880703950a8e20484230e9e0fb213dcc9519321a04174827b01be0a8c12342d3837a0b4a170cc23043e30a40cf865885b722c431188630e4a09642808271097612fc1d242c58c46201c19984550052190c25f428d885e00aa113c8a911621184403834105ed087e61a84f718721894370420f835e1bc2106c6610315082e45a88670e6508263288048840b30a404e85068327329c4588c9506fa1b22059c6150005029e06f8246803f168400c801f014d000e28f80b305e632dc65c8247051a000c06f416b915604dc0c941579872134c13b82530d9104be0488746823f1c042a8411d91660952082cc45188e082410685a680cf229403387ef0319006e00d88b30ad2095426040038006087a081cc35044d03f627984d30dc103e627b84a504a61a5436440bf815616b407c401b9166147400d80bf0a1a218c35a88490f4502fe08f88b48037006c45988ad017e07a40f685c908f902fe00d88ad116608c423e8585020a01fc20c401b8a3a15ec00d405d8eda1784193401b9166167c00d88b31146090c45681c700f2054200dc51d00ba22d4286886300361c9439940b38a3e1a32033c8a50696111c16d843e8037228c4568231003601e410e88b3115a006c28e862300ce07a40f685c9078e0adc023867080cf228c456801b00f2164a00dc51d00ba22d4431850d00361c94399401b80361dbc45981cf114622b405981ed0831014e64c826d0cf60ba417986888037017445a851d10c6006c28687250e65006e45981cf115a006c0f68418803722cc0e78053114622b4118864300ba1474126841902ba01b4033801b040a22d44318623017e1b2c29440bf8b521c3c107820b02ae05ac162405d91660952029c51d0332017402988a90a8222cc12a405d80a6228c03c851d115221ac27f88ad017e228c45988ad046214d428b851d046a111440386430c4622a427f869900ba1a7c35083e1079611642e585d90722064419481030b6a0f7a05fc6f30b261c9437f405d8c4622a427f8699013e1a7c1e582b30b96176402e85b5025d017631188a910d613fc02e83810ade1c1c2e585d90e3e02fc097884305c1014e28e88a910d613fc459805301fa1ad442487a281fb22d412a88b280a7147407e847d0c46228c03c88a9116622b428b805301fa11f428b887910fe22b428e8235088a201c1944053878e164c25f81ed03de0ab41c381e1023a0adc0cb8623115221ac0298533016e1c941cb411d914a047420c44459166073c11886b703da1062194c6430c4622a427f8699013e1a7c1e585cb065204bc3eb84448a2f228c45680790a3a22cc45a85170a5a1bca07ec51d115221ac27f88b301fa1bbc35a88490f451bbe459825511691ba606f824685470a8c28f867906fa329210fc65b04f6326417440fd916603f408288a300f2147445682310b1a0a0c10f876f0a591b9e64c867a8a5b22a427f85d50a591476459824d1161146e5f2819f09b5125e30e8496844f13dc61c8273099a146c36d82f30c2a089c65f851c8dcb1684370c2730db61b2628d86150d1b0bcc65f8689848e147613d80de84db09b428e468184da32c233cc6790a3919ee33c8cb08c4b30fc62844f7987a13da266cc3d18a10e3e1c784cc84f30e3c13c400b801609e2179ccef05e512de67784b681bf33bc06f45198eb21cbc10f412f90ca04ba148c2910ce20542017c71502a500b6016802e8a17146445a40dd923a0372009c0130df1127e39388b480e301c424f428f8a160a3a2bcc579115515a612a8716816302c4451446b8ad222aa1aec46b1155072e1ae88b0829317740a440238396008a300c6251165178e12688b281230d84048445d88ba22c2090c48f02410d8611f836080c7) (ReplayFast.packedGroup 6 0x2e658e8b250eca07ec120409b805a0634453824d1162057c320809a814b057c04d4069986a1ae411e4067986a13dc51783810dc2111c092402d914e063445a80670e921b1c052802d00d222942df8323068a0374431807301c602e42bd80d5114603d423540e38c461d2445285bf06460d1445583ad0756228c0ca865d05ea0cf407a81f30b62035206ec8b1049a22ca06ac8a50b7e07f43af863f056610ec1b889250c3a0bac0a9844107c901a601680a501aa1e2403440d59162093445940698af6228a016c0a5031a22d4033874901aa00b445285bf064622cc2a783eb115a068c071806910fa037412688b281bb025c06e40e39166093445840dd914622ac047846b02ea1dcc14186470831025e3a485bf06460d140b983c10582045a034c725093100b6455818d00ce22cc07980a5116a1d24097800f1146095c3b1806902b60c6419a814f0c4e00b407280dd069a0a0c03786d280d3063403380e30286063445a806701aa038c4558749031621dc43e8725014a04bc451811715722d245e88a2f035e1c14107855b04f20cfc52184170962069c353865f159622cc07987b304d21d8c12b800f198e218c36381c70e76189c04b8035078e07c4072807d18462c140e586c106222c745ec86d714860e5c03488a3082e32945e88a2f04d606842348c29044230d43c18c3909de113c2698213192a03e208bc86306b6045c240862107a619b203ec8b515ba2b7c1d384f109da01f40c8803883e322d443184930825072e431850508c20e2438682c70ac6093a0a1c7250931038e0c588b081ab019c39f818d00ce0ed41d888b511661b1c098824d116102960c688b500ce22a4342850510ce02941a788b301aa229433080e30b06093417440e3914a19842df875f0c7e1a140fe82b30b2e0dc4492861d05d6054c10680e307c90356454855d04720c1c21d40a5831a22d403387490286029445285bf06460fac06a8193914a22a419185bf11661a1436381c70282229445488670a0a0d3c392890f0f460fb429b85390c5e129c24141778582072a0a0c24d11650356459824d116102960c680670282050c45988b51152219c3a4818b115222c423088ab01e622d4282808f01aa157439281770c5e12743d785370149062e12688b28287063445a88a90a0a019c3638341116609344584141899222a2054ca2f015104be00788b304ae1b4208bc7490b7e0c8c1a287b4812f0a84079836f081e05fc08d809702ed035607981c70e4a00d408b40b581460562033c72500cd02b651784cf004902a609780d5004902661b08b2480cf100462b8b491156063445a8bd1145e06bc0338be5033e22cc66380a9114a2adc2dc85bf0836156c13c833f09b602640a086a70ee21d840568067033e2f945a48bd1145e06bc05485b90ab609e419f84db11662adc452841b0132050435387710ec2331c2008c9518ae22ac0c688b504fe15ec34d88b1194e308c1be8513043e30a4283814308d61ddc31c8acb066e0c2c04e8433031502b64518a4508d61ddc0478639159607f41858631186a064c43180ad058a0b8c05a8c230a2616841a58c391852141c5828024815b22942df81fd116a22b442486b5015a07aa0c9cab7145e0c2c45285bf03fa067c5f28bd1035e16e42ad8279067e136c3b887610836325445a88b1194e0df40c986c1013a296c52c808b08f2141421284e70532082c61140b58b7e0dd43a986b50ed2028c05a815883272f445f2877117b2141c11e4143945e1324316809c8133019c0cf8be516922f4451781af015216e42ad8279067e136c452841b156e331c4598401192a315c0c688b511522c6c0f8850509921a9c10585550ee2308c56587610a260c2c28b863104e61a2c2838c2904421b6c13d8193013215241648a4507fe022c1a58c351871050651781af0ab62c142e840a99166019c0548789114615ec12688b0815322cc0c688b5049a080a033c8ab031a22d41548405114a16fc4598705038e019c20288a5031a22d413f841511620b7c14484570c21019e451846b011e090c222847b0c720c3445681fd09220dd442487690a76109c214859b0ff21fbc18180670c12050c0a080a8851322d443185330c260a241a14415849a22ca202c2a91156063445a88b3001e071c0798257078e189c06e81dd08f90e066118bd9092a0e02154c8ab031a22d44548505041622b445984450991037645580f3115a1d4c1ba878911461ad417c8177055203743d444019166105420088a3087a0634455851d116603cc28188b5001e071c31383c703ba101221ec57b049a22c220ac8b311520934272403980720b0a202c21902a21b3c21e44018f1211ac45280f508010e065f682e0831b0954459413f89fe158c22c841480c3228c26285dd00c102b645283230b7e22b412e852d0a420dd43a98769015a109c251853b0a1218cc09f818c81470dd40fb80a2855322b43a98375075a24c40bb80dd07d105fe1b7817e84d31aa41b7826884d70d7c0fd81e284d332dc211826904d6046a117c22f030e0aa2097c025083607ec55c812e840722c440388a908c21c94101434f91520e042b28404831b0d3c2e1880d031914b645687530921148e43584610baa093a051c60701450f3e517820f096218c406aca5b14b2035421283ce89df155c277451d8e2222921a2c3690689)) (q (ReplayFast.packedGroup 6 0xb6454814710ce0e242f28437069a0cd41a1401d84c222ca001c0031165001e2738156800700b4001818d052622d2001c02d031a229c06e81430006001645a88ad07de0dd442487530c8214342d98623018a1ad43c782c1079218cc32b8027051e193c33186f506e1000e0a1880700ce00b4320818d116a229c28685b3049a11741a1804b000605dc1d7869680072c7401680dd0c82063445a824d08ba089c65281430af6291404d800300ce331c43c887f024a067c5f288a70a1a325462b8bd1145e06bc0038ab9047e156c38c827909a2136c00281250112023420c4005858a0074565830b079e02e459287710ec201b4016809b114e063445a850d01ba0494033887f10f2050c001824d08ba1904113801d15960b1455c8ca50af629146638c9518ae2f44517859d00662c141ef800517b201a2036cb4701ae2f64283839300d2325428b8273005a19040c688b508ba15ec5228807114e28bc65c8181051607941d786570032078c16083ef0592308c61584ab0795012e311880708ae18441c8882102210076311857b0542201c2d980eb008e0074014845f025e0c9425f81ed00da11442e986430346048c2e18223009500ce2d9842303020c7c19986a306a613ac1514007805a0374320818d116a093422e8227194a050c0018067198e21e443f8125033e2f9404d88a70b66325462b8a2f035e0c8c0138c23000e2d1c00e8acb041e08240d686a709b6144c18885170066063445a802d0136229c2d980dd0286093422e8323004e308c0cf8be5145e06bc0038b47024a019c0018641044e007410781ad09b60c4456582090d4e144c28b841b194a15ec5228cc710f221fc2868c9518ae0eb406085cd0546087c3708c290a0e02741aa808b186a1682019c2c505c6007c3708c350b41007e19185b3196e32e43ab84230d521f641b783e909f215d40a2401d8c4615ec40385b3008e117c097815d011207b40368533058a032c28c85b10251001e0c688b5005a026c45385b301ba050c126845d0646009c611841b163a19041138ca50af629140338cc710f221fc092819f17ca325462b8bd1145e06bc047859d058a2c14171828d000e011c0b940079596083c1048b0f09a22c9426d83110302001c28985170dc230d42d04007841206ec3b2801d06a9000e0a1802d114e16cc0c688b5114a0c8c16f8027115a063445a802d0136229c2d980dd0286229419182df004e308c51781af0b72156c13c847f08360c3c55b8067198e21e443f8125033e2f9464a8c5717a215ec0a48a4502a22c7438c824d09a2329426d83110006063445a802d0136229c2d980dd0286229419182df004e308c0cf8be517a228bc0d785b90ab609e403381510e32134426d8311049a32942bd8a450c820d0c20d830f156e201c663887910fe04942868c9518ae011c014875b02e62d1c3538513003e2294191830f0b6632dc65c842308121f6c2e6814509c2001c2ba873c803f087c6148507013a05b452d8a5907f210b4019815f0986149a001cacb061606ec289851704e6000c0c688b5005a229c2d988a506460b7c0138c23145e16e40d781510e32106c55b8acb061606ec289819f17ca2f442ad827909a2136c1888ca50af6291443f8879061e11fc0a48cc7011e16741628bd10ee2308c4538c95005a063461a801f070e108c21c4003968e027428380fd185232e411081e50db6078c30a82c90956000a0b9c0290eb6201c22f887f0a1a16cc047859d01aa0b1432181290b86119c21c842105fd054632088a505be0d0c187850d0b66175406082c50a46057c34782c102a21dd20afc3af0cae0b040a8c5330c15009e1f780270ee905264528323188a311c17187210e52138c19986a306a6109c1f04143846a22c209fc64106ae04fa033c02d0c82063445a88a70286218c385845d093e019c160414391621e6a09fc8b50a1a16cc452832308fe0b7c24f83430f1a0b041fd865706d2210c42085ab07d61d3c1f040b3984608d466380b2825f03ac097808d083104be12c82910739019e45a872507e9007e28b86e1186a007c033412581ba045e451857b049a22c207cc0eb0542093445880470c46150c2b540dd831a00b445381c701ba093400780f901ea22b207cc503085d03760c6802d114e037445188b5049a03e443f88791162118443288a30bae0ea428683890ea2121409f83630a4615842d1861b00561ffc1c840f9875216cc3988149091a1c9428540dd805a229c0c680dd049a03d206ec0dd031a22d401688ad01f201d4044808d083103e60c688b5005a229c06e88ad049a22c40e3824301aa14343a683b3075e0b0422e849e81eb22c445a850d0e4a0312072c8b5114a0b7c23f850d01ca01d4044808d0831039645a848706ba0fca06ec18d116a00b4453850d11460374335824d01ca22c206ec1c7005a228c453818d116a0ea42d9850d0bba037412688b1054209fc43180f5038e22b427a80f308fa07741e340f58b4a15e4236845b02421c941c688790d96188422b84b50f4619b403085591082038a072c8b504fe0b0406240e38f9e17ea06ec02d11460ea404d88a7031a22d42ee8cc71846131420b8a4318ae2f4451781af114a2adc18785b90f86106c316855b0e321c140dd827909a230d4565865f0ea2049418882e317b2139c36b8299049a329206ac08f02a1) (ReplayFast.packedGroup 6 0x1bd4015867308e500960a980cf0bfa09341fc8ca502da081410f40198046019c0038641116a15ec45188070006006431e824d08ba14a41a1815d008a095c20e82c505b5006651781af0086083c2ad82791596019c45a800700460a4c4538641014a15ec52288a3100e188c029819f17ca000c09a8bd108aa0934652845d0686331c0198b47067e136c0238b05161e174435387710ec200641d782e3116a0a4c62b8365004a308c61a838680330b0417b81770a5204c4062827109522c7406785fd10f221fc61181e515be2c940ac844f0a260b9405681610a0e0062023c007033e2f9451781af0086083c2ad827917a2000c0298067116a008c14988a7049a11740198b47067e136c09a8cc7194a188c4038455159615ec52285c302521a740b0852307f2113c5828b1d041212c41aa80a905ca1a9c5ec85070ee20e4c3b08018806715ec45188070065006628b8b050046001c45a829318ae019c4538641014a32542bd8a45033e2f945e88a2f06be0b246158221043e10d41eb84ab0032308c18280611571010e01188a700da190c1268047008501b6029800700ce15ec01188a70c82029445a829318ae29144038623033e2f94001813517a228bc0d78455198e08d43d380470086170c09481cf0d3a05842e2852307f2113c5828b47163a02fc1c7807b161e174419f8b250d4e136c3a3877117b2141c3b0839300da145c55c83f706be0b24615841080db001c2838bd117b20e4c011829318ae01840594043800e008c0338623114e000c07582a101f2150c45182fb097e010c046841880d3229c01185b30e39019e458823480c30c8c45380230b66000c09a875306ea212427d876901b603a407640539166095445988b500461904113824c805b01cc17b40238046095445940258ea602d2011c8b3000e067c5f28b4917a228bc0d788ab00060094582828d067e136c03d88fd004622d4453884906ea1d4c09a802d114a2adc28e85b906461a6c2a785bf0ed215c40ce85d1017a228c52283ad05e21a9c66387710ec2019c0628807081a315c030847906660b14215809102da117c61080c9021e144c13e8507058a30840294067849a22c2030c75301460cb2016c0030046229c09a802d000622ac01282a101e604e409b84bb0c0100b6458825b0189009645380231152000c09a87250415008e61188ad116a2d244558007033e2f94453800317a228bc0d78025011e00b44528ab7047e156c13c833f09b60c4403088b1194a218c311851d11660b1440382df192a008c0d386a70a26145c0348137027212ec25f8313068616a41c58501186a0b8c05b85a10c7e315c033406980c222c440388b3115211841774067998e1b82030c8b3049900ce09b8139006500b64558025011e22b445a8007000600b409b8139116612ec25f8061115600b445980f3000604dc09c84bb0c020a82030c8b108ba201c162831306860b6a019c62310c6023c25d84bf01aa0c4c1a18496805b22cc11c88a9005a1184177402d9166093445840259166228c003824d0af622c2011c23f160a2c3a003c709000e229c01188b3049a03d2011c007114e000c09a88ab004604ec459824d11621c9406240238eaa22a400388a7000604d4392820a800f22cc0038254803b22d43bf86dc800f229c00e88ab116a22b401188ad038e001c00e88ab02d20a84126800f004a095c2174025916a22c443188ab114e16cc3a5887910fe000c09a88a30b4a157c2ee872502421b2c31081b908e21cb44208457096a018407185588047229416788a307720394458401d800e315c00e8c95038e22d461188ad114e000c5e88a2f035e0e644518a43082e09fc011813702722c1403d828d198e1c140198acb041e22c465283970ba213440128003115a001c01181c7027203cc15085af052e02540ee847c804b229455b841b05be02441f382b917b2125432f86d70f560a2402f8065061e1aa41708b4907f9008e0e383991146229c0cc824d1161001e45a8293116a071c00188ab005a23f409b8139006601a445a88ad1156000c0168137027200cc4588863114e23f43638749038e04d4079829b045e1c941e385af006a0b2c3d182bb012a1cfc39a82d705f201b445a86c7003a22ac001802d026e04e401988b110c60b2c43e873f01e616bc04a88a711fa151401181c7006a1c946528c2316922f4451781af160a0a3419f807b0e0a083c2e886a70cbe0c445878acb198e325404b817f0f6601f455c828b0c6a0594185802517b212540338b1d0c520d7c2348c29186a001a036c8a30486013c06380c30bee0f140378155029a1ea41f882d1040e03642a982e680d3229403488a3011e01b42db841880db22d403488b10d8e042c1e34069914e16fc3a48323068a22c416f834907560f04343887d012d019e45885e5039500ce15a8251087d00b645a86c70e92229c0018135115200b445488ab038e03cc12683c71162065c23082ee805b22940a083230b7e22c41a0819307d5007600e88b5114e211c0018135049a22c43bf88630585007612688b1114e007432080a4803b22d400e88b10efe22ac0e388ad0732228c4538847000604d44318199086e04e42d7815b08ba0d0a00ec8a70a3a22ac15a81c7115a0e6445180f3116a211c0018135052e0074392825f08fa1dbc01688ab05f2171408981df0895))) (q (q (ReplayFast.packedGroup 6 0x229c01288a50756011c2f1849910fa025a011c277018500060008c230006001c0f38a2f035e2c1403d820f0ba2007c45a8025114e011c392849911062d243538b1d0b0222a401183770be2290c4518417159621f42f183ab098e135c04b8ab904d6023434188b301e621dc0db87b30e9209a40158c950ec602d465286c710c600241168041186a1e0c31a816500fa0e9c2d0805504a618640fc80908057001c454801f008e229c01288b50e4a1264441802311461d8c1d580b51166000c0db87910bc6218c423846500721ecc0ac4025800622cc00381b7003e22d400488a7008e111401588a304fe00fc45282df004a042420c4025800622cc01f88a50646018422288a3036e00ac02388630e4a031c01a82590832189c0ad847d004a054c3b786210cda11c407d83a5065e193433280ce807f000c45981b7005600fc2d74061849a22ca01fc8b301e6000c11681b7007d00ce00188b3036e023c121846b02ea04241124007808e201c00f88b5000e1b1c43188a711661c9428084990ebe011c311873b016d001e03080330012000c459829f008e188c00f88b510c600540de808f0056009425f86370b52150c00382db05660ccc3484061914615ec0234057800622cc0de802b008e188c07982a70a06096420c862703c217ca019c24d1165008645a85150d9a10da00fc8b304a900665f2810f0bd2026a000c021003e1ac401988b5008e229c3af8019114a13ec04e800900ae0ec400086d90611015e45385bf0e8a0dd419183ea803322d442480188043007c45388a30042015c34d88a480af228c45a8849008e218c00188b3037a0eac07982a70bea096c0cb8061018a0b7443e8877026a00e4029824b0b8e18ea029c39b008d00ce12a88b2804322cc12a401f8012229c4598003037a00ac0198021002a023c31b801e806700cc451869b114d00ce00488a5006622cc0798003037a00ac1168419007f00fc04a857d0896075423e4033808e15ec45140318cb6022a011c8b30062000a004c8ad0012122c45388b510920064459808f003e123c011401f916a22cc023825b09ba031200cc047116a218c4598793010d002645380090ef622b445a86b51092011c43188b304b6031434981b9026a22a42cc80950126106445940099146229c4568375008e032406a88b510c609fc42486b500321d141d580af0bc6046400485bf013a034c357801f082604c422b862110fa21dc1e98474801322b445a884906ea02bc38988b311460eac35a87450232000c02385e310c606dc0cc88a501e61c943c8806103721ec400488770066115c086846f07a6015a019c8a3054a029435d8750803322b445388a30d36032c00180c911660b346528c57115a035445a86b5114e21240238863192a079c56583971146066451784171486006410a8c21035e2c1403d88a5157203cc00784770e4a02cc31387a30576018434981b900660be409a8595163a02640be8187098e014c03384d7050e09ac04686830afe09cc04886db186a168206ac8b304a9034e18e82a481970f6445340c9808e15ec45140c384a6024630a86790121009e32088ad0ea60dd442485b3008e000c01383db0cee144205ec6db0c32030a059c2571165029e08086b281171b9c045409d8e8a02f204dc19f0c310246048809b014d022e045809d194a0df200fc745114e011c206801f114e21241ba85bf008e1e34160870101fe02ca061cc390185031e12b88b28187196c137808a813b09b40634087916a1ad43928436806303cc01885af04ae021c0d9408b8d5a147c045824701be024404e80c30bb5031e04580910dd1030e1938c948017084400540c1960a0a3205fc75f0cdd02f61da801e817717ac08f40b990c6117408140b59146103c1bf40b38e8a0ec4069836a815b2f9417640a98aee1f5c23140a58232135202bc8a500060aac3a28375008e092c08d80570b7a0384274834708c5015e3a2824b07e2171c02b40a387c624840ff4099835e00642ad8049163a05b404c81bb03f61d92025c04b116101561f3826317b606a2009c05500b20ba2006c00d002502766608794813732fc25b4091997e1e52046cbdb0dad022e66382f28113126c27b407d862213da036c76109e501a60a58c2a805b00b44584067894a0dda030c1eb11690056008801480a72c145178ab9047e2c3c45280a9114d011e45888b30499011612688b280871c040784033836a08a40ec402b81260802011c8a50b7e212435a875303fa02ec011853a804b1b3c36382808047000c33a825c803f0c5c2a64019817e083a002c5bf06461d241a240039166095400188b5000a22cc4038500800f150c28040059166093445840039166229c003802300ce000c0028254800722cc3dd88b5004619040338623114e16cc00181350032229409f832308fe0b7c43c887f0686007c31e895d0a66195c1b4836500d2193c3a786550a760f540ac84e1070600ac099401f800e067c5f28bd1145e06bc00c85b90ab609e40118067114e190405288b502a21c6426884db0b66229416f8323004e308c1888343198e04fc43f887908362adc1498c57192a15ec52288070c46014c00184550066007c5a386a70a26009400380670c46201c22a88a50646008c32088a70b66000c09a8059075e0da4122836500d2102c1598597025205643a785cd06f2) (ReplayFast.packedGroup 6 0x22b442480310d6a148416f862307de003c32181cd097617140ae817b02a607f415984a0801f001c45988a9001200940188807114600bc45686b5109214844318c35169202143338a45003e2b2c55b8703020e042431c88a5001e07d4016821906b21e842b6400f98422d2445488b3010a199c55b81b1000e2b2c452841b0f3a06b410486a70a362f9438d819f0d0601f445682150b42002462b86db04de2c745828629007e00641f78623100e1ad410a88630ede117c14283130666113c380835f0bde02b40074019846608745e88021003100c65a48007159622a445980850cce0094522801f0012228c0178c21115a315c61a821504aa2adc0d888a508361e740d682090d4e146c5f2871b033e1a0c03e85a10db6147401c402f820e0424042858d00c612ea012c57b004900ae019850e804308ec45686b5114a1fcc256860d079a00cc0b3836d0041009645888b30499008601e803680330064007cc95187200c2004c045115222cc0428667114a1b1c00481c70056065401083c7001e22cc00481c7004222a4015808502ea0ee417c81950092056c01281c8801f22b408582df0782003a010c8b304aa011445488b3010a199c45286390012071c01581750212012445686c71092065443182df0e4a22b445282490f62008439f873b02f6124c0fe8153062a00ba015c8b31152021433388a511460f041dc8024801f19140204009808a218c3638007115222cc0428667114a0b7c5a48acb156e06c420d879d04121a9c0d68b1d17ca146c05f88070c4601344518a45032a194c381801f160a1c6c3148009008a22a445980850cce229416f804d1146003c45988a9008a021433388a505be188c40388630212010a007c5030366013c0e9400997a2197431f819f0bd20cf41998587076e05e424b8c350f6e0344132802b01120e2c31a835f059201a461c800f192a00241268ca4801f003c05d404d817e06fc324805c80930a0c36a4045916622c412640438ebe1b1c280841902ba100c05b4039807222c2020c48902a500f63c3803c8073329c01c401f963a22a456588a5156e007c381810e805f00bc456403f963a2c142c04033914a0c8427185910066229201ccc9506fa007201bc7f3007200da01ec7f3096600e62c1831b038100de0218152801f211c4b384df00ca017c3f9844d0efe115c43185eb0a56118c01e84df089a019402f852b08ae118c2b988470fe61dfc3d680a90bd60b7c43e887712ce220c4598831005a228c3b187b50c0a003c1c286ed0b1e00dc298812d0bf200e4460403d886e008438085250b060c6c03840398cc605ba016c12b005900ce1908442805f1d0c3e2402d861e01dc015c19502760c040bd848f03f900964588863100e188c05c85ed08ae00b2011c8070146184a007c18501e6003c17c82570101007e3618acb114a2adc20d87030891001e08e88b51166006c08080850e4a0b5400388ad008a0314458401d84e60242004c4cd0045001e00388b10469001e00388a31166040408e88b5003600ac00480850c5605ac09c84bb0b261b7c2c681ef0ede056c43183670c460e1416083c7032e0adc29e827101f60e941988670801300ac00d8009116618ac09c81bd046e04040d5829f078e007c0cb803d03a618fc0e886a500a100260038a4309fa00bc060801b16922f4419f8b1d0056228c4598101023a22d43828be50ece18fc0cf833909b6009404283a30c560be40b582d5156e04e458284bb001202ac03d83c7184601242c08197057a0ac4353818f020a1dc4289874700da17a400e402597a21c145f28007148613f401780c100362d2419f819f09b6228c3b3863f067222cc58e802b0202047445a87850c5604dc09c8b0500f602141d184bb05f22adc1e380ab032e0af415880490b02063c08286a70e8e1dc42f483b700da007645981010056006c3158139026e12ec1e382bd010a0be41588105056e32940cf80071146047445a801d00e632540198c230c3208841298c350f6e30e41c58024806722d44318733027a0b02017c11d116a219400388a30d8e0e2426c402b800e0664451401d823a22d442386c7116600743c286c4804b09dc048401d803a22d2004c8b50d7a1e5a003c077033622cc080811d116a006c00382310ef20f442e78009026e04e425d85930b1a07bc026873901420f1c15b88b10c46218c2bd81f2801300244548461100e22cc177400991621e6a003c01b000e039c45240078012001c08e88b50f6e01dc45981010036173c07385c70ebe201c32e82c50c7e14bc25e81fc803f1064459401d908e0072004c009033622cc080801b003e04e433f401f80ee22cc080801b02d60712004c11d116a1b1c003886305be22a42308009100e1d7c311817108061e0404f812709961272004c007023a22cc15f8199116a01dc0cd8101078e1b1c3af836700de075a003c8b111660932002c0a10cf900060028047003e22d400088a70d0a001c03982c0800f00040238461003e178c30888b4800b00044598007001211142644001800e22cc00180a71166096c4538025000222940028047003e22d416f834906461d2424c88830056228c2df88a9000622cc00381b710c6002404782430e7e00cc0ba822507d61ec40ad8539005e19d416c402b803e22d4453802504fe011c0158073058100ae000801f116a)) (q (ReplayFast.packedGroup 6 0xe00985dd000622b4453800b00520efc1dd80168007004c2ee847f042e009c0018013001211fc45380250042003c01140038006229a00bc01f0055004e4538017005a22cc00e800b002600243d1402d9162093445940178032005445188ad116608c40e3877c800b0014453400f802a003c1de4011802a004400b81cd0b190026004829c805700240624029801200aa013c00900510096004803280430024010401f801217fa00ec0090dc5004e0048452801f00244b388b480171304004c8b304a900064598035049a00044568005115622c426087250189001e459800d0831000600480070002001445588b3006a045c03c8641047200dc0a9801f02ba09340164009800222cc08b8079058a0934458400780622c144598001022e01e4005824d006a007431e805900b630d40138003000a22ac32085b31166006462b84c1168e067c00088b1194a004c01782c50af617fc012860b001e2c741718a451846113c004875d0d862f4435384d10b021d1c0034027800a00d445988ab0c821c9412688b1004e127a01bc24d004d00d64598254801f003c45a401b839e006a015c005005500ce002843111690016002800080172c1445380031596002a018cb05114e000c5658210805f012c45a4013802622d2016c2db116900ae3e188b480530d4445a402788ba22d2012c3ef1169008616f88b4803f0d0c45a401d8d9622d2004c76d04ce002200cc015003222d445380050971006e07b80830075000e0018000800f2f945e884db000d005600088a68007001400d88aa8003000c4568015003a22d435a88490002011c45a8863075e0ecc00f4001800222aa00fc2c10371007645982548007000c459824c800700044558015075e008445a804707660b04001801f116606f41d688630c4612fc14081ef055a1c3c403866d003a0bf41998026804300541d6801f11660b4c0014015802a0004455401d9166011c4038500802b22cc0238025116a218c28680150d6a21243d14015802a22cc1264015802a22b40108025116a011c00e88a3072a1db428688630c461c94403853f0cda0cec058861710f20f4a010c8a5003a228c3b6801f004a22d428685b3008e015c403802106520cec3a586170096056200ac047004a22d4456880700520ccc00a4029915a00a200ac01f000608b445981bd043607b40f7801504b2107416d4027808e0074311802680530074023801f000622cc0de801504b2107425f8028804f1a442d482b2804b22cc12a401f803e22d400084b8803b22cc00e82548043228c1d4878a803f22cc12a401d803a0004455401d8002007445188b50b6614341d48579000622cc14f804710c606dc20f855f0386177443c8621034a1e3439b8121022a11c402984b50ab1007600088b50972007400188b3036e005412c842e803b22d42868047115a03143c78026803322cc12a40098ede1d7c119400591660014004880708c20bba004c8b1049a22ca003c5e9033e1e7c28985a10179001600288b304a9001600288b50a1a002400c80070e4a007406288ac803b22cc45a872501e6071c2868085095e11f400685af0bbe0f1a003c019116600240e38005116a14344548085000e229423f801f0486008435a84070f3211141e885890b3a08ec18780c5003a12442718295067a0cac2a3854b0581008600f80090486006445a800511660214456807508fa1c9424c401f914a00644598009038e22d40028085000e228c00f86b50039007e00388a51166002404281c7116a001445183c3003211fc16f88ad001a164c1de81e910c618dc01a80a30c25007645a884908fe177433483c30a1a0dec43180c505820cd414a84df03ee179c066876f06e6166a00cc8b111660932004c8b5001222b4002850d00321c940624019916222cc1264009915222cc04280090c4615ec4518063003a061407983dd0a0612ec0a784bf00320f1a00ec8b3115200242bd88a300c600740e78418803b002445988a9000a15ec4528085058a0c3c45a82df1146188c4318807097e0c4c1a185a9074a10ec0178275078d00660f0803a801f188c431880706260d0c05b400991620e7a002c8b30b162d2445488b3010a199c55b81b1000e2b2c452841b0f3a00fc00281c7001e00844568019078e0aec17c8189001208ac15781630e8e060c14383b9194a1ad44248c210b8e0854290801f192a0954459801d17a20774119401d969222a44598667156e06c43ce81ad04121a9c26b8c57092a15fc00e86db186a168200fc8a50efe007c2fc4021916602140048005038e003c23e81dd078d006645883b8800b00144568019115222cc042800f0af6228c18084dd04b6031200fc3210a1d001600c88a9116602140078009000a07340e781b30af6228a002c08505f2164c36f800d0d9e07a43b7802906ce15ec19e806f11460e840ba8004803322c41cf400f9166095400388a91166021433386390012041c084800f0dd622b400c88490c96148400f88a50efe1fcc015401f992a229443182df042a308461a8c5700421efc5e880231692001c56588a9116602143338ab70362229420d879d04121a9c0d6865f0f3e2914035801f04fa12542d086db003a09346524021800e22a445980850cce229401188a2803322c4166400f9166041c0848639001222a40428667114a00944518195005e) (q (ReplayFast.packedGroup 1 0x144554003914e0024456800b003200541188003114a22cc0e3821d001a004407780070036076c1e3400b802a22cc03f808308310026392800b0055) (ReplayFast.packedGroup 0 0x453800100061cdc45840038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000080a000000080002000000004000028084000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000080a000000080002000000004000028084000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000080a000000080002000000004000028084000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 86, 91, 99, 101, 122, 157, 175, 205, 207, 215, 234] 0x4000080a000000080002000000004000028084000000010000000000000 hsat ?_ (by rfl)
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
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 49 ≠ false
    have hv : Q7.OrbitH7.ext p d 49 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
