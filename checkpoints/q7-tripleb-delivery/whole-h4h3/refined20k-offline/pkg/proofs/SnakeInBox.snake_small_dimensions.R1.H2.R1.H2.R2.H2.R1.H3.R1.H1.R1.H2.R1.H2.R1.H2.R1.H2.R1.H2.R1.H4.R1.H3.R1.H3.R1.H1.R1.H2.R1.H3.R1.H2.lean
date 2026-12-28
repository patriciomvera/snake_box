import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d639c718a3)) (.fork (leaf 0xe619c31823) (leaf 0x13d673282))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xd85a9248)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x7e0ec1b833)) (.fork (leaf 0x19a2b44688b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x10a60d418)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xf15db256)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xb956b236)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x12363f272)) (leaf 0x1ee3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1da3ac728ad)) (.fork (leaf 0xda1ac2682d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe45c124e)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1622bc568ab)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x114e2226a)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0xfe1ec3983b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xff5f73ec)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x120890)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x132e5e27c)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 11 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 25 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 18 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 32 7 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 22 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 37 3 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d239c728a9)) (.fork (leaf 0xf21a433829) (leaf 0x1438d6))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xdedb624c)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x20238440861)) (.fork (leaf 0x16224447889) (leaf 0x2bd))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10fe18268)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x87)) (.fork (leaf 0x1ee1dc39867) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x109145) (leaf 0xf95eb25a)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x11e88c)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x13c848)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xde19c2782f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xe9dcc252)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb155b2b4)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11b62f26e)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xbe15c0f817)) (.fork (leaf 0x18622c41803) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1318b2)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xd159b244)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x137e684ce)) (leaf 0x2023846f8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 13 3 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 27 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 38 6 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x14167b284))) (.fork (.fork (leaf 0x2702e03c0400720d81a018) (leaf 0xdbdb035e)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xee19c2b847)) (.fork (leaf 0x15e27c4888f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x10d613266)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x10ea1b)) (.fork (leaf 0x10a175) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xf55e3258)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x11d80a)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x126e46274)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da3945686d)) (.fork (leaf 0xfe1bc35867) (leaf 0x14685c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xe6dc638a)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba36c6a8d3)) (leaf 0x1ae2644b893)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x11762744c)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x15222414809)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1025fd3f8)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xcd593242)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x134e624c2)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 12, 60, 92] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 26 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 19 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 15 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 75 [76, 73, 107] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 23 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1d61ec3786b) (leaf 0x144858))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x12789e)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x17e2bc4f88f)) (leaf 0x12e25449883)) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x111e1c436)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x6704e)) (.fork (leaf 0x1021e434859) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xfc5f13e0)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x11f88e)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x13d8ca)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1021c434851) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xeddd4254)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xb5563234)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11f637270)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x15a29416825)) (.fork (leaf 0x11e23445883) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x132834)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xd4da2246)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13ae6e280)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 73 [74, 75, 65] (by decide))⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 27 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 1 4 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 31 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 10 4 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 39 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e63ac71863)) (.fork (leaf 0xde1a433863) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x12581a)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x20230440841)) (.fork (leaf 0x10e18d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1338b6)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xf21d439855) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc611421803) (leaf 0x12c8a8)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xbc5712e0)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x125643274)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1da1b42682d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xe5dc4250)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x17a2ec5a8b3)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13683c)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x14620c11803)) (.fork (leaf 0x102a03) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x130830)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xcb58f240)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x133e604be)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 3 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 7 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xe05b924c)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023e440879)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x110e1a432)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x5a034)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xfb5ef25c)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xc3d802fe)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x12ce52278)) (leaf 0x1be3746d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee3cc59873)) (.fork (leaf 0x108a0f) (leaf 0x148860))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12a824)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb355f2bc)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xea15422815) (leaf 0x1388c0)) (leaf 0x1ba35462895)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15224444809) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xda14426845) (leaf 0x106605262)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xd2d9e33a)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x1408d0)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 13 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 35 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 0 7 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 24 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce38c53867)) (.fork (leaf 0xe21a433849) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xdcdb2362)) (leaf 0x1de2bc5582f))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xea1cc2a853)) (.fork (leaf 0x10d18f) (leaf 0x2b5))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x10e615266)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0xfe1dc39867) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf75e725a)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xc05792f0)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x128e4a276)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de3ac7386f)) (.fork (leaf 0xde1ac2782f) (leaf 0x15069928c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xe7dc838e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ea3cc728e3)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xea1642a845) (leaf 0x13783e)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xda1341680d)) (.fork (leaf 0x2022043f841) (leaf 0x1518f2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1035ff3fc)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xcf597242)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x136e664ca)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 12 6 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 26 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 20 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 15 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 23 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 38 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xe21b43584d) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xe35bf24e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1be36c4f89b)) (leaf 0x16626c49883)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x113e2026a)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2102202402803004)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xa212423809) (leaf 0xfe5f525e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0xc758730c)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x130e5a27a)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3945a875)) (.fork (leaf 0x1e61ec39853) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x10613f) (leaf 0x12b826)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11b806)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x12163b272)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15626c45883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10960b414)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd65a5348)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13be70280)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 73 [77, 65, 89] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 28 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 22 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 36 6 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(pinD h 18 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 32 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 25 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 10 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 39 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e63ac718c3)) (.fork (leaf 0xe61ac31843) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xd95ab248)) (leaf 0x1622bc5588f))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xf61cc1d833)) (.fork (leaf 0x19a2b44680d) (leaf 0x15687c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x10ae0e41a)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x9611421803) (leaf 0xf25dd256)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xba56d236)) (leaf 0x1be27c4781f)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x13a8c4)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xe21b42682d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x128820)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x17e2ec578ab)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x11562326a)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x11620c05803)) (.fork (leaf 0xf61cc3583b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xffdf83ee)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xca58d240)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13365f4bc)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 11 6 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 25 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 18 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 2 7 (by decide))⟩,(up h 79 [71, 111, 15] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 22 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 37 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1d21a433849) (leaf 0x145683286))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xdf5b736c)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xf61cc35863)) (.fork (leaf 0x14224446889) (leaf 0x63e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x110619430)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x4f01e)) (.fork (leaf 0xee19c2b837) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xce12423843) (leaf 0x12e8ac)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc357f23c)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12be50278)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1de1bc3382f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xeadce252)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xb255d2b8)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xea1742a845) (leaf 0x11c63126e)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xee15c1b817)) (.fork (leaf 0x18624c41803) (leaf 0x1528f4))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x105e04262)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xd1d9c336)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1386694d0)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 13 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(finish h)⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 5 4 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 35 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 30 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(inc h 24 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 38 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de39c71867)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x102139) (leaf 0xdc5b1360)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xda1ac2684b)) (.fork (leaf 0x15e27c4780f) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10de14266)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0xf21dc39857) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12d82a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xbf57723a)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13b8c6)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1e23bc758af)) (.fork (leaf 0xde1ac3382f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xe75c738c)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d239c728e3)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11862926c)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x2022043f879) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xd613425843) (leaf 0x102dfe3fa)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xce595242)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13666527e)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 26 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(inc h 4 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 15 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 23 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 38 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d638c5586b)) (.fork (leaf 0x1d61ec3582b) (leaf 0x148689288))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xe2dbe24e)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x17e2dc4f897)) (leaf 0x16625449883)) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1358ba)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x73066)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x168eca592))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xfcdf23e2)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xc6d8623e)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12fe5827a)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xee1cc29833) (leaf 0x149862))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xee5d53a8)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xb6565234)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x139842)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0xee19c1b827)) (.fork (leaf 0x13623c45883) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x108e0a264)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xd5da4246)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x13b66f280)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(prev h 21 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(inc h 6 4 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 36 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 17 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 1 6 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 10 6 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 39 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d2394718a5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x142854))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xdb5af24a)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xbe15c27847)) (.fork (leaf 0x13e2444788b) (leaf 0x15787e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x10ce12266)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2023e47b8b9)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xf45e1258)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xbd5732e4)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x125e44274)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da394668ad)) (.fork (leaf 0xe21bc3584f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xe65c5388)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ea3946a8c5)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x116e2626c)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x12222408809)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x101dfc260)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x121812)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1346614c0)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 12 3 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 26 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 19 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 3 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 15 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239464869)) (.fork (leaf 0x1d61ec3686b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xe0dba24c)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023fc4087f)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11161b434)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x5d03a)) (.fork (leaf 0x1021e43a869) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xfbdf025c)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xc4d82302)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12de54278)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1021c437851) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xecdd2254)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xb4561234)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x11e635270)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x19226444809) (leaf 0x1538f6))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x107607262)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x123896)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13a66d280)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 13 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 27 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 35 7 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 31 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 24 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 39 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1d21c434867) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xdd5b3364)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b23542c855)) (.fork (leaf 0x12223c46889) (leaf 0x2b9))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x134838)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x85)) (.fork (leaf 0xee1cc33857) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xf85e925a)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc157b2f4)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xf21642b855) (leaf 0x129e4c276)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3ac5786f)) (.fork (leaf 0xfe1bc3384f) (leaf 0x14785e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1298a2)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ee3cc738e3)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11a62d26e)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xba1540e815)) (.fork (leaf 0x12622c41803) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x103e003fe)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x122894)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1376674cc)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(prev h 12 7 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 4 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 34 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 23 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 38 5 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1b43584d) (leaf 0x14968b514))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xe3dc024e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x17e2dc578a7)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0xe615429843) (leaf 0x11462126a)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2402803004003004)) (.fork (leaf 0xfe1ec3986b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd212423809) (leaf 0xfedf63ea)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xc8589310)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x13e84c)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf05d9256)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xb8569236)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x12263d272)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1622b41882d)) (.fork (leaf 0x15a2444688b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x109e0c416)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x124898)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x141852)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 28 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 22 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 6 7 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 18 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 2 3 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 25 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d639c71863)) (.fork (leaf 0x1c61cc33863) (leaf 0x13de74282))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xd8daa248)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xee1cc1b833)) (.fork (leaf 0x19a2b44888d) (leaf 0x185703604))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x10ae0e264)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xf1ddc256)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xb9d6c236)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x13a844)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1da1b43584d) (leaf 0x14585a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe45c1380)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x17a2ec568ab)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x114e22442)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0xf61cc3585b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xffdf825e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc9d8c240)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13365f27c)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 11 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 25 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 18 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 2 6 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 14 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 22 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 7 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 37 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d239c72869)) (.fork (leaf 0x1d21e434867) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xdf5b724c)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xee1cc33863)) (.fork (leaf 0x1a224447889) (leaf 0x2bf))) (.fork (.fork (leaf 0xe214427849) (leaf 0x110619268)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x4e01c)) (.fork (leaf 0xee1cc2b837) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xae12423843) (leaf 0x12e82c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xc2d7e23c)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x13c8c8)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1de1bc3384f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xea5cd252)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xb1d5c2b6)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x11be3026e)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x13e25c0f817)) (.fork (leaf 0x14624c41803) (leaf 0x152874))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x105603262)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xd1d9c244)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x13866927e)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 13 4 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 0 4 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 24 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 38 7 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x398370680ce18823026) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x2702e03c0400720d81a028) (leaf 0xdc5b124a)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xa213c2684b)) (.fork (leaf 0x15e27c4788b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x10d613424)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x110a1f)) (.fork (leaf 0xf21dc39867) (leaf 0x160eba296))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xf5de4258)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x11d88a)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13b846)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xde1ac3384f) (leaf 0x1468dc))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xe75c7250)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1be36c6b8d3)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x117e2826c)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x19222424809)) (.fork (leaf 0x2022043f87d) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x102dfe260)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xcdd94242)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13f8ce)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 32, 20, 60, 92] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 26 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 19 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 23 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de3ac7186b)) (.fork (leaf 0xf61ac2582b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xe25bd24e)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3545a895)) (leaf 0x13625449883)) (.fork (.fork (leaf 0xae15429843) (leaf 0x13583a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x6a054)) (.fork (leaf 0x1021e434839) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xfcdf225c)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xc658523e)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12f65727a)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xea1cc31833) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xee5d5254)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb5d64234)) (leaf 0x1b627c4d88b)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11fe38270)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0xde19c17827)) (.fork (leaf 0x13623445883) (leaf 0x154878))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1328b4)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xd55a3246)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x13ae6e4da)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 14 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 73 [74, 77, 65] (by decide))⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 21 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 6 3 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 36 3 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 17 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 1 5 (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 31 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 10 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 39 5 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d2394718c5)) (.fork (leaf 0xde19c31847) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x12589a)) (leaf 0x1622bc5382f))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xba15426845)) (.fork (leaf 0x10f18d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x10c611266)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ee39c5b877)) (.fork (leaf 0xfa1d439855) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xf3de0258)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xbcd722e2)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x125643484)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xe21bc35867) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xe65c5250)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x17e2ec5b8b3)) (leaf 0x1aa2d44a815)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1368bc)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x18620c21803)) (.fork (leaf 0x1021f43a86d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1308b0)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xcbd9031e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x13466127c)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 26 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 19 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 3 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 74 [90, 106, 10] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 7 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 37 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1f23a472869)) (.fork (leaf 0x102169) (leaf 0x145e84506))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xe05b9370)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023f44087d)) (leaf 0x16228448889)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x11161b268)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x5b036)) (.fork (leaf 0x106a0b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xfb5ef3dc)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0xc4581300)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12d653278)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1021c437869) (leaf 0x1488e0))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12a8a4)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11a804)) (leaf 0x3605c0a01322584a018)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x11de34270)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15226444809) (leaf 0x153876))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x106e06262)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x123816)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x139e6c280)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 13 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(filled h 26 (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 35 6 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 76 [75, 74, 80, 92, 108, 12] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 31 3 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 24 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 39 3 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e23a4738e5)) (.fork (leaf 0xe21a433829) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xdd5b324a)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xee1cc2b853)) (.fork (leaf 0x11018f) (leaf 0x2b7))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10e615428)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x5)) (.fork (leaf 0xfe1dc39857) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xf7de825a)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xc0d7a2f2)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x12964b276)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1de1bc3584f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x129822)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1de3ac738e3)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0xb215422815) (leaf 0x1378be)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x2022043c861) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x103e00260)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x122814)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13766727e)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 12 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 26 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 20 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 34 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 38 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e23b4758cd)) (.fork (leaf 0xe21b43582d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xe35bf37c)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x17a2d4568a5)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x113e2043e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x610a212422843084)) (.fork (leaf 0xfa1ec3983b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb212423809) (leaf 0xfedf625e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xc7d8830e)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x13165b27a)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3545a875)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x10813f) (leaf 0x12b8a6)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xb7d68236)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x121e3c272)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15587a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x109e0c264)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x124818)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x13be704de)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 14 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 28 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 22 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 36 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(pinD h 18 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 2 2 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(inc h 32 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 25 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 39 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e63ac718a3)) (.fork (leaf 0xe61ac31823) (leaf 0x13e675282))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xd9dac248)) (leaf 0x1de2c4578ab))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1722dc1c837)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1568fc))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x133836)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xa611421803) (leaf 0x12c828)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xbbd702de)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x124e42274)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3ac668ad)) (.fork (leaf 0xfa1b42682d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1288a0)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1722dc5a8b3)) (leaf 0x1aa25449815)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x115623444)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x12620c09803)) (.fork (leaf 0xf61cc2d83b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1005f93f0)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xcad8e240)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x133e6027c)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 11 7 (by decide))⟩,(up h 87 [88, 85, 119] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 3 3 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 33 3 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 74 [73, 106, 10] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 22 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 37 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e23a472869)) (.fork (leaf 0x1d21a433829) (leaf 0x145683504))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xdfdb824c)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x2023c440871)) (leaf 0x16224446889)) (.fork (.fork (leaf 0xc214427811) (leaf 0x110e1a268)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x5602c)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xfadee25c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0xc357f2fc)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12c651278)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3cc71873)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xeb5cf252)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb2d5e2ba)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x138840)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x4207c0e81b)) (.fork (leaf 0x13224444809) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xba14426845) (leaf 0x105e04406)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xd259d338)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x140850)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 13 5 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 24 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ee39c71867)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xdcdb224a)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xb215c2a853)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x2b3))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x10de14426)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2023fc7b8df)) (.fork (leaf 0xf21dc39837) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12d8aa)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xbfd782ee)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x128649276)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1de3ac738af)) (.fork (leaf 0xfe1bc3584f) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xe7dc8250)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1da3ac728e3)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x118e2a26c)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xba1340e80d)) (.fork (leaf 0x2022043f861) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1035ff260)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xced96242)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x136e6627e)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 26 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 38 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d632c5586b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xe2dbe37a)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee35c5b897)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0xae15429813) (leaf 0x11361f26a)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x79072)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12f82e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xc758723e)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x13065927a)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xf61cc29833) (leaf 0x159eac292))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xeedd63aa)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb6d66234)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1398c2)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x620bc1682b)) (.fork (leaf 0x15623c45883) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10960b264)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd5da4346)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13b66f4dc)) (leaf 0x1d639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 28 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(inc h 6 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 36 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 17 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 1 7 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 39 6 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ea394718c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xdbdb024a)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xde19c27847)) (.fork (leaf 0x15e2444788b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x10ce12422)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x108175) (leaf 0x14b866))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xf4de2258)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xbdd742e6)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x126645274)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1da3946686d)) (.fork (leaf 0xe21bc3384f) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xe6dc6250)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ba36c668cb)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x11762726c)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1322240c809)) (.fork (leaf 0x1021fc3d86f) (leaf 0x150870))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1025fd260)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x121892)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x134e6227c)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 12 4 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 19 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 3 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 23 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d239454869)) (.fork (leaf 0xf61bc3584b) (leaf 0x146685508))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x12781e)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3345688d)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xc214426811) (leaf 0x111e1c268)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x6604c)) (.fork (leaf 0x1021e43a859) (leaf 0x14d86a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xfbdf03de)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x11f80e)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x13d84a)) (leaf 0x1be36c698cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021c436869) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xed5d3254)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xb4d62234)) (leaf 0x1b627c4d893)) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x11ee36270)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x14227c1081f)) (.fork (leaf 0x1922a444809) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x10760740c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xd45a1246)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x13a66d4d8)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 27 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 1 3 (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 31 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 24 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 39 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d239c728c9)) (.fork (leaf 0xf21a433849) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x12689c)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c2c857)) (.fork (leaf 0x14224447889) (leaf 0x2bb))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1348b8)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x7)) (.fork (leaf 0xee1cc33837) (leaf 0x14c868))) (.fork (.fork (leaf 0x107145) (leaf 0xf8dea25a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11e80c)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x12a64d276)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1fe3bc738af)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1478de))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe95cb252)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0xb0d5a2b2)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11ae2e26e)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14622c41803) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x131832)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd0d9a244)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x137e6827e)) (leaf 0x2023846f8dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 34 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(prev h 0 2 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 38 6 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da3ac728cd)) (.fork (leaf 0xfa1b43582d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe3dc037e)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ee39c5b8a7)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0xe615429813) (leaf 0x114621440)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x640a813024043084)) (.fork (leaf 0xfe1ec3985b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xa212422809) (leaf 0xff5f725e)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x120810)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x13e8cc)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14a864))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xf0dda256)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xb8d6a236)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x122e3e272)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1622bc1882f)) (.fork (leaf 0x19a2444688b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10a60d264)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xd7da8248)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1418d2)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 14 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 22 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 18 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 2 4 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 32 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 25 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 11 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x147c67c45298a3e33da293c81d1036230a1f5c3eb11611496390873483d322ac0f488a90d3a1a5a291c8b108a60c4228ec8890a39148631b863b1185147e67982b719e914762dd868c8a3718ac4a0862c8a33229c2fd89410bf1081658e8205163d08fe11f88ac846b08d4459423b847622b228bc6e70d7514564588313121e0c3a285c72110710c4e18988b0896b0adc25a4245848a22b2284c47f116d141e16982cd04f901f603e854b116513a616c84e889f3055420644f7848a241411f44f5873e0e6c14044f387ee13c624f847a89df1f4c3eb88c289d71e2c27544ed8f8e1f04461434b86920d2c13e4235846a1dd4275c78f050513a616a827c89cf22ac24f808b03e5139626b88b28943127c250869289c7046408d828089c3128c23d44df8e9e1d4c13f44dd88f6136e1a2834304f907f645581fd11ea07e211ac8b30ee208d43ba44d991460f4c03c80e089af228c1e9807d01c1135619f833d04f9134e18c831f0501133e68a8d2485ff0bfc5c044cb85fe2dfa259c2ff16f912c617f8b7a895f0bfc5bc42bb85762a4a256c2bb152112ae15d8a8e89230aec546448785762a2a15fc2bf150911c615f8a8288df0afc540446d857e29fa235c2bf14f90b061608a6688cf0b04532445b8582298a22bc2c114c111361608a5e88130d1c50243f3868e280a1f8c34714010e261a389fe870b0b1c4f142ef85de274a1c0c2ef13a10bc617889c4869f0bc44e142c3936a0d3c16189a686ff0d3c4d14159913e05621bdc09106f30fa408543779162114c1bac2b306150d6e31a85ab0c010d4e14385450eb214fa15acb93172a0ad445842ff96ea00045bb42e98d361a7434f86a105061d143a488c28593042c0128110858b2014403827e8583296c1448a5c857f29e453d81578b7a16fc455815711690af653488f114d5060e54a8a970306174c45342bb950e0a3454440ef81de28c2005c00b148228c415e800b060e0d1c52082bb13ea281450b800b1486287c51442bd941223b450542bb946227ac47189ec80170d4c15f8347140e0c1c4fc82ff13d20bbc4ec82e9057a0b0416282c90576002c6918d2112d1002e005897685770aec4c242c98592263a162c2c513390b0616089ac857b0af44de42e985d2272a15fc347060e0b1c17782f1143628745048a0b140a27d44fb89eb13ca274c4e2835b05860afc4d289a7134226540b3899286b726d44d7810286a7287c516434f869e26441428992869f0afc4ca434793f60a2c4fe4307858e0bfc4f342c7860e0d1c16382c3057e26dc4dc89b1134a269c4d0899502ca264a1a3c2f1138d0c1e17789d485ff0bfc17882e913910bfe17789d685e326fc00189c085df273414389ce85d30af416389ba857b0b0415e89aa85830b14160899a858b0b24162898c85930b241748d211a3e259a174c00b12e90b2615d8982858f0af416189a8857b0b0415e899885830b14160898a858b0b141638d1f1a3a2592163c00b12e50b1615d898085870af415f8996857b0b0415e898885830b041618d1d1a36258a161c00b12e10b0615d897e857f0af44c382bf0582346468b895e8583002c4b642bf857625ea15ec2bd057e346c68c8960857f002c4b742bd92fa0aee44f89788017226c4b54009801224b400542b9801224ac00542b7801224a400542a18012249c005428f801224840054007801224240054005800a234c003428d800a2344003428b800a233c0034003800a233400340018002232c00142898002232400142878002231c00142858002231400142839142227445f4281913e226c45e427f913a228445d427d9136227c45c427b912e002a13cc7e1001509de3ef800a84d31c64003425d8e2e001a11ac715000d08ce3898006844f1c4400342258e1e001a110c6fb000508762e480068437171c00341f58b8a001a0f8c5c3000d07be2d3800283db159400341b98a7a000a0dac539000506b629b8002835714d400141a98a66000a0d3c5310005068e2978006833714b400341998a52001a0cbc527000d05be292800682db148c003416b8a3a001a0b4c4f90005059e279800282cb13c40014163800e13bc0024161800e13b4002415f800e13a4002415d800e139c00241458006139400041438006138c000413d80061384000413b8006137c00041398006137400041378012136c00541358012136400541338012135c005413180121354005412f8012134c005412b899e0022094c4af0011036e256800881af11c400440d588da0022065c2c9000902ce163800481630b1400240af85860012056c2c1000902ae15f800481530af400240a785760012052c2b90009028e15b800481430a34000409f8516000204ec2850001026e0b68004813305ac002409782d2001204ac165000902060b1800480ff05840024073827a0002038c137000101be059800480db02c4002406b815a0012034c0a900090196053800480c7029400240618146001202fc0a100090176036800080b701a4000405980ca001202bc0630009015602f8004809f0174002402780b60012012c0590009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0xff43f788b48d57314c62886ab18a20f5462946ab8f9222ca2bfc78d0f1215fc27544dd916e127426e454387861aaa29fc2870a8614fa3b2c8ad0dce194a300c8b5093a193a113c001044d16ce14380b7011601d22b4c8a7108216cc300441790ae22d442e8569082d1d3e1438079066e01d20f4c1dd03d10d6e1ad88a689e713cc45b4393872224441c9474b8af2198c1a9405f80d6017c1c7474980c201b41c74685872a23841c746838f6a24e43de448591521a14499868288ff22dc242890508fd14e629c8112816b0a2c05a4483890622da23dc47b116d1be624288b6881b103445a46958d2a22aa348c69111551a0634088a88cff19fc45446938d2622aa347c68f1155001e00386f88c07180c4534745856e223a38dc0050e35133615c84cc81cb039445146bd8d7a22b235cc6b911591d0e3bb88b28e7b1dcc459415982ae0562148c00105211cee3ba88b28e730a3c3f247378e7a22ba2e5c73b115d04fe144813e86e30dc445943f5851e0fd21b9c37311650a3614685ca8e6b0a1c03a40df81be228a074c0e91145038607088a281c7038c45140e781ce228a17ac2f5115d1cce142802885e70bcc45742cb800a0b2a207c40f11691cb620b88b4882b105445a4413882622d20d2c1a5114d06860d088a680cf000c033419d833a229a0fbc1f7115507e60fc88aa83f707ec455430d861a22c217ec2fd115d0bee17d88ae85ef0bdc45745ff8bfe229a38ec601114d1c6639988ae8bf717ec45347178e6a22ba38ac2b911291c4e39c88ae862b0c54458430b861622c2004c00911311afe35f88ac8d7719f445446b790d622da23ec47d116d090612088ac8487090c45644f789ee22b2282c2870a7d134635d88ac88b71adc4564419801213421f8c419083e230201ec8a70ba2211c2ff403b807a00ec4578505114d0bc622d82f1149e291c52288a302410bc61f888a3143e288c1788a09017e282a388c265048d1586618856118651c3e45686b9128a1af20cfc19f114d1bee16e82e304f91bd645a84a5116a055416346ed8f66253c3dc46eb959218f456546cf8f3a1e8c461461d8c3a26ca2fcc5f919d11b1e2fc8ce687e30fc451d45ef8bde277a2e9c5d313dd1b06455809104e607ca354ccc5198e1aa423188b48d63117422788c08d5722cc1e283c9115e1c1c3bc46a9998a2164663432197ce0c845f446a7963a1a8c58f46a598621e446194697915e0bd405582f68d1b191c0ea82830d170014140468996b609c45ac467b96562cb458e8b1f1622241c584466b8d1a22aa17cc2f9115d19a645180e111ce037a32ec6e70d6d194e2ba86b68c9f0acc20b464582aa1052320c8af05fa235c17c462d81a2131c123462991620b3c1f285bc8c4b1e343c488c289e313c445b454b8a96187e45180e911ae03922f5c8ab012212940f945e188b205dc21b45dd8e4a175e280873489f7175c2ee827e84e31bac4568270882322b4126853c847b22b4126823d07e7079c0f2827c870b16ec3154311862222c21a3c5eb0bda09fa183c41111690b1e23085a685830a1427d42bf8bce178413f42bd8eb21d5413f42bb821e238408a40ef873a0e6446040ed97ce0cb45f440d38f6e25443d9400b857a187c15d82bf05de29dc16083f3070a002c1638307068e295c5228a591412287c0768a09148a276c06988a281db278c4fb80ef141229144f580ec81df28144f98a03143228a40778a3c870b0e145098a1f144d0fce50f83f3145228fc0058a588c3f060c55042bd956a2acc30f8aa3057a2a9230fc2ef14e611c4256846783062a7a177c4670c3e0fc451f82ef07e628aa30fca5507e228e45188a53148e23bc52243f185de287c51342f18586283a177c2c3070a2852161c3f10c3e189417782f10c3a0b0a312c5ef13c1187e2e989f08c3b26bc02989b08c2f2d9c0038b688c2b2e840028ba28c232ebc3958bb08c0b31741f58c5e8bfb17f465e884f197517f645785fd1976214465e45fd914e32ec2248cbc8bf333942ce8ce28bef341415c8d06881334340048d0e87e70e1450c84090ba60c1c4fa438587e617dc2f783848bef174c4f945ef93b622a44ee807d1145060e54a8183115a17bc54b41f383e622aa2fac5b10cf917c645585bb0dc21a522e9c9eb012627b2113c2ad05ba0a42112c227044a204a2e4c6831151171e2d886828b8b327c20e8ca08b871dbc45945c18cf622a22dfc0890501120624088b68b7b22c42698281008a1452053c38b014e0e422d3c2b3081916963f987f504fd168e2fe88a68b4322c41f4859f80960c2a2cec8791151166e36486cd1146229c01c80e28b33054c0f945978182031413e4405880e101413e443b887610fc460459391620fac18a45918e861d2c141458f91661dd44a687768b1b134c17b458b8ee222ca2c4cc9f104632822c0c7a10f4e0a0a2bfc641118515de456826b0ad705cc27b4569856622c22b3c41711e61042029c0531161083e58e820f163d00ae01588a28acb1c7413f456399d612a467645618f361e5c141455f90021ffc13f430f861e22c22a6cacf15c9151e3bc88b28a7b08f445642a1999e0a8466843a198620e84619453b85061c043bc453991be043a29bcc0b183914d6634828f18d514a667785288a6709ac087453187ee11ea297c919090514b634b88aa8a5722c422c830e8a3f)) (q (ReplayFast.packedGroup 6 0x3820e3cac9038e2b2a4a0cc31076230ca48fc4a505660e2c48f8396927f22d4183890f082924e66418c94926b23cc2ff49319592191c565492d95e62bea2c0cc310b0230ca495c2e105b609f2494c25f047d249e04280b492432e0c3848b84923331441ec8c52922b094412588c092031a6c480445f88be22d22e5c92f0b9520862d78821102524462d888a68b8f093445382530b8e22a22b3c07d01c1117e158856683eb07d42e4426d84da117c20c490984d6042a480c6a1118523ee6148c3a80ef01dc39a48f997060a6c5c24895809a225247bc5fb032e1c7201ec03d11e724ec2d148f190ae0e12477cc97194d23b63c686050a3e1e5c2338529095915de456824d0aed07a60ee88ab11a224dc0f448e58d3e0a0a471c2e105b60fca470cafb162123762a2850491af15243bd48d389fe0b02468c8ab0b6e1a7434a48cf843a07c434a48cd915e20fc465c7070a771c5c0cc8736846b22cc11a84eb0a9214ea0f4c1dd03d222aa464c8b30e0e21dc2c5470b8ab214120f4c5b703d108ce0688265021507b614182690466204a063c6bb03da1722061c0c3018e09f214dc70b053622ca463c8af088200e417a48c584fe177c16048bf8b5e20bc40948bd8d9222ee2e686c28bc7229c34b81bf0341177e2f185df04fd22e60be827c8bb30f8c05e83c08bab17642ea827e901314041604803901222dc201c403100622d2452c8b30a8a21dc435c8b30e0e21aa450c5af0cfd227e3f587ed04fd227636485db0d852266296893f0d25207e40f88210505225e14b8290912b00b406381750e65224e158829091231ae436181dd0dc622aa447c8b7094611ec446c1e303c209f2442c17302f2116a35ec24d04b21af20e1c40107fe09f20dfc1bf03860a0243ec263049a05cc12345678ace22d243dc7f1116d1fee017818f0e651f462b6850487b30f643e888b28ff31fe43fd827e8f9b1ca43d943d58f9a1f241ea88b28f9b1f344574879987630f41d08c25181a3052435c8b30f8a162a433c8ad0b9a1b2435f4863915a178c2bd845a90a7228c07488dd01c51f3e45a84a502a610323bcc07b01c91dde6408c92896731dc62a84b28eeb30d4622446f88de309a3b9cc11184d1dc66088c228edf2fb4601476b856a2f5a3b3cbc317ad185e5e18bdc8c23185c308468d96462ce2344cb23167d18fe2358b0c8c2b2bdc58645fd95ee2c4a234c46915c9060e0c18ac08bf32aa456045f783062aea257caa9157511be2378779182511be1c4877718090e261c4868917dd0e2615a861517b10ad615a838908de12bc5c542b5856a2f121c4c5f707121dd45a845f789921dcc59d44c9890e1dc4592448788d61dbc587446b88d61dac57c446b88d21d9c573446983b6121c56841db830611ac55e4183889a060c5554029801e0034142804b0a0e00a203ac287018201e40ed8074885718fc0e6868c85731b4c15c87cf10a621d444a429f88d20a7a1bfc4c908550856264821485870b0c51a837f0bfa2932226c2c3089a17dc51b42a1854217e23cdc2a10f351e363c6879a90c33274656485d993632b242ccc9d195520de64d8caa903b31f4646481b98fa322a40ccc4d0ba5205e6178c40901b30b46204807985e30fa402cc2d187d20066058c1e8ffb2f8c5fc47ef97ca2fe23f2cbe517f51f8e2588bce85ff2d1417f47e1968e0bfa3efcb1b165d1ebe58c8b2e8f532c6c59847a595da2c0a3d1caef1609002e0058adc8f3f002c56d42c38f3e0b0c508479f941a2892204ccfd081112b667d840888e333f4680446799f63402177c2ef15890e061778ac280170bbc0058ac685e30e0455642ef8f3e119c256847105e20bbc53a479f87022ac23cec381155d102667f84088a3f33c428f45f999c217e23cdccdf0bf11b1e66e86c68f2f336c36342a199720a823c6ccb70541187665a861c8c0b32cc30e45ef996217ba2e9cc5b0ba5132e62c84ca8a6b315c29a860518c514d629a8c6e8ef330043bbcbeb0d132f5430ac2b5178112c65c884b089572e3c2554491971a1242308cb8908dd0ad625786110c2a2e1c15a8b968c2b18545d246118c222eca17fcb5705fd11b65aa846c88af2d4c22b4617969e0e22257c775095e185c5a6868916b9185e30b8b6a8eeb2cdc3b9cb210ee32c2c3b7caf50ed72b8c3b3cacd090f2ae4235c183154d1136525837e830717f40c1848708d629b4524844c8307060c54c45fd946617de5068a20869f26841a744cf933e0d3a204c4cf081217dc68544098812344a267c4cf0bfa17dc68445fd88123442150c2a1199a17f466142a18542335a30ec61d199617f4660461d854233522f7c5ef199217f465f45ef8542334a2e9c5d30c0a319a2e9c53518e5132e265860518c9132e29a8c70896712cc3028c60896714d463644b1896212cc15a8b9e896718545d644b18c222eea255c4ab09620ad45ce44b18c2a2eaa255c6111771124624884ab056a2e6a255c615175112463088bb688df11bc24882b51731124630a8ba688df18445da42ff85fe11bc3448b6488df185c5b9446d899611b43448b6288db185c5b844578966115c3448b6088af185c5b7438989620e243448b5e8713185c5b64381870212ac1788a7108dd0e060c18a9c86ff0dfc248846d08ae29ba1bfc18315350d3e1c485d30bde0e041a7837f0c3916d62da88a887fb) (q (ReplayFast.packedGroup 6 0x4524e1cc370a6b270c62385348eeb132c4e08c87135a270c29a8775188d28be336845a945b209c650453380a214ca4a7c639129d19b6337866d04fd26b663f8c83193221843c6851f131a14a43cb89ad0c0921c643887148eeb30dc3b9833518190cae5f3832b17d10ca65f48be7065222c2195c32b116112ce3ba84b294571d6c19a88b294531c9c1a345658e46159248dc8b708fa246c2414a278af615e42af493d8d2624f43484a25942609fc39387b2944705ec0bf827c875b0eb44514947928e1702058c0b1050128864558b070d4e28765888b26889b228c50f844c8a2f325c28b4a1b8f8a22ba50cc20f040a2302493c4e3124d02a620680a90829285e454869d0d01285642a885b0c49147628e88aa94271d743b0827e94231d842ad8504941f0cf4506c297059a258207fc8a3017603fc4294a018326003416c802f1401281e01782f4940b047408f83f109c5280e2ba8a028cf72cb433d8b07162108ee12188e90475280e3af87d90dd924364588311121a0c3a286c7570a19280613e85970e6527fe21188c093fb22ac252859893f703344fc446988d222b2485cb1d0d5a2c7a0d0c8a7049a068217cc8af05f2242c17b41d380aa015c06f41cf839e074c46049f9811a1cd24fbc0b7017209f24fac3cf118127ce6248c97099627c64e08c8693df0acc342484b8d96212c38a49ed82a624fa411c425104622d2473c57b0af209fa086c10b11ce04324f1c8ad0af6278a384c5b510250e3e1c8890d071d0a6e14d8709115d0c9e05583270501278e09e813913c622b24f5c0510a5527a6022853880fb01f445149e78e92000c14049d793ae22b24f2c0450501278e36485d50d7127762c987b893ab000c1d582808b1b22bc168858c91bf0544206457d8afa27544ee41f7915607ec46f81f693c3011408749df915e0f4c46349dd914600d41e980e693b722b433286c90e1d276613886e113b222aa4e9c9d31159276604881f293af1b8443149d58236228a4e9c6e110cd1b3636486cd034105f60a3817d027d1c2e0878061021509764578707107e1cdc466825d0505197e2b7870a83bf197c0ef88aa93a304640438110939f038403480e292e322dc0ee84e083ab0cc406483e112e107365648acb039a075414049cd87d202441c54095833e02540d049cb915e0a6417e498f82ae16ec1834921823a047c460491986660ac444b48ed81960a0240cc8a70b6221042fd45f78dce22f2226c44d12e50ee61ea83eb07721ef228bcca70c0a1e5a234c5750a2d0d3e4908ab711460d3c50f85f70a9a25fc23446a98d5223b2355c6ab103112ce4c786ab096517be35485ee8a6b1aac29a479d92421e72308c8f90c210ad649088f912320ad45ee449191f21242264c9211232132459f44ab91f212aa3f1c8f90fc50e06490838085e324841784183923224840c142ef92420bba3b5c919124223e43b5463f9242246431f44879242246424343899232248447c83891805272648c89210bed271e48c892109922ce24e2c921123211a20edc9211232076a226c92112321132161c92112320b0a235c921123211ac58947a580161e923d1c00b0f4511be49088f9123211ba3c6c6a90f190a8635482a08f371aa43cd461d8d521872302c6a90c0920764c7881c9037263c40d44cb8d56132a2e9c6ab189e174a4e1c98f18f127064c78c7a937f054c09f49bd85620e2a4ddc187031609f232ec65d115926e60c8819304f926de33d8af115f51ab635786ad050526d61f587d911620acc1c549b3914e09340c0819e91ab1b9c2f286c2875b039c46a80e4874b0e941d688c0936322bc18f803505f501f603e88a8935f22b40bd8410935b329c6548589192232524d5cc9f0e9232824d4c8ad04ca02ec12049a7993e3284413882b09dd269648c892103b61bac2a649a385ee268618d831d1181267e26982a9062914363e287b48583143427e82c0933b2f4c4588bf517ee266e1908bdb177a2f1a4ccc51f0f2e14a44c649978d1e251c3354995898e116a32fc65f1151264e41184271169262e1f5830a8f3f1b24454400b92421e7c4c98ab71322262c00549938702002a4c8c1c71545263e4018c74924329a42da8a6a8d531aa44584919869e228a47cc8f9124222ba355c8a30d562464457498d9a0610224c5c2f105dd26262b785570a09261e05d817f12cd26160c0898388a610da4c0c5730a2620224bfc6eb154925f645a82b308a610324bdc253099e1aea417c8b30a921e9c2e14041808200ac39942c7858e22d23a4c82f105a0a0a232c46508aa20e21e6c3cd07ae23022bbc8ad017615da02fc05f0e9203a24bcc27f057e25d24bbc3eb0fb20e524bac5730a260b021cdc2ab07361a124b9ca4702422912134c8af0e061cdc134881292e30f0c1e0496f8352059c13f496d8ade15cc13f403d914e18e42e8803c92cf012c4b3496b86d20d94072496986ce0dbc0724967805a1cca4b2c3d507861eea4b1c455086d2286454869d11411466453884d0b6214624b0c2af0521020e018873280ef020c03b45cb8b961cda192c3250501257e45386350b560d6c4978602929f18d4141493b91521a7c2a48680922322a4368869b09091a06454867f12761a02161ca1f0585133e126891111510d3e267803b069d25365f88945978e2f6a4a1cc9f105e3282027c0e5009e) (ReplayFast.packedGroup 6 0xce619c876e856b26dc50488510569132650489b70991200619c88008a6f0ce429b41839412060a3b5ca09136e1daa31fca09136e18fa243ca09136e121a4e4ca091391271e50489b7138d271650489b71389076e50481da85872824161454d936e1532235c9b7141211aa3d2c9b70f49002e4db800b15da2c12237c339136e2824428846e8a3f158c28f45298ac614a2554c339180d2a9e4db8aea954326dc5744a9f8672302201fc03f0e65240e45b86f9120611f2472c69d11c900c60188028918f22bc1e288c6871326dc19c8a0917a60e224ccc5630f36266254ec6ad05161d2247cc56318fe1dcc61e8a4113e223e44d6470992ae1c2254dc6150d131a2422b4a9980e2067a065c0cb01360a0254bc6e30cae2272036c06d00ae02c254ac3e708312a4e28182829523026404b81a4828f1c1c46f4141828e050409f45638ac62a4445a8ceb111633b22b1c56311552a4667584a719d91e8e4db8aeb0f452a3e58b867a93d727ac45841f5843a07d2106c6a3041a22aa4dbcadf03be2b820dcc8ab16122c544db41ab837206ac39e43d987b222ba546c2ad04f92a264f88c96940f13b42a348b987a6281a339c8a90ce62a220c2c1851171023e346861080eb023c19b807484132c741048b1e95170834544caf1163e2bec50e4a87914601ec1e983ac950b09940c0824d017613141234a83941228c44b981da8d83128c3604a0b889a282650480bf141515c657e8b1114d9077e0ef857111590af63e282bd0d05236e04888da8e4b132c5ef471f8e3e1c9413f4a81811e0e2a53fc35507292636330866304fd254645985c312a21cf246fc8b30f8a151a267c723099d0cbe45a81c30566237a092c125065e0fd2019c8a3023600ca363c2b3094a27321c9c39f010e0e4a2f7c091122d0cae22b8b2716790a8619c8bf3180e305443c8c25148227c464b8ca70c0a0a8428f898d0a521b1c2f78ca3192a320c29a8c37187230c43b883af0655245e1c58917071929f627a839b0722021c140481d8c2e207222bc85108ad1846428861088db214423647e190a21f8217fc85105fd1dae428876a871321441c4484f91660a0427a829906e507664fe81d9115511264278449115d29ee2f286e70c5d0a8e151829094f322d4159860101021032266c48b099900ce451803310a501961ca8065071529de5f0899c94eb01444844a73982a30ac40b86ab106e1e3428f898d0a521e5c3028ca7192e27c45208c3b10f229c63528c20925b2cac33d86a7125929be02882ba8d5b208c4c982808cdb1ab445445b991561b84336827f0b7214b232acac90caa2b2a536cb2915e21852535c4431025279e4c989e68887110c42788ae925f195c4e940ed97ce2fa407683248c07180c497871c844b13ac14187490e0a089438d4a698cca17da4f3c82313cd299e455826503f201fc0f94a6581021cb21c2c5130709236e13281f28aa30214088453f8aa214fa188c8b1062a236c1884a638d8a1b6435f4a6197ce16445f446358b561a7431a828c94bf22c42308051061513e645a846109f111262248841114d297604883e30715296e3f888b694b305fc014497b849a229c43b897a90a32d2c0f68b4885df214417788ff157d0bbe1778ad691ff2b2456588ff156d0ce65ff8bfd06721d6c4594a578b621c1c0f7c955102506d60da81ef04fd0a96152829089f322d424f84f894ab06144b3466791460f4c01c86688ae3199c454456d8ada15c413f49c1916201441f2830a838307140e088c0860f004c00788b50386127c0a98306920f2a942fc88a715a62b540e38ab7095d1cee45987c90e7523e629a8c3718721a9461087708b5b229c31a85ad0e3923ae19c875711650e163778384903b2fc419088b0848722b429e88eb04851f7e371845a880722d424e8403058d1ea63ef87a9163a2c7c58a8b09120e2c1a40dc1dd1351174e2e9881c8923174c40d445788ae12421c0c38115ad21461778ad8903b270440e44b193823222255c4ab11f212c45e846d589562f32265c4ab1795118e62584ca84b3096442b88b484b3118c45841ed83da096445141ed914e1b5445441a39152229c2d88851018e1c742e481a3043607b2474c01511d126060a285a4924f0084493465f9146046c4fb80e683d3077c0f445cf8e9a151432f417d828205f2267c5cf1301094e1268253099e1c724b3c0b912cd290e42b88b511620acc231840c941f093412984cf0bf51f4633185450fa11fee16c87fa8bbb17744574645916a127c322448d8b3a12324ffc2dd148524661ff8a0e87f30b541fc891891371d8432f454f993e32842e289fe847708ec45645418cb615042a78504853b0a6c44d829c8bf31e742fc47798ef2228a51dc65b147507f60fe88aa932f265c4554a538e521c9c13f4a5190de1ada527c8810d6d1cd61fc83fb04f903360668734949b1c1c43b877a94970fdc45a4a498e0e22ba521c3f912c1290662484ca947f01343994a3d914600bc07348e9838625820fec26503f921d643a871481bf039c47480de928f22a44a386ba92f722a436a85b1128e25ea51dc545142128e61f283c0946f0334067827c817f02fc45146ab8d56206a51ac04b09b528ce45686e10e521794517432b8ede0ca6194832b11811dd60ed89c50a9a071c55b411598fe305c6158c3b18921dd2088c11111b6)))) (q (q (ReplayFast.packedGroup 6 0x179439d89cb16122f4c39587290e4e2c445ef8205131a2fd45938765153e2cf4518880108ae02444b983e9129a245c3ba8aa9181a185460d8c150d1a30a4308881710f22ad452085d30fe2336447c411181a22b9c45880d1165e0acc457840b094a22a4453887b114604441f48b05048a2cb43634111915e0e941e7811088170344455840b1152096439d440b914e22a459780d108f222c41d2c8a304b22b9c457803910f6127412680bb0566113c22e83db0bca0f3c4e5872b11de1d2c0498a59071a0e2c26d840b03ca05ec0a0824704be27d41d28b2288f322a445580d108f2096439dc6570bca1b843fa845b0cb7272c28bc57914a511e60688ae701a2229c1e788a911562cbc06888a3114e044445743cf8bca09644e588ef11621cac2bc8aea8223179411c8231045208dc095825910f6272c47788b1093a12ec39582870fa21d2c159844f13a2024c4c38111071a070c428892102822c8a1d7c5e5155d0aae1078b2680b301641ca42a180da138c155868481a3034452d40f385662362068c8a7165e03cc4588341093a22b415980d1075e0a845878b1311450a864518b130542238c44983f2854322b426387a081e703cc59788a904b20a84458424583ba024413286c700620f3a079c8af114e228c01c88ad049a03cc0ee8b2f1162099405d86c7048a29640bd84da884f15340028a8b03990f3e4fe84da81e7096407988a9165e22c4150c83f0a16179c48e85a481e722c44578b2f093a22b445382b301e605ec0bf8851026d03ce59788af114e228c07982b3093a2cc409bc3e9160903ce45788a7114600e41ed88ad049a200c55282f105de1e8c5538af115fe1ea459a82ff115222ac3538b07162a2cac5a0846d09562efc26583210fde2cbc230845d0566310c3f38c91093a308465780f3115a241445383db049a2cbc457832108ba113c1598c430fce324424e88a9184232bc3958bd317be2fd454f880118fe21dc47782870a8a196c45083e9006202ec42884f70282097c4d689f5100a04dc355854f106e145c1ca8065164503ce226890715422bec5108b3d08ae2f1c53b8a9f10022ce451883e9017625cc59b834f09ee303430a825f18321a3463f8c290c2221dc40b881d0c2e1aac554842710f23364520847913e20e2c5e98c9701e61d9c430854b01c60f3c39d854f05412ce612c89890d060f5417a84490b4a179c41c4b23875216f2477c7290b491e8659189af11dd0f6e457803907b6111c17a47018e021e8446f48ef925623ba59bc3350cce0d8c342491d8a8a1f1424e88a5149a0cd448e89ee966322b405d803914b221440f289ae8063033c01847df84d6091a2b6c6570ada1f7a3e8c5570fa1083e3538b08840b081410789f491df05ec0bf88ef14452cbe3f388b4964b2c245938a6d164a242a329c6e30ca512c62588c96958b0f841678ac4965b0d0c5114ab5977e22bc4588bd306422ad2477c4db11dd2c96498854c903b2efc40e88ae964722b4064841096432f6c57a4b1b817e032422d4b19817e08e422d4ae787c615e42bd85a487c71f1439087b4875f0f8c57343a7986230cc1d383af11812c4e1708986961f0f8c2054b0d968211b2569cc9f0d5a3282205c49d08162c140e14a338e4e1ec451949bd889a12ba058c49d04fa136c4de405980ca0164058430195a62a8217ac30105e9272e4ab8838934b0c644e548518a0e2be2213cc7f184230a440b86ab182a21e46128a4118fe26944f88c9f1942250c4288427161726b44e14b05868a2b9a1d8c08707620e32581c42b15952a061a28a80931315144c44af989b62bde474827c95eb2fc4554430186020bca577c4af0a9914a6031806f071d145e610833508f2303466c8c190f1a30a428f8c3b08e2290420489f10a2e14a2576c03b00721c5a4fac8af134227d2575c3eb06061ee41ea82fc93eb27d417e49898cb62622574cc3118660eac1d783a7039d0b2e18c82ca95cf02341c54ae58a9a2bf2571c54d0c2916fe27a85be95c32f245ed4adf984a2b765f88aa918292b6e45882a706320c4a2dfc39507220a9c2df4ad9967a115a56bc28109a60b2a568c54d15fa2c42476c39500ca23b2567c2ad07152b360488a6685fb0bf445748ef855a0a4246cc06509a50bf617e88d905f51aa647786a895732ae422988b08ff7327c54e8ca08093012405c87fa844f089c13e4ac7805e00a2562c341078a03241e04ac381220432560c27108b52af63e287210f7d1dae2b683888cbb09fc2acc5590fa10e26373865d1292134219cc76b07120ce455dc32117792ae63f388b4956b1d9c19c47158da61c5232cc6590cb609fa2fac8a910ee17d2559cb1d041a2c7a558c6e90011236e46d88aa8b5b229c2e888410b5913861a084e08b871c1c2e14aaf8dc21b0a556c8ad0bb61ae24a3c8a910ee16c44a34aab8512294a539c1df03ba1ae24dbcab7136d25365e988b1115e2efc190894c941322dc24e889313ab0fcc23d49b7939226da1d5c941050230c41d58c32936f15344bf87748fbb1f7400449ad986230cc4a089d50b0124a637f858a807f2c74593402b805600fa3cbc76b0671092645682491251089e26d82268ac71e5c29442a18ac60a82226ca09089926962b18a728eeb26dc5048774822b158c08a48518ac626b21a7ca09136e0d3a3b7c9b714122692354c5630d51) (ReplayFast.packedGroup 6 0x2c043d488a915e219ec3ee8afb11562c240dc8a31162208143f18973024e1ff43ba846d0c2a132c3448bdf178e26745ed880115ea25e440380b7115622bc12681dd017600c438889e902f6214205bcb33011e2ad460b8c2b187629042e98803089202dc05c811503c2214208acc430d4a22ac66c811509e1112660b8c2b089e11741ed8cd911f20454606844912051f7612c85e513961c9c394898d0b9e1692121c8b1115a228c12181e7115e234c45380691661090e46988a7114622a4456824d01a201a440187dd115a093412c88a1115a0934457872b11de0a1c51d80bf048600c44d78a2309b62582450c9cb0bd2090a3eec8ab13511ee6472867e8863127423d4069886201a23bbcc7f0eed1dae2ef83888e87024c34c4477808a019a224c8a306ce0dbc24489210759109e6158c3a85eb21fc3a241d1910e1f72081cac903a22b2a034c10300d2179412c883f0a1508ce0f1842684431f1446f817f92661d0a081c0690bca22a445388a300d2040c45888af078a131c01c8259059e05fc17a82fd08920c1441c82210fea1dac05e8a3311561ec43948a53131a1d2c095c0930465040e45888d31142229c45188a900d204ac11c80bf071202dc05c88ab093e22bc12c89cb0e561ca43938aeb131a2c64138810302a62142081c7b9020607cc23b81e115ed1ee6086809310a21d2c555412b914e228c1ed88d3089e2284455849f115222bc034825901a204ac4e5872b0e52243c45788a3115201a406887c90b4a15143a585790f71243e17e87e706060c1418c85a51006156429c84e312420534210893e8f731ee43be858e9143034403488a904b219ea3f7c7d90aea1ee233dc9cb0fea23bc39388e71475109e455827309cd0ede58488ab164a109c536417f915e0b3c18183b705f901a603488b082232c0c5644069915a131c12c88a702220f8c05f867b115222b4263811100d2034412c817e8cf722ac132867a82ff1f1439083e3119a21dc41f870713961fd43f9871702fe25bc45084eb149901a64568111114e234c12c890f025622a426387210062200c1f180bf097624144e587f50fe6179c2f4827f1146229401c824d00d20504183467b8e4222b44e585e909ee09344514111822222a2317ca2309ed107e64f89e71941044645788ad0c5e234c12c88a7114609340188981177e2cd455282f105de002c4698461156e2afc4568905098e044451882c3095e12a458087a90a3e229c451824d12e622bc190862f1006243c62184bb01a21a940958989069e05ec57e84f7028231fc58b867b04ca2c345838a2109962b643f78bc714ee20040348c0d1116201c35588af0642107a4c4c8d3115e22b44538031131222bc477828710a1262646982591396179c4578851050e16924c0c8ab04ca13dc2f4817b13961ca44f48850883f2f4c59088d308c20d3c3538c43195e303460a8c2b0fe2336447c8ab5011e2bc430a40698072214c333803300d228141b18ad6860f246426c827c822318bc45684bb098e1f9c469844f121e117406888af114e1f64451824d0072260445589c7060e0a240bd84f71522262412d872b0e4e27d438d841f0f9226c408849c791a6200c45684c70c5e229c06888a3049a2604455826509ee22bc01887d9138e262439489e91446136c4b049e9850e16924e3c8af0e56141c06982870ae616924c4c2591396034c2f3856f0b49260645788a7114600e433788ef167118be45688a301750a362d7828c8a231444317434986922582197c013001e0cba3f0c011001e2802255c7e109550bfe17f84aa8fc71f843f1451f85fe1f8a238c51f08e1119e28f846690032a7c4004979953e306a445ca9f18310e061c08aa685df0bbc553446d968611b2254cad51541129e25388b5111612a4455456d8ada22b23b5c76b1159253652989789123077c44847018e0222ca329c65311590e261c488ac8d831b0445548b9917222ba497c1dd1509249e2ba8a689037206c45648e9827a260240bc01111d11c3600f89268cdf1d644c443fb81722b1a0dac92f115905f61fd817c819701bc065417f82d206d2018c17f0061184640b86108467042c1198ac08ab71794386451d915619bc2ad86e10a39247608d89e891a71f9c45a450f8a1e234a483c1ed049a1ae246ec9c70c2123665998ad891271b84441c6570d8507ee0f9806303f5207e4418ab08e1b1b8432b845a85570aac2b844c989d6207c386828288af132422b462d83ba099431641279416241c5508aa5114e15c459387751432291c0938a4490f71f6455e46a9906e1aa243cc54d0bf9163e3e483d30b1d2076511823c902f2bc44e347d18f8a1c843de471b8fb225b43dc470d8e1a1c1438d47a38076017a3d0c03309e9113622689ca8e77241c550468d97e62aa223cc8a90b5e204c10e867e889b17b42d240d181a21fc445b43cf914600e42cd83ce881709c435f43cf81c6093435f4111939e0a02061c0bf1636030c46e827102a604421d2c5b50cfd044604981e103e503464548b2f01a204444588341093a096415983e10716179404989cb0e9623ba122c4c7158904460688ae7116222a45df811116662a9417882ef154e2bc457f8b2f01a211344838aa115f62a3c5a0846d09961e8c3d482ff0fc622bc50f88a3081612946218c21114e096465782b3089e117419083db0fde)) (q (ReplayFast.packedGroup 6 0x265e45685e50ec9149e461852710561802467c07b07591c3637d88ce829305244c441138232044a105c70d0406082c460495f91561b8c4cb46e98db21ba431248dd8c4a281a0fac0c703ea0a0a46bc9e9116d22960f686c90cce229a106c20d0e19221e25189cc90e3244c1864525915e1c1c457883f0a491cfe4ad850a85d322dc24e81c308fd0b5e16b873f05d121be45183d3139d15ae456824d0ad51fe64dd8a3e8fbb2bec0dc8b17125918be456824d0c5d0d361a68a7e8d7307b40ef82190d711dde451891510a502d61cf8087023202d23a0c2b300c9178e45388a3115e00e44e785e28dfb282c3ce8abf06022bf423582ab115119c630289988c8b229c2e6895e8b970f0c224420f890e083a286cb0911b90f26518897313910af6459875911490ae61e488a2839b073437588a684f71f1c438427988822612134c8e904fd086e3bb8ca48217200c45482690c8a086c16888a905be22bc451872b0f8a0af4341893711561ed436482b904d2221c05f86570a1a1bf42e585db04f224dc455865700a20fac08580930b761b843ee866b04f60b5a322c8b70eae19c215ec21b05be0b4445788a911461b2416e82e30eb61d5c3aa87590baa0af410d87590eaa175445486c90cae143444942bd915624dc4478575098a134446b813b057914361f4857500a215e405f85d511ce042c14487f884d3086c16f82d1115e1cac13486450a190dde24e82b3026e1bea134c269116d0b5e480874105d109a6454821b05ba0b4445782df0f8a1cac4fc87b5017e228c44383eb0d060ddc45586c90b6221dc426886f04d20b5a4fcc8b5043611643a6832f093a0acc37d8136910715d444149f5915e213438847f9811a1bea322c57b0af21fe21bbc8b500a211640aa8539123a09cc322849f015204640868377050127a624f850892ab0aa43964377811606244f4432d87d20dda087c10f12aa138a192c32d064925564aa89ea93d3026404081bc821724240854955814a0c2a399c0b90e65086e10d87f1116d086e2ed8803108227a402888a90436195c45582731142228a10dc8a910ee16c436484590bea031c2a289f90436178426289e30b49086e47b821b05061c14409895513e927e645486c90bea151445787070f8a17724fac8a910ee031c47b87490c0127a640189e891071b8c44149e9915215d454b88ab0fce1bd24e3c575152d232e18c88ca935f14dc40249a988720c74320499d87d60f94069434b878a0d2c224498982ee261e0df81bc919f295413e421d843a0c0c46749818e9a197238ec6c90b621c72465c2a70629102e205827e910f1cac1688a1b0f7917fe31c85fe90df232c457480990ee2022242c2a90501086e45485ab0e3a086c2424809909a295a338c8b70cca21bc4434423916e19c4527430f808e0c3a20ec423083a23022ebc8b70cca29422c1c53515be30da205c8af0e46175a085c40b02150d4e3a683528a5314a414042bd8aca034c15e8583101125be14084d3008e0c5a4b0c5791475257631e81bc8cbb1f642ba86ec82ff08d4275817e831f137c32e4189831e06222e5c5cb115d07ce455827303e5252e45a849d14f124de0288273114124ce36b86be8d231a3c348894b1155243e5168c9e913f15ec2bc889e8bbb17742d242c1858209fa47cc8b5093a25f246fc38707060c2a24dc49b152907ce455849f02aa07ca46bc6c9131a1ae23ddc7c50aca1eea469cafb143a2b622f0c4410bc123462fc86eb06010cbe45a849d065d154608c8550918f028c055831091430fa45614899863e24320c4c18904f90f061f083c084872bc457d82431151221e4ae86b68fbf2c9c23647dd913222aa3d8cbf510011c7e04786a711511c5e454863f0d4e023a388ca490e2d1bc647789ca8d131b840f686be8cf703b41458a608aa71274018813710a1016e02d80e086932bec51040098fae221c378800885b70b6c1a444718aa614b2204c471081116ce39088388ab315d443d4113810e044a08ac3f3022912b60ef866508f511f62ce886f1205115e45586e10cae05a2107c689041e115a233c46d0955118e61b8462822b02ec08a4449817a28e2218c6d517bd078e0f185b287b7095c2664169915616dc34e8168876f136c4fc4227880a089a1a9c78f11ad0c1610d8282860724dc2964069957201a217ec3f3049a091a16bc65711ca1212121c5fd055508fe0f084f2847b078c2794205915e0b5c46341e988ce12b20d4c4a3150100fe1db803e82d314b449b88d08257248c23e4127806224641f94115849a05cc3ef40d1858612ba061cbf5111502de1a0843080d301a405b82590bca1c844e54069914e01a406888d3114602dc4588259018622b406481150822238c4018349047a261a08ac5e91396200c3fa872b0e3e22c414383491445030e383883f15ce0f8c3e28721115a02fc4e58aed049a17a40b48411047e169445881e504e206a445481e9119229343c7825d00620c1a05bc8b1115e228c05b83c50486229c068825911a60b3c17e85e506060c144e588030fe61fd41a480c30486179412c80d10cf622a2061c8a91156127c3d8872914a626342ac8353018604aa05bc8b10fe2310c1218aa5143e282c2fc88a7114622bc5df80d10d4a09644698caf00d20bc4177800b07b61174230844f06422adc2f284af139612a4395872917a6) (q (ReplayFast.packedGroup 6 0x236400b8857154a077c45882af0622282c18c873b1146287c45c8973007202cc3b78231043208bc518834b0c022a4427180e307aa0b9c148855314561fba07dc8b1005a096455288a703be236442d8855002a005c1578a0b0e76228c50f88b912e602cc3ba823103ba08641178a31115215d446a86cb044622cc19d88b107d2088c45988a30e42179418580fb020e214c058803b12ea16e2111c5750e4222c42ac899d0162041c18540b3954a229c4518a1f12e6282c3ba86070ca628c2016c02d009622c2016c25910062a9445381df1146287c01680b912e6282c399873b0e5622e452c87750dc22054518860711620b8442d88550aea2b1c448890703ba088c45486cb093a0acc3008a4307d2252c18681570166138c42981170c3322cc04980d30a5a1f5448045b98aea157432e8a9f0eba1d843e189010b71181e30c8607156e2b2c5774ad5904a22ca566c119010e045a563c5e50ec929e64558b0903ba2bc459988d2807f00fc56c4a59915a2cd453c8ad891b302b4505873a815b0fcc52c88d88147028c056839494b322341a448bb957e0c020f5c8ab161207ac45d4a1d961a11b453c8b3291772c7450e48b991522bc41218ad914b2077459945d9959a22aa1dec3bd0bb11f2637088ba8e7b22bc16c88b88a8f22cc2a387c90e791d6e4ad84028d071d6c1a0868284b7096c13388c089c322dc261888d09c12b16459874d0a8d0cbe45a8461065d1a3e377855d0d1d2b0e1548312954f2c545954829936e23b2412c8b7093a0cd423f46f7904a20a446146df8dbe1bdc4614635916e0cd417445b78b6e18d2408c8ad114602ea3dcc8a90e0620443dc4391916e0774553406380c601bc1c8431391620c4c186825915552b0645180ba9563014c1894aaf8dae1b0a1efc72b144104961ef812491b722ac25188da95571cac16889ca8a6314c445b4aa9916e12742974897855a225a391c72312e9297e05d88a28d3322c41578a5e85070a0c47285550d312a9e45b849f0a5d267e3f5827e861f22c42698461061e267a17dc31905f52a864588bd301da1ff254fc7b712a61ed2531c721107e256a502caf1041d242e3f888b68f2b1e54619468b84121a2c48547f9908e1fe2357c3f714c5146645386c90a31106e502841b08422482215cacb15922c7458f8ab30d5e10aa54dc7e712951b062d885ca829f22ac0a786c0952b023c540cab315010bee14c82fa952700844674a8b916a114c1fb8600950f0cd427a8396950b1b9c13886e106f622aa517c6e1145d21a6010802311620b4426982a908a60c42298c49d0a611a3e29688690d1d27d628089f495031a9c48588ab000608241404a7f914e2a4c49a47f98e4229fa062c0c5005e1fe253fc5db12b5126e3ff84fb0abe1ca44ad41358982126a099c13502661ac424d4a7983ba0d264548af1069129de0ef866509e129b64518119150d24d645385d1129e24d2534c74d0fa1298e2208a6294cb129c440852e94c70b444c14a5991562c1c3538a9a94af055c46d439b893a0cd41cd4a558786233a021c043057521962ce88650df1294645b83f30255293e0ab852c946722bc22080390d2d288645883e90566297a39ec73d00fa0382073c8a301ca039c01d8a0e933f267c14042539082094a208c8ad144610424e6c10b0bc2229a29ac535074230da4e2c27104d60cfa095c8b7025612022eac2b307d20e5a2e5c8a70baa17ea19dc33b0b9526fe13980510379233e45184e3119e0a024d4c8b505661f3a151ca0b05451dbe3b78775114d255e159838c91fb09fc28988c487030e0456482ef05e22a9455188fd1595237646e88b2841f083c454434b859e0d2a0bfc17f11651a2634488ac8dfb271437e47f980221fe20fbc8b5115605340fb809b127d21ee4e289cc8bbb255c2ee421d8e9a21ea0f8c1f10439232e46588b0865b0cb4458485f85a226a22f0c2d10bc10f6e1eb83da847b08f445b423f847e22da05bc0b7116d207e42f881e8ab7156c4564147828e22ca49ec40103c226fa297c8b70a5e11ea34ac93d11550cfe51988ac81830cfc51040b580f602d203bc34503ce030403b430391560c0c34a489585c22252524c2e314a9074637981d085b70ffc16d48d191a21cea523c01d00320732522c023003e07321c6c4a5071928fe01d80e084430884459488f94c622b21dec88f077e0ef43fb87f1116e128c23d81e1125622c2447c3bd002a0efc00687f10fee223a4dbc315004e0c2a434c1df094e21a423d40f3916203cc1598314854726dc4fe429385260a8a0fac8f703e923d645a872d11ea104a51dc177114d270645882df08b227023bcc3e500a21c2a152c1190ef10a5614a82a493ff0a5c4ff4a3988820be22acc74d0ab1286650c88b4840f138c1038920946713444a4845a92b7256c41c49fb80f227ea516c8b108c201444388a5e92b304842ca4423916e1d7c4ac8422944301e40f14a1b916a070c50cc2a909f1281e00b801109b6128c1c54a0186021bac39d49fd956e229c55186eb15dd27b6532840c8f3330cc61886d10da61e563ca87991185255645a849f13d9231e2718a0512a9190645788b1118e0c6432049f985260a924f4c8a3006a046c07142ab855622a24e6c6fd15b11e7e61c85348d7701f43cf86ba809f013c27a49bb91460f4c017866893330a0426982a90621) (ReplayFast.packedGroup 6 0x1ea43f187dd1416234208cc8ab160e1a9c55340eb823201ec07541c79566291c32a868a829f22c4104850d154a07ac1d38aa3154a13bc45b8aa51546053c55281c7058628c44e388a8838f1e7450086091151053e0a78a0b0f39053e15181c706022b0450f86030aea0b341f982cf0e56093401c814f153e0f5407180f703e60e2a0f5c64709f22c0430c87e3151e0c243ee8afd160e2bcc4e381ea8c8f19241778a0b0f39143659a851f0b0e002c3d48af115fd08265528a0b0f3a0bbc005850d04120a8c58087a90fc606e43ee8a8f15e62bf432b8aa50d920ebc2ba81d68c87002c3d48af115fd13e6177879d058628c44e388a889df13bc27c88ab0c8622a227cc4f914161e7227cc2a3038e13e41808a1f0c05190e505879d0546249c49b44ef8c8e13bc27c8a310c8628c4161879d05de0c2449b8b068c870b0c3f1879d0c85191e3238649960218640dc87e28c8f0bbc505879c8c870bbc30cc00b16021ea227cc9c7115113be55b838100162c043d487e303721f745478af315fa271c0eb42098a1a282c3ce82ef154a13bc454850d09f20822277c8ab160e13bc3f183091402182445444f991622a94493893684131434505879d05de22dc10488ab160e13bc3f183090f3a2a94500860911510c265808b15125908262868aa50bb62a8c0b988b114161e74177800b04c622a457886c915fe1ea43f187dd140218245848b1516562acc30c857511aa19843318a5310061f9c42088b509f228642328155041206fc18481bc8c3328043ce8a3112e6287c0c146098d92195c1d78a1f0aea180e518897303051436505879d05de002c59a851f0f522bc457f43338666225a0a7c3d7029e136a1d3ca0b0f3a0bbc005850d14160b4c1d38b330061143628f87a915e22bfa277cb071156002c3d787a90d4e2bcc57f43a78f3a0bbc005800d1546234458087a90a3e1f8c5998a8f018a27f457e41cb821628ea0e4cae90392072c1d34027804e0a02243c48709dd0f6630188a681cb228c30f83d901c913be38f850c878713b427787bc877b0f0c1de4475804611d2303c6d1000d175e05d82650aa1172e05d891c8b8721dc2e1420585361c1c10245bf807600e42fd45b9914627dc271807b1479169e24e85a68b47140c2d1459993aa22da29cc6570d8a2aba270c8a90a92251a191cac91596291c32387fa80af22c41918314804f009c02b8538889328ac47588b6880b005c0078013116e101427044198d1a2f4c3b343ef878a1122157c3ef08ba10620a2c8b5055e13e20a1c1450272050c45685e511ce28ba2c3c2ef14161e722a9c1570b7614ae52588f889e322d439a897c899b229c09e8139109a14042e5424183da1b2412044b9817e2b0422d44a1916e1d442eb448197a622c405987fd1576132a23ac01d054e2a1a228c5850b0e18aa225c8ab093e16621ebc0bb115609940ee88870122128c1f482a714ce018c14081178236011408b438b8fce22d21bac8b107c20dd21a7c8b107ca1a6218cc5e70e5225d2052c8b113820b7c1f28051014a14aa170cac711590b6e47888b485472adc37588ba85231f74586420995660824187428f89022494284424f911a13c2118c44b08a22302117c2a30c2908b64c688bc8113128c11640639156022403181f8845b0cd42df421d802e004445b83ff09b90866050888c83d7228c49b81d79462228c4b9834e83a31e546184103849e12ec22384cc81f70cd413e83f313f502ce3f28bd317bd02b657887dc805b00b43f388b4815709f426d8ace81430fa404882ad140d00b64518973005a2a9445381df0bd2287c505873b117229643ba822d0eca28c202cca0b095d00b6505873b117202840168a31114625cc1a7402d8e7622e455280a1156e12bc2a688a7005a200c45888a9085629e40598a59043a29640598a47148a24c4454842b14f207ac2ba86e115922b2c32481d70206077c2f28653075e1ae4451823103ba079c11786cb12ce02b415780590aba07440558499092611d4250881711ca19dc33c8901053600141478793118225441eb88ce81570abc2ba83af15922b2c32481d10aba228c2f285750dc2291452383e915f2136c07d829b0aba1b2c5648acb0c86014c30485150d1e257c05586a10d4619e43c281cd016a237207dc62b12b2263c05781cd010e0e5c543806b1166187c10c40599146259c24e83e909b603ec02c8ab0844712e425f88c0843b1cac0ef85e50ca6079c37d89ca8433087445741eb87d61f642c2849d056603ec3ec872b06ee17944e540fb8dc2179431588a3131e259c26d88ec8167003c00b80ac81431cec52c81df014222ac45c8aa5114e071c2a688a3143e2a0c2f2865303ce0794510872b005a22c437d89ca8143077439d88b9114e071c2a68a59154a077c4518a1f158e2a0a04fc34114b900b64018aa5114e00b445581dd093e22a45788b3315b2282c39d88b914f22bec2158ab303d615342578ab7013b096442b80a9116206fc4df402d805a2964505873a805b00b407d872b0dc209644018aa5114e077c46c885710b6215400a80170142027404f88b105b6141c4578a0b0e76228c50f88b912e602cc3b781dd043208bc51888a90aea235436586c50446127452183e912960e541c581570f421862111c55d153e1f0c461890110fe1a5207dc02d114e200c12c80fb115e))))) (q (q (q (ReplayFast.packedGroup 6 0x2b122aac8ab0cae155434f861a800f1b1436b869b000d05b62bc889c82d705b40b5475390061fc429741fb83f6261a3a8c87909f11d0620c8c1487df2afc1f7430392020c0a0bcc17302f20cfa39fc1dd14be21f236acb090da91cee3ff898c88db2b94236472f95ea15c2236cb0916221cbc236464d8c9a15822c2c4310b09071e19581c709f119de5e386768dab2b9436a473595ca21e2326c64d03a11cce45888b514420cbc49546778a7e19da2d5c5ab07b11cbe5788ae28e3f11243df471d916e12741fb86f88e2b22c415983e914591c4651c88ae804f1c2c01346fd83721f740da8af28b0b030c4cd85848dab2c4427c403d8a0600f211ac74d0469187e24c849311810e264568575071103a613886e103f10396451861f01d2039401d871084c322c4229826087771cac1ea83bb0f69125624a848908fd1b4608c8af30fb914ce56085328a1b2f1c286462b80a618aa367c8a312e6287c5188b33114e1bac55188a90c2206d458446c18b3a21dc4368ad48c8b229c36486448d6b079c4dc46179792185a0b5c16b0e25104e45a840f1246104a17dc2fb115d1ace0858895114d1a6642688730f961c52349cc9f10563282348c49d0e811a3e53088af064222c2076c0ed11611a361e882a3154917be15984a507d217ba345c0910ba917e655b85f88cef16145e98bda8ce70f9448e46558a0e070c4d44653818a09f2164c09105910dee025837a8083064c0204649808a0c5a323c8b106360f7418a46438eae1124298461b8d26186c348462d9162005c00a892b069d1346138826509a1010e08d804287a30f4418084a911fe016227ccaf111520cac27c86a716122b8a1b8c4f506e10fbe180899105850ea6571899107dd0e8e45a845311e9070645886fb144106fe0df83a307520702315c0510c5518664fa88ae826f127415981368897078422543a7914e21341d3426185660fa413046158e3a229a2cfc6cf129d098645886fb0b3e09f2101c261040602140fc4609916e13141c8460380b22b8a1d3c501074d0de602883788bfb1c1c3e287368bf711544c445eb91b617ac13885e508b50b0e1618301095223fc06845f983e62afc25482a3154a03422e1c3d715ca1bac55242918f4a0a42184c46908d61ea408c83088b4f11a423587a903720c222c3c8c71169060e0f981828b0b2fdc445457197ee25e22a6cbf7100102ce36a80b28a7f1b545f044cb899602ca286c4cb17c111b6594846c89f32ca456c438187022bfa257c3811601002e1c0800a85df0bbc57f446b85de2c02234c2ef0015119e3b785fc87df1dbc30a43d78ede2bf21e8ca0b0bf10ef6505879c85870b0c2fc4349901e1ee2127c6fd140904ce12788b6825f04bc099420f8dfa083a19bc5c311650cc62d388b485b70b3c1f742ab86620ef2152c9a5115d0a3e15288a2851321cc42540c585a60312121c33713f508263f888b683e31d4c29f40df81be228a0f5c28f116d040e1e8810283af07c4455410190be22ba044c1011582022408081d70fe222dc0a78bbf03d6077443e84c5116e1f9c45a815511621794390883f0eb507ae0f58a0b0f3a0bbc39d8b010c3204641a4846683d7022408081d70fe222dc0a78bbf03d6077442385db11622b0443e84c50e7e200c37a41eb83d6271c45541eb83ae04040448a1f14161e7417787f1116e053c5df860314022c041048119125e1fe42e68847116a22c42d9880303d508263f888b7011204040eb8a1f14161e7417786031402186413580bb02e609340a78bbf0956119c50e8247098a1fe442385db116a16cc40188b1069207ae0b9849f02aa175c04e41d7943e282c3ce82ef1546234430c81eb1162229c0a78bbf0d92075c32b8b0914162a8c468879d05de186458081b908ce19cc08086b30fe222dc33186610d6a0824122828883d728c44b9876f03d6090c23342898aca22c454f87b508920f5a104c7310e5e17ea0ebc8a70dce15d445e4101943e040450581d70e761b242e6846883af282c3ce82ef1666082432b85e50ca504065998a0b0f3a0bbc518860312e6280430c820905fe195c58681eb0ede274c552408994161e741778ab7157e280430c8101011222c2080cb3304120bfc58681eb03ae195c563408994161e741778ab7157e280458086190ae21fc445b82ab0062143427c824d00722b04505879d05de2adc55f8a01160218640a78bbf125e11ac04487210bca1b9c4c083e301a611242c282db07ad0226459803310a62bc407b81010fba022439085e5153e1974398872f0eba1d844ad88fd116a0a24183408988ce161c0ee808909462914533854d152e12ba2c3ca0b0f3a2adc55f8a01048515c608c834908cd12be55284ae85b71b1c16d450d94161e741778ab7157e280430c81d703d6090c23344f994161e741778ab7157e280430c857503ae07ac121846688d700c412684c70c5a05ec1a542ab943e282c3ce82ef156e2afc5008619114e2a8c4fe86c90dd617340f58afd08ce15c41558b09110628c44b9846a89df284c32e42098c3208221d3c8a70d921b021bac8b1059e0dd2148c7a90521082617f820916190e2e2c38b350c322c0417f8b0d15e21f72184cb0d05fd0a4614882fe84132c040dc41f385861e720f5cb0115fa2a3a0a7c14f1666147c32182ef14161e720a7c14f05e20bbc0058af115fe) (ReplayFast.packedGroup 6 0x286c45588b5019a055424f846102e207840fd410f8bca229c42086150c26183c4e587f30fea1ca428b822c819b22d40e1814504f90256457804d0cae025401c86e10bca1fd425c80cd11de145c4b08a11120e1392066c0490bca272c42d88550c42033445887f5012a22bc08788b304f6054447488e682a301343a686570bca1b8425c855b0a72034c4ce83c30fb229d443f86a10e85043e2f289cb10ae22c432b86e10972242c1e983cf021e15ec2bc85a4821f047408f891902ea014423080390ab6241c0bc89c502060bf426c83070982070c0a8841b127e06f40e2861e819b22d43f688af012a195c02680cd14a6145c4b08a11120e22cc03e8666819b22d402488571395025632b8049114e1b242ed88410c2a1fd43e486130cb5012648588af00921f9c45a845507ee03340bb88b100a206243f388b5019a22bc45885e1098a01441688177088200e422a804d0cae06d437089d7028623bc4cb85e50fea1afc25c8a130d121b3404a85e3035e0ee408741899156055424f82731432051444681fa819b1f9c45a81891156063445880cd098a0a32066c0511156195c45386c908aa17944208615019a054437086bf04d62572066c3f7115e179445388410c2a042c45989191156195c024804d04fa135403c828d07e6033453280930dc2182c335428d836a229a0c6c1891156229c0c681b48313229c36487e7116a0fdc457804908aa0554458810b028a173445980c1031209f44df893d0c7a15a2131c4c5022905ce45581dd116a0554131846102e6014401884e7143607ea0e0c3330ca5058e1f48051159901361048163038201320b1c7e9116201340b188b707d20144159845506160ddc3f3832e848f22bc15e85a4837f10fc1ed419b833616520d0caf111a5058e3f388b48277287c38b404d916201343f3813b0bb61b2444985790af6169209dc8ab10061bd2026c8b1009a1f9c40186f4810717941c4405f8faa1f0c3db405b87d60f84069404d91621f9c3f888b711560a843718657114e15d444288a30d7a0134459805f1582020c55282f1009a22cc3f3805f15e20bbc08c8ac100b6310c60788a3114e22ac1508c7f08d21a9c58387af177a1f8c1e8813a80bf0a84455865705c1016e3f888b7009a22cc451805b0fce22d424e88b100be0754471875280bf22ac150865705c1013645382a10aea22ac371865711461af402d888518fe1fc445b87e7116a127445882b308c20cbc6488aa505e233646578c210cde0f44235811902c6310c5e9828d1582013424e82b3066a017c39087c5107e1c1c0698aed12ee0d5c1b180e080bf22bc01c8316809b303416b8321011200e41ba87fd009a011c29b84db00be2b4c0d08bbf037e0eac40286ab0d5227c45208c3b1852030c3928a1d0376091a16bc27b115619bc2ba849d0dc6195c45787210f8a20fc38383e301a61a0c39b87550fb626d416b8347012614b40ab875a851b0a84455865705c106fe45a814b034b2a4420941a18fe222dc45a849d11620acc2308721107e0f8c069875507d60d1c3ad8803029623b430041638fe222dc3f3873280b7229c45582a10dc6195c2ba888518fe22c43f387f1116e2a9417884690d4e2c1c3d788a30d7a0f7c621805b1166303c0b18ac101060f445de846b02321f8c09d416391560a8432b82e082771fc445b88b111561b8c32b8575110a1af404188af0eca20fc3908bbd066a0e8445a849d0566118464886a7160e33646578c210bca1fdc29c89cb17a61804310861310b62154578847115f62c443ef84cb0e4a14dc40286ab0276030c6148c3b148227c464b88610ce2329c650841f1016149c02f87c315d904ee5f484a702ba1a3c16b8a9d0519020e01c8163009a0b4c041405b87be229c150857511561b8c32b87e7116a1fc445b88b1065e228c35e8885093a0acc337813b1582130425d805b0fe222dc09d84bb098222c456088ab05420f7c43b827b0cde229c2ba86e30cae1f9c45a88a30d7a221424e82b308c21c843e2883f0e0e0f8c069868315da1d543ed87d512ee017c1a381bf0a72069440187090c02209c293405b915e00e41ba804d09b6017c47788a700722b042ba88b50566118406983eb136a25dc0df81a100b60c3c40189ec80b7141c172805a862f246426c865282770a84455813b062d0f7e15088ab0cae1fc445b84c705c10c5e33785a4827704ec09e85ed0ad90bae010801f0032228c05e8a548543229c458805107d21dd4560853304d62424385808d0fce22d438a88b507be1fc445b849d11620acc230832f07d2014415082b307d200c4428850705d60c5a150c2a10f8a1c1c41f8737061a0c943fb89ec854322cc19a87f711460c344a582a08e2b1c5445747759156195c0a186e110c616923b7c94b12dd1d9e487869311851b1620081408d6f17944494163916a0cbc183415f8d8a24ca011c023004203b20aec15d02be1a3a0b0c16102c61a3a253c019003603b21fec6b707fa129c05445fd8bfa22ba3b2c7cb051102b623580ad14391cce45888b5026e1cca1c7c33509ea0e3a238c69f08e1070645888b5026e0cbc0e046d7829617ea0bac17507f509ee365883d04f50dd6458846106ea15d4159869b01a619bc51485750cde22c42308375056623bc06983eb1316244c189469b91620fac438898a8bc30fdc2f0461b8f8a)) (q (ReplayFast.packedGroup 6 0x303c0d687610d02285c610869f0d4619ec40280c30d5623ec5208a8910ba06fc20481af0c0a329c20f80b480db22bc00a84cf0b4901563908a53115e0a1c0c1405188c20fac3ec8977069a23b41af8047061a01b402a80de8007174401388ad03ba22ac0f2890503be22d424e801500a2000c33788771276200c3f987f10fea169406c82850e92136c22f85988007200c3f8800280a31fc40288877004e22b40ee88ab002a19bc42085b103ca24140ef88b5093a200c3f987f50b4a036414284db0b32117c026881311ca0a6c33f8a090ed2294c30c82cd116101463f888030005013e1788aa30aed000e2e888b3116a009c456890503ca079c4588183115e1a64390849d058e055c230894b0c0200543f987f512da1b0419a86f9108216c40ee88ab03be000c405882d03ea05e402781ad0cfe1a7c35189e70169013e00a8027115a07744558557116622d44158827115e22c41598335093a1504027874906b205ac29d850312ee1f0c38981870335000e01388ad03ba22ac45981e503ce22c40c188b5120a22bc39084611296180400a87f30fea25b43608335093a1be442085b103be204c14d8703018a04e4028804f142606b41a4800309ea27ba062c027115a22cc0f281e71162060c45780c5002905e64158827101622bc34c87f50fe622ac2ee80d90f861d240c38178809f005401388ad03ba22ac2ab88b511620acc23088b3066a077c24e8189009e0fac3ec88ed069a011c0e9830c80a307b412685c7018e0142027c015004e22b40ee88ab11660cd40ef8811009d094613983d0809f155c45989650312013c1b941f583da09340fa41b3995e181206cca5301b106c6653861c8317034c2b785a4830f1b7437988c282c715cc3e640dd8c3a03720a5c96d0dd9042e63f893881bb06f413140d992da0b02062c4cf0b4900563f3801480871f1c3698874802b031445788b1116a118400a80270aee229c456826b0176211c02181630b6221dc383880310261ab430040c59162009c45680c5116a118413580bb07d2058c1bc82b3065e023426d86530386141c149876e802b1fc43f38027115a09ac05d88b51162005426084bb093a29bc401810a819b0a241654015916a22c423088b3004e22b413580bb019a010c19a849d0566005453784f70476036406e82510836042c207847302960dc200ac18b030e22d413580bb093a03ec00a83ff056218d422f848b03620aec20d83ed098209b20d8c1b103661032144c3b3076a230213bc0bd0ce509d600f8a9284e7264445d4269835e1022131c1af03d108ce28b8a1114a50576612815d15b904361618991021908b60df8ca703d218140d74095914e158404a85aa840b2afc254420393e221620fdcc2b1879075e614880c839730a461e400b80161eba0e2c4690f51070600587a8837f33643c641bd99b21e6a0d7ccd90ac506363d982770f69062603e85048307141c0e04011802216e2006c00d076d05e623888aa82ef0cd424a413182720e9a097c131025d05d625b81be8107020c456404185c601020b9c203115505c622588aa82bf04542334149859a0cca062c00d018905162c288b0822b0f441eb410f8d96210c43a410d83060c02013c7e7004d042e45a841b08c2161c0a5893e814b107440940498a6e201a013c027009222c444a88b51216051432b87f30fea239c31685e50dc2156c4ca8114813b0da446b4027804e043a04ac5610c961932013c049004e130c485405187b223dc182404d8e0a20b440940279216043404e80490216025413980bd009a057c45880a507ca01444f5855908b2009c3bc814882bf012416f88b0821b027402488af02e622c2085c8a7013a042c458409d812a012415588b2812b012404a84c31215025604e80491162042c453820505be0134455817110ee0f9404a8175009a012445588b1012a0f9404e810b114e081435981cb05be05c443b83f712c61abc22188af0f8a0a241a789eb022a1c8439b810d0f1e186a086c8ab0cae16443a385af102620d40af810c82eb22d4444855502e622bc3e289eb107e07bc41085a90b22132438c84ff09be23242a2826882e71acc4e68407069505c645b88810941043645581d70dca1bda04ec8ab0092013445988b1012b0b7c19d8422809301340248765012a0434390890b0fce179440187f30fea22d44e588e70c4e188442a885b153e05e419f87c50f860f541268a5f116605440aa849f051e02720a8c8ab0cae0c0a086c7e7012a01240268151021a15d4501865d116e1d743b081710ed5043604a88b102a222d40aa8a4900a209cc08683f702e228640a285fb02da156a086c15104e622c40288095116a055422a804d116e1994436875f07fa17ec04283e9021905460a885790af616920a8c8b100a2025452488b5009a22ac21183f70dc2195c02486bd02e6297c135872104c6054454f82dd067a00cc1ea8295051e1b5c46741738ab622aa0b8c4c50e7d05b62ba80bf0aa1054602688b3057a1d341f1857b0b49033624c8275055d025602488a70d9216c426685db07b2183c2d2866302d90126457804912160254458810f019a15ec2bc81750abe0512066c049012a22bc08788b102ea1f9c4588051115609cc08785e5121622d424f8173067e189c4e587f514a60a1c066414580a222ac13988b5019a22ac0aa8232819b) (q (ReplayFast.packedGroup 6 0x6fc19584090cee074a1bac7e711690dce45b849d066a0acc342813707d202ec22984c507ee1be423d835903ca089c0208a9b14f90dc639087f30fee22ac37784cf0d3217442d286591396155c42a885b148624045274369946217e455b83c9036f06dc4bf8ad080ab000c55b805486cf2adc02c4357915e20fc390824d10ee1f143a6825d15da1dec4018356808f23ec4a28583008d0d5e41283670acd04ee58388ab156e2a8c09d434b915e2134383834a86a722d4229864e869f140c2ff42358f8a08d21a5c8af0f8a13ac20583498f8a15143bd428390ee1f143838352822704c44cf4055966a2c34578805480471cbc011828281df044c07789d0807b00f445343478bf22adc4538aa30dd60344568433d915607741f484a30bb211d4140433b9162011444c40df8cde037c2d241c184a2070219cc4af0381094612884ae85af0b5c25743338e6a13e206fc85701bd011e52084b1008d0aae61083a111620c8415541c58ee6057c0e2419b9482066a0d9c7d7103d066e2e981b2802700c40938919033600340098a36819f099406741d383a606ba01bc49d1162040c19a812700ce00da197c91914a10c5e5788734861f23ec185c83714822a240df82c304cf06bc20441d38586074c4f941ff8c2e1d020ebc29914e2075a0b0c0cb03fd008e0118161152904d622e826702690c164d484da860722c4227831d0629076e3d38078821b0ef4086846b03722c240ed81b708da10ac3ef42e591621dcc55a86f5156e1842107cadd05ca057c10740478ba6011a180c72f15ba0b940af82e285df0e8414c413f874a04fa165cca305950b961d08048841f1aac41b820e808f2174023410b8582030c47d8a410ba62b8456e8c25138612c442e81bf021607a2101cc9107420a8463f85d304050b8e3558a41040505ae520816b036712c442e81bf0812042e0d7810b03650b8615d86ab04d107d60fa840885bf06bc21389f3058509a661282df03f6006c00f8a4115a6080e5448203058e0b0c13442df984a07ec5208a8910ba06fc20481af058606cc4a18b0b12710ad619a871c841f06fc52081e903eb2a2416181ae80f330940fd8a41151201e40df81e9035e0b0c0d9841f03ea24e2008c20f090e2f2415a400f803e003c0084251877a094403b42d78bf207cc1f741bd995206f20d9cca903650b2e654861c858f329c0de42c3994e06ca160cbc90a7d06fe65781be83af15340eb42bb8a6e075a155c7b110090a863d88806853315344034115822a2a3a149cae5151d0a0e20c857084eb106460b426f95ea305a0ddca3f114504e613881bb027104be19c88b0802b04bc00a41898cae0622033c4c100cd073e2628282835b06b445a4019803209d20bbc3a9045d010e4228042827b05dc45b4131827a04c2097c10d0b85048e26380d280cf09bc0974037916200c448c839b026e27bc1f482b3144609f41cf8399073a1b142698281039e011401b8067061a048c358400990b60022046c3f7093a0cd41fc8598801b0cd4554812b0802070c006835f011908060c286ae813722d424f83e9056602441cb8a8707320e740a681ff0402026c358840e851b127c1f482b30122176454340958b8a02542a7421b916621dc49440dd9922321464a8ca904360372144c8b511620acc1f48259082e03cc4f6891311da011418940f3916a27b4079428387ee098a096c13700622142037c091116204b41f4806f12ad04b645886c7026e0fa4269812d09b509e645a83f7116204dc050845313520982066c299019909ce191861084db0acc1d884d30c920a02135c6370c76167a086c10d00ed098e1688278845b22ac58386a70f2d07d64a089c280e70b8c03986fa83a730841d088fa80e701cc27841d18fce22d20e2c3a108c506de08a8b10835b129417186fb02a613c2046c49d011a17520cdc1c3155100563a886eb08562a9400a4189911216ec3708282830f2bc43ee41838912125c0f541798a9e2b4c12f812313c105ae3b9853482bf0e842134155933222c2096c5070259033e067837a8273014c319412d80961452092c28b129d03be138862a81bf0afc1c240d9890e2ad2052cab7014903162f2883b10aa16ca052c8a715461bac301409581de0f2c0924079840621742c48c9080ef0ef4346406d895e06e202ac3810231000e00187f1116d0146518897302bd013e453879903a2025432885a280071f9c0014047995e08b2001c7f7004e22d400188a7093a22c41638811036e15aa001c7e70fe2000a00ac15f0655000e45a800302aa100c4584003809e005401388ad00060d141a188b1065e194c45787210f8a1a0a001c0271156013c00a866f000622d424e88ad100611ec2638803116a127442087f50fe6294c27d896d08ca034c45883eb0fb20acc4a5860100ca23b4023869b061a0c942fe404f90061fc44598027115a22c419787f500aa005401388ad000622cc19a88b5093a11ec3f988b10dea22ac230860112960acc19784bb0982142436085b1009e0acc230884111660cd4506818307a6165c14380770e9e01e427d84d3109e011c18683dd06fa0dcc073829b025a0292027c8af00a2013c2678658809f009c59a804f15e20bbc08c8b0d17a62ef43928015115a131c26287f30fea25b44578c0f038a12ac24085371156310c6578c7f19221ecc03688b30742) (ReplayFast.packedGroup 6 0x36c323825a816b134c29140558016015445887e7116e22cc45a891907ee1314554808d0d6a0fea032c3fb01f5017e1f986b507f501563838877116e002c02a870710ee22dc00588090b62213445a8813100622c40e7883502b222dc02f82830e922a2a02fc8b508a6002c168870710ee22dc1b98a8b129612741f48749084a09b42a4895080ab229c01c8441136616d445881cf116a20fc0f74019922a14f2005c7f1001622bc00c88b30f8a22dc02a8721016a017c12387e7057a21dc383844d107e1fdc2fe84490e9a229c2bd88b504b222c4126805b0176252c300849d05661a441ca8325117e23b4417830d04ba009419b807d01c901564578721003222cc00588b71162131402a84490e9a091c3f382850af622d42958a8b1006016c229849d0566020441482dd0b31015600c80b480170064005815b0fce02d445a844911621b1a005c0191166002c45b87570169002e00c800b11661d5c05a400b915e01543908bbd166a000c55b88ab0d4e2c1c005851f02b6308400c88b30f8a310c458816908921d543ac82bf18fe017c12387e710ee1c1c3fb883f0a4a23344e58aa5116a32440b3825917a601dc1288059093a0acc02d894b0e5a1b44032839511da22fc5868aa1105e291c4d58ad10656303433b815d05760b8a0aecc0d0cee251460688b311f6072c0ae858082d3006405a4055803222cc02a8757016901563f3815b116a12741fb8c91177a2cd40018ab711561a9c583800b0a3e05a426280550996308400c88b3181a062455281b30892190c43281df005a19dc15d844915e222bc39088ab0d4e2c1c61088b30f8a30345de8c4318fe091c383883f0a4a2334355828502ce166402c80d305620fac1ca8065105e107c088883715c6023c0ff8c2503f6290454482c7081206bc0d88ca31272270c61985810ec611e20d9c0190169062600c805e82d3229c00c805e82b70064459874d0169056645385030c7223cc01e40b5915e22cc3e283e3048e059c292405f915e1c8445987c50c32091a00cc7f1003100f61a788a680331f9c00c80b5116a22bc02f88b7093e077452f87f30ea61fd445884bb0452087c47380230cba1b9c3ec84ef0632144c3c3803c82a32adc37584cf07922b8a0a5c8a702621854364898d0c1a1b0a05ac05f016a006445788ab1112195c2f885bb0366147437084570fd61d943f685df0aca267c4738893153e143c33c86750f8606240a88703109207ba05ac8ab115e006402f80090bca1c8437088b7107e1fd43b2880302b2052c45b8175098a200c12688b514be0cd4554849d03ca079c458845314920acc03380b5044d056606285b30fe622c412c88e7153e1f0c0a881570661052e00c88ab0dc2195c453889d0af215ec2d2413b8fb2052a097c077156e27240db40ed92b2038a039c6db0c0d013e45386eb146225cc09d40198fce22c440888b5116e017c457801903ba074c24f87530e42200c3f987f5098212ec027824d00e61f644b686ed0ec2253415f803b1396214c45a88b7093e105c20d40739022006445a88b703ba127c3a984bb04ca008a027c8af0fea1fcc02f88a702b222d445b81dd093e1d4c25d826500470cd41f482c9013500660018811166a017c4578ab711562c1c03987f50fe601dc12886d1161a008c12680190aba1f64377896d0dda1d84509894d0a2600f601d895910a5006659a8003156e22bc02f807311561fcc50f825100ee1b445868bbd0d4e0f245838a3112e606dc195850d0046093440880330016147c26588030e42324445a8c7f116e310c09e882500ce122c5788177011e185c00c88b709160fa445a82b3093a324463f8259082e252c20d8a8712d2021c6078ad301da0c0200cc9cb0bd2179c27b865904e2097c0b4832900320c04607870705060d5a00cc5c515a60f3400c4023977a000c55b86a70016147c26588af0fe61fd441f805f00121c844538aa3007a1a642e889cb17a62154392804f02b22ef4457800317a61a9c375805f0fea1fcc50f807706ce2b4419589450e4217444e58259100620fc64888b518fe22dc6218ab7146225cc31f871700460a6435586c10c022bc4097827502be05ac60787070e9a22fc1a541598fb225b42678a130dd9035e3fa87d9114e133c50986ed0ade169205ac8b50e5a11fc20d896a80e722d422988b707ee13140018811066a12742958a8b056a14c409e894b091607940f3807302b2056c10a83e900ce106c06b8a49030209244c28227016a084400f88a911561a8c1094211915222ac3518210816b10ec1ac8365016a0c9c1fa40d7800622dc45a84c5115e0fdc22983350a62079c24e807315160794295894b02b2056c1f4883f06fe04f4159803d04c20c544db829501ae2a74214405f8fce22c402f88b50bdd0d360a9827c83a722dc1fb860880bf22c43f3805f115e074c1a642c58af215ec162434d916a2b0445586570dc2179439087f50fe2272c3f987f7116e09644738335093a252c44e83af114e07b43d089ee83a722d43f8837280bf1fc41ba88b7066a0fa405d8bbd00062adc45586a7160e002c59a851f115e0e846108c4305660e4c24e80670d0a31fc48b839906e61fdc3f3847f1922122c1a6835f06c22bc4607838102322c3426589af0d56074c39087f30fea03dc4b6805f06e20eb445341d3946205e42fc883711c2)))) (q (q (ReplayFast.packedGroup 6 0x272c159813704b2070c34d828902120d0c3174017916222cc016800b008e229c01c824d116e02ec01883e9002e000c47480de802f22d409b805f002e0b3409680b1020e03dc28a82e701c500b66108047154a0bc4453824d0d4e303400c8b35116e002c6218003156e28c405d85f905ae034463f80fb093a1f9c64888b117a60c840188067026e070c08d8b0702320c2458687fd005a12ec02a88b310ee1c8441f81250bce20e414484170892106c0404055977e1c9406182bb015a1aac56e8945065604e4568402d97a622c419087fd116e229c09b811b160e00c40e183e9093a308460688b3166a310c02f821d06860b3401689ef0d2227e457881450b7a073415d801b15c61aac569808f00aa2b846198add03b504e6564832303920c3a092c2bd0b49046e05d8265014218ba07dc7e71169015662187fd028a0aec47d805481cb08d445940db95ba013e6218049084e0152023c8b3008e1d3406d8003156e011c00c804f143e0704128807704ca22cc43b80bb001622c419086eb166a175c1e48293161a31fc0728af10665039617f848117a61f9c64888b30d4a3034621814500921aac03940dd81762b4c20f85490f1e25ec2c789e880e722cc3528c0d18860fa416480b515a62efc41b8945037e2b7416f8408809f22cc023874d01b62cd40018ab7008e006450f825102322c345e9800b11620c8403b83bd06121ff458387e7192222cc43b86a512e61a9c6068c4314620da4195814500920374353800312e62c1c50f836906562f4c42088b310ee1d3400480bb00861744005894515c22efc027886b028e142c126854b0f121e2c1358855142a0484480807281bb2b74213819b13861dcc05a8ab5011e2bc411740db8cde1f640b185a4816b22cc3a681470efe29a201ac11b0069029662180b3135e1aac41b81bf081206bc1618a89148223ec5e9814480f3310c16080c300921aac41b81bf081206bc1618a891482109c56e8bd315c1011e05d88b100061bac3538b35116e2adc023832b0fce22d409b80a504ca02843178aa305e20a8c03c40a5960e000c3538b35008e0cac03b8af111c101e657889bd0e69018656d85bc808f2f4c45880bb00160c8400c80030dd6303459a88b718862adc030826501421f9c45a8c9100ce04dc3178aa305e20a8c2578047014a2efc0a789450ffa2b7403c8677161a0164149407998fe02b2023c003156e018413280bb116e22c405080190fce22d409b862f15460bc415184af0d8e112404883e912ae324442085b1116621dc0ee8bd31842002c19085d1181a2cd4621881b04820e2c1298af109c216b447b87fd0fba26ac4a78581135e2c343808145177e011a030cbd3001622c419080190006303459a88b718862adc030806700f21f9c6488c7f014a2efc0a789450ffa2b740568677161a094408c40ad9842303417088b2814b210445988770fce12ec24e80bb0ba2002c40182bd0a16169420b82890a02106c2248a0f0103152c4354079960e2f4c610800b11620c8400c80030ba21a9c60688b3166a310c55b87e7192202045df87c50e0e0af463f85a50a021c8c51881f30bf20b5c18481190ffa2c340a282bb00f2023c5788a1f02a101e63558c0d028a22cc43b8ae102162b74618882f00f1020600c800311622f4c0058321181a2cd40a789450ffa2b7463f87e7192230844598c0d18862adc578838102322c340a282bb0d5609a2030c7e71169017e05d803110390156355830a8033200c00c4041814e14a200cc0190fce22c445a800b008100d601a831f08ed010645b8919098a2aa402f4019916e131400588b105a2018400588b1008222dc2628055115607743f388b5093e13cc24188b508a6077416884c5151626a41a1834507060e1c09a864701b6165c4dc830300310186453844103022ae421b4055916e01043f38c9118fe310c60688b30d4a002c02a8bbf029e22c41908bd30ffa2cd400186eb098a22d41318aa305e20a8c55b805904a20a4c5868725018601243558af10666251456e842714822a2442e8453108221dc2d885d105a2154c54582b3129601340408af1108222cc43b85b10086002435386eb0d4a303445b8c4303be0774488893b160e24d4571808f156a1dcc4e18939037a07a40d782cb0d26243c3b389a7135613b4312819900c1020610e8531068a0e0c46f89b9062a08ec2698125027101860b787388083015445b84c5001622c416880a507a60cd40a4813d0fce22d4408852b15160acc554808d093a020435a802f0082260c17d838f050223b421c806107ba0f9c3bb40a5801622c416888b7098a02b4459800b11620b4445b84c5014a06040c9819109b625c445587e7116a2a2c159849d09ba282438e81df0456085c14d859d108216c449d8813009a24d43d189e6815b229c2208181157210da052c00b11620b4445b84c50fce22d4545845313060acc21e843901ca000c00588b7098a22c43f388b504c62a2c2d882d11306110c4598877009a31fc295808102ae0acc2e88c2100aa2efc0a78c43016a1a9c55182f1054622cc43b8c91181a2efc45b84c5166a077c0ee80ad14b224ec5838af1099619dc15d80a50d56023c0ff8c2503f62904544885d156a1dc43cf80dd096625044d689e70b6d02d611d827110660b44318851b129e014c14580b481cb22ac0ee891b0476) (ReplayFast.packedGroup 6 0x27a426c8853023a004448284c10026106c45889190062288c317830701fa03e436284d3119e0aa4066844f0619004e3f388b4802300340058017114e02ec45b8013002222c2009c7e71169004648c81270025003600180190b62210402380170fce22d4008800d0046303c00588b7116224641908ab704a201dc5e984bb0982241463f88111922174437586a707a62cd4621824315e20a443ee87fd161a00a4126803901fe18ba014caa300b20ccc218802903da092c47b80d7177e251418080950ff500a63f38af111620c8445b84bb120a31fc1d0833519221bac14789e915a601e40478ae3160e099404d40238fb219bc3a681630b49004e126803909b21042006c7e7116a22dc00b849d0ea6000c55b80190fce22d400b88b715e20e0459a800b002222c40098aa305e20a8c1488187161a20442408bd3001a303c64886eb0d4e310c52c814500b200a2008c0170032000c3f388b518fe204464888410ba21bac353800b07a62cd445b8c43156e28c44b985f905ae0ce40088905098212ec50f88b117a60f241908293161a0bfc2408023160e2b44578832b15c60144005800300320044458832117a62cd43758a310bf22adc16b8047143e0f241498b0d12e6005c3f388b5116e2414121804d049a199c018836f0c690136551887b0862204425d8023160e1c5c570872f06720bfc24081d70e9a21dc1d08c91108216c43538c43045a09bc0af8a410336080c4e18c9f12860374237804d051629fc5df40518862023c6078ae10602051456e82ef193e057c355841b02d6039c116807b15462b4c12689e880470994011401180062adc51882d70bf222dc00c87e7116a127400b881119221bac3538b350016310c0c3838b15e22c3445880131546034419980b30022303c5e981450ea600a65e983e9116e24641908af118fe0f4c0ee81e503ce0fcc583850700ca00bc0258ae30a2a085c075808f063e2b84569820e8023000c51885f907162cd445b8017066a2adc16b8187161a00643f388b515e21bac00588b100262a8c068833301660c844b98c7f093a0e84023881119221a9c621874d0052175450f8091010e121c58380dd0582004439781d70d5620dc0df8409035e0b0c5448a41084e09bc5e9822c808f000c00b80190fce22d4353800b166a2adc63f804715460bc415184af00a222c402d8c0f0fce22d445882b3116e12741d08335184232442e8888707d20e4c58381190612245c586810706260c7c56981a10149016e15988b7093a0cd43fa87f30cde25b4477805b10060e541b08824801b22dc48c87f50fe619bc13f828507e60032028c003156e011c55182f105460ce4257801700321f9c45a8c7f116e12741d083351842204464886eb0d4e2cd451880d105262c3417f8051098212ec45886c713de0fa4583839f07322b440bc832b014a303c1b088031049014659a8003156e011c55182f105460ce437584af146203441498b0d05fe22dc00c87e7116a127400b83a1066a30844088c910d4e002c621831715e20cac05988b106421b1c4f78b0715c6023c16082ab0052303c5e9810a805322dc1b0836302560cbc0178029042e26ea023c00b002e1f9c45a88b7006d005e59a8003002e01bc03b8047156e229c55186eb00b21b52023c003002e01bc03b8b09166a2adc05688b3116e005c0378081008e0142056caa500b200fc57888e080a322ac00187e7116a127c0058039049a22c403b81dd16122cd405d826500a213dc0ca87d90e9a058c3e888030fe61fd40fb818b0e36134c39583d505ed011e00b806f166a000c55b8047114e2a8c37582f11176016436a4047802e22dc023408196122cd40018ab7146225cc2fc802d010228c42fc8ab70dd61b5450f83c881032a9402c803f143e06da039c8b30d4a3034621819b13861dcc05a8ab480df22cc03786a5002e2c246068019166a002c6218003156e01cc3ec8a69077a01dc1288bbf0372169c58680b30cee01244588bd30642251456e842718fe1f9c648804f0336327c6508323138620b4411877315022ad40478081000622cc6508c9f105a243c34989430e9a1f640b187f3031622cc02185d10e9a21dc3fa880b0b4a20c438d85cf0f8206ac36f878f09d6253c2884081954a01645788ae280e7002c459806f0d4a21dc00b88ab181a006459a8c4300062adc51880bb04ca07cc2fc82d70372169c58680b311622f4c19085d7028a012463f86ab0fce3244039406f916e005c45584a303ba002c13280910bb207e43f388b503b201ba023c0bb008e22c2028cab30341011e45584a303ba099404885d907d2046c0fc8117068a0102016cb0911562adc4538aa3068e03440e34017808e229c00b802d00a1017e4a280da80a322cc126800b00721d3433780bb11d2014202ac8b30a96038c1ea821a80a315743ec86ef0fea1c6c4b6894d0b4a0f540b280ec805b011c55286a7166a287c016832b15e20142016c7e7192202ec4b98a3100062adc0238aa505e20064459801700b2081425786a510ee002c3538c0d166a310c05a8bbf143e053c08a8b0d016619dc02488b117a60c844a28add084e29042e9819b13861dcc55a808f005a2c1c2eb826518fe01ca016c97315e205da00bc019008e229c45b802d002e1f9c45a849d116619bc47787f5001602ec474896d0b4a0afc4588123050a)) (q (ReplayFast.packedGroup 6 0xf1c15c828510ee1c1c46683f3055a009445580e5158a1a743c087830d29009601287e71169006600187e7003222d2012c49d15f20e54051829d0fe20a7c174848f0252123200cc8030fe202da00bc07d043500460c188b6801b22cc6078add0389000e3f88002801722d449f83a3029a1212003c07d037500162d888b3109a1f14383803d02fd000e0058003114e00e41268029002e0034003800507a622dc05d88b112320acc008807514461f9c01b801900660964029803105f6009201bc005002e22c400885ee804b22c4071886f09a60a04012890c806717944e587290e4e263426b889b0e521692018c14d03490046002800d0176002c00188a7007209342f280070dce15d41e988ab0cae1fd41e784d700221f642ae8a11144a144c4ac4011800a002c00b8003114e22dc01b4003801a001c4e388ab002e001401488b7000615d42fb86610cc6294c40183910472087c00886c90bca002c42089cb0b4a16c445885bf04b20a1415987cf060d00a600b800d000e15d40058005116e074c4558a97114e073c45840178fce22d2008c8570aea17dc02386630632144c014849a800f002c00283d3001a22dc05d8011116224642f280071156077413280c10bae005c00288b10022001c45588b70182003400585e5123202ec1e986c90fce16c442085bf0062130425d8237043e0fec0e1827d12aa106c0714031916e127c0ee8752802f229c12680390062288c0e1827d028205c426989e910a6233c07880f51585001e006800b000a004445880070bca22dc48c80bb07a6195c37087f5002e229c1268039020600dc0188033079e29b409384d909ae0c1c0e1811d0fce288c11981411396134c46782a900820964260841b019a104c2228a988083047408f80bb116e14bc24982fd0d6203e407e830c802f1b8432b80131139001e0058005002222c445b84c5000e0232008c7e71169001e02587e0800b1fd4026825911660034002800b1582010400388b7002e1cac394872714a6063c3a5866f012622c413281710021005e00588b3001a00144588041116e010c453804d04b215d400380d307d61f64159869b0352005a029c2d30ca9005e00588b31162010445b81cf000e099405080910096005c028c17104f9010e001804d10b6096400688b3000a22c456086e70aea1f9c00388b70082127c2f2800b008617dc3318a531006034c1f587d90faa04d41598a43129626a434d81a902ae014c283863301e6164c32383030a42136c34184d3056e00bc1ea8915139d01363fa88b3001a00144588575000e22dc020849f000617940ee800b009a15d42f289c70bee198c52980d314ae1142026c8a700620134394872714a6063c4c682870cde02841a685ea809b229c0e789ca800b1fd440188b3001a01443a68003000e1f9c6488a3112e6013400288a7154a002c45b804100b6096463f8bd3011222c419087fd0bae016413d887710b6215401c824d0176127c2f281dd00be0f8c0c687b5133a0f542e580e301c201740a681f7082a14e44808993142a0bd4461405d823a047c4588031007222dc24f84d309c6055415480a9059a23d40a980af04fa0bcc02e8447026613041f8405f8af615e42d2405b801600144538aa500a20134003897314621f9c6488003001a17940448c7f139622c45e983210bae1ff43fa80598e4e1ca44c68721177e2f4c45986a5181a2adc28b8a53143e25840f8810d0222107c127867700bd00163fa8803001a1b2445980510e9a01343f38007116e010424f85e503ba002c43b88410b6222c43f985d711ce1adc0fb84d300aa272c3da899d04b2172c0aa8281059a0b4c00282a901520c4c47a815300a61ab413e8813050e022c3b485a5118a07f427e866d0b81015643b85b10fe61b243948a53131a1d2c0d3867c80a3001c3f388b7008222c40488265093e077409b82b3019e0fa40e1838d0162172c4aa815302c101363fa800d000e22dc49788a70d920774020849f07ee1f9c2f2800b108218543f9863d11ce22c435b82d108a6175c01a81f702a9011e2ba873b0bed01063f388b4805317cc53d40118946077413283e90122176419d81f911960a040208a351599001e00688ab0cae1b8400388a7113a15ec2bc85a480130b1c1658266800f003400885e5001600e412688ab116602ec43b827b0fea074400b845712c21d3400488ef0de2215400388e70a72063431283c31202151c43f880b0e89001e42a800911661d3413d887700aa1bfc0908547142a15fc00340178016003445880310176179401c824d0dc2195c45b8137093a0acc03381c3002e096442b82891486105c224834309b601c45118013113a1adc0cf84470836166c1ea82ed0776277200bc00b001a22c401888b7026e070c1f4849d10ee02ec2f286e10cae1bc43a5866f034e024c05581e502f6050400b81570d0e04fa00bc3e9155618ac0778060802715ec2bc85a4802322dc00588b1039e1f9c45a400d8026229c00680110ba2094c31e800b11621f9c45a88b71156077400b80350519004600588b1001a005c40888b707a627a414780108027002c45b8017001a22ac3f388b51022004a011c3510139006639087f30fea04ec4b68761153e1cc44a6401384ca03043178919116100464558091067900360058017116e00344538103007209341e980bb051e) (q (ReplayFast.packedGroup 6 0x2a940158447003a22bc45883210016303400188ad0012009c5e98bbf1666020c4b98a31143e2adc16b8025154a04545868725018602243fe8c7f116a1fc445b849f001a1b1c3528c910036007c522814d15a621ec49f894515ba013c1e282db017a12fc20d859b0e1e15e42bd85a4803b008c00e802102aa096403489cb0fea1fcc14d872904fe01642a287ab0b1500ae00188ad004e00240128aa50bca287c457800d116a1fc40078039011222c41908bd30ffa31fc04186c712e628c4648800b181a00ac4578321177e000c5998973115a009c55b82d7154a04545868725018600e404487fd116a22dc24f800d0d8e1a94648801b003e29140a68ad310f624fc4a280970842026456e819d009e095c12a83c505b612fc4d1402b8046008434b8641078a09644e587f500b100a66068003115a009c2f28bd31666020c51885f9156e195c0368b0d0e4a030c35286610cc6294c4e5885b10aa2c2413d874d12e6287c1e4812f007e251456e804f0d260f0c36c85a50af60cfa00bc4e3000622b41e280bd0c52154426880290f5a005c4734023915e0c846068003115a009c2f28bd3177e2ccc04189731462287c55b82d7004a2a9408a8b0d0e4a030c04487fd0d4a0a841e4800f10ee31fc2fc8023005600b405f855b161204bc01f894515ba109c027827300e500b600188ad0bca020c2a8827108b6218c2bc85a4805722bc1f485bc8047138c00188ad078a02f431483cf04e21542007c8ad114e0094330866300aa00aa004c8b1116a1b1c00188ad115e22c43f888b7116a127c1fb8009149200e42f2845305a221a404883e905660d4c34589a912960cb419d85bd0622032c03584e303c6089c17383ad005219a4082855b0d7207e2004c00b181a2efc00188ad115e02245998027010628c42fc8ab705ae229c37e8b0d0996003435288b1036a00b433b80490642003c45b8023005e2b742138c431482174c50f88b507ee2c2436486eb154625cc2f28c9118fe206442086151512065c172863d10ba270c01a89390ff60022007c003001e229a017c6cf0c2d008e26182da80171f9c00188ad00161fc445b80c10bca22c445788b5004619843318a531396096402988af000622b400580230cc6198452987f1116a077c2f289cb04b2195c45b849f018222c404883e905660cec2d08a87038607da015c8ad0bca272c45388410b4a18542bd860d067d008e00688b1000622b445a87f1116e127c4578023114a0d8c3454023800622b42f288af116e246406086bf0023000c45686e104e2024400c805080171f9c45788b105a2003445a87f1116e0fdc00589df06d6235c0ef80228017003445888b5000622b445386c90b9a06d43f888b707ee127c45789ff05a20f4c1c4802f116a1fc445b88b1001a229c06088af07ee114c4ff83d3017e00c425e84b70016077c00888d706de0dac0808921147a26a413e400b800622b405f88af0b621b240da88b507ee127c16883d310ce09c40b688770bea1aec3b6857d00161ab420d8a6b147a0a94446802a806322c445a86c70fe222dc45788a70b62000c45686c90b9a0fdc24f89ff001a11f44818a770266031c35d85c906c20dac39e88410afa08340d1835b11ee0894005402f867e29cc13888d703ee0dac43489b1050202142a8817113ed00ae0fb82808047003445a88b70182008c1fb849f115e0f4c00188ad00560b5416c84e9085e10cc44681530d8a235c05484e306de2294014870e805722dc00688b50182008c25e83f7093e05d4457803907a6277c5198711052e0dac1ae836d030a07ac0f0888d13ee00ac07083ad119e095408f841b029a105406a8231040e12d2014c0bf0759008e45b83f7115e240c11f836b09d2277a007c8ad058a276a006c7e7000622c400780230fe2020c648800d0fe222dc45a88af116222cc48c8003115a003c06085e5004a19843318a531396200c2d28259050a26a413e400d954a000c4568027156e28c406888af01120c845e987fd116631fc01c82d712e60f4c6078bbf1666287c08a8af1161a00543928677128a00a456e82ef1886057c167827705d6124417d81cd15a6121c41b8ab5037e00340fa402981a2030c5e98bbf002a251456e82ef0602057c355832301b205aa012c8ad0d92278c55685790b49008e3f387f1115e22c44598003115a009c007808319222efc0448b33146217e455b82d7114e1bf458684cb036a00b42868c0f0cee1b242f288410b622f4c30a88f7128a18f417780350ff631fc4598c0f115e0c8456e815f0106124441b81bf081206bc1618a89001a1b3c55a400f8fce003a00cc003115a012c05c8a84801f22c445a88b3115e27fc16883d30fe222dc24f83f7001e12f425b8023116622c43f8800f000622b42e686c9036a16c400c4023914e00e422089df0e220c6c18e80c114921c34446817d03d6008c2c683590415006645b84b7097a22d41fb849f115e27fc168842d086a21041fd85bf111a0be400881f7134205cc269400f916a22dc1fb849f116622c445789ff05a20f4c00188ad0bca08f4481823f095a04cc100859d091600bc45385b110820bec36486bb0c2a1afc31e8271006a003c15789f70016106c51e40038006006426387f1116d00660018a5b068222c412288af0e420f84064801903be07740f281e711c607541e082471166) (ReplayFast.packedGroup 5 0x180011151000e3f888b68003228c00188ad000222ac32b814313ae1692000c009000622b42f28083000a0004251809111620fa400388b10002128c00188ad0106179404f834105660a9c45a8a270019001e0038a2707c60cfc2248019014e002a003c003115a000445880a10012179445a85ef026e004419f857b02490006002874d000622b400480010f8a043c39085e5018a298c3fb89cb107e1c1c43b87f30fea22d4458825910b6239c00b849f133a2af42ad833f029602f43e980150db21ba431188c3118a08845268543056e01f400383ad04aa1ae408f875303ee0efc11184e30552015a002c003115a000400488b3000a179453188b50bde22c2002c003115a000400487210bca298c3fb89cb0fe61fd4458825911ce003c19f400180021f9c13c40018002002400d88b30e9a1c1c110877f0122128c3c887c5119201f415e8003115a1fb43f480051162227c2b2828507d2004c38f840503c62a341cb40018946006c45980090e9a1c1c1108791000222d41fb88b114921a2c229830480371f9c45888b50122128c06083e90a5606b422982b3029a26dc543401592a61c1c43b801480271d343dd40058fda267a000c009000622b445386450b9a001404884a3000622b445385cd00261b2435f86630cc219940ef8009066a07ac28c81311162044c01d827f07d222d4295800105661a2c0a68153150e0d541af865e800b22cc3a6800480271f9c00940178f8a1d343838877153e1bb42b280158e961df41a4401384f222d4458845307ee003e45a849f000622b437382710012252c1f480910032228415989a909b6011448f8a8711661d3443b814680131f9c10480091156000c45686570286275c2d24009916a000c45688b10bca00241a2834300220cfc2bc857b0b4900260018009115a22ac2f286e100260cfa004c7e70011003619f80190017086400188ad0dc20fa40488003115a09c407489d91142018c03f89e4801322d43f8800d1162000c45680270012020c363874d0d4a2adc51882d712e6179445783211922002c6068089177e2ccc63f827b17a61ff400780170e560b3c555802910aa216c50f888f004a0f241e18aa50d26045458687250186013c56e894515e2005200bc803000622b40068009116a1fc445b849f001e22bc04488b1064217945e987fd18fe020c363874d1922002c5df801b03be195c3308663129207dc52989cb04b200a413b80170042055200dc003115a009c0068009116a1fc445b800f115e022445883210bca2f4c3fe887718fe020c363874d12e628c4648800b004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400082808004000000080001000000000000010008000000010000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400082808004000000080001000000000000010008000000010000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400082808004000000080001000000000000010008000000010000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 87, 100, 156, 175, 206, 219, 227, 229, 235, 250] 0x400082808004000000080001000000000000010008000000010000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ false
    have hv : Q7.OrbitH7.ext p d 113 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
