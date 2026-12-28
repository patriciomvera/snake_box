import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xbe1642b853) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3a473867)) (.fork (leaf 0x15226444809) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1a233464851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2b452825) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ba1742d84d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f63746d85b)) (.fork (leaf 0xee1cc31833) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xa213c2684b)) (.fork (leaf 0x1622bc568a9) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xf21642b849) (leaf 0xc758723e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f23a472869)) (.fork (leaf 0x16224447889) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xda1ac3282d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762bc558a3) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b234464889)) (.fork (leaf 0x1c61ac32863) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xf21dc39857) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x17a2ec568ab)) (leaf 0x1762dc59833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1722d44c839)) (.fork (leaf 0xee17c2b817) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1b635c698c3)) (.fork (leaf 0xde1ac3184b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x7506a)) (.fork (leaf 0x1622a453889) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca33462845)) (.fork (leaf 0x1be17c2d84f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1b22644a889) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1d439855) (leaf 0x110619430))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023e440879)) (.fork (leaf 0x3603c0600b11582a048030) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1b616c2981b) (leaf 0xced96242))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1181ed)) (.fork (leaf 0x1a62cc49883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xde1ac3382f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xda1ac1682b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1da3446688d)) (.fork (leaf 0xda19431845) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x340380600a113826048020) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1e639c718a3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1f63cc6d8d3)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 88 [86, 84, 96, 72, 120, 24] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(bitC h 53 1 5 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1722dc5a839)) (.fork (leaf 0xb215c23817) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ce38c53867)) (.fork (leaf 0x15623c45883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21a433865) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x102145) (leaf 0x5602c)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x10d197) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b634c6585b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbe16c2b853)) (.fork (leaf 0x1822c457891) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b617c2e85b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da394668ad)) (.fork (leaf 0x340580a012223846010) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ee3646b857)) (.fork (leaf 0xfa1b42682d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x10d1cb)) (.fork (leaf 0xe61ac31843) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1822844f899) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e639c728e3)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1ba354668c5)) (leaf 0x16a2cc52895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13e23c4580f) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11620c05803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1181c7)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21d432835) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ee35c5b897)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd259d338))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x10f195) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1021c436851) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1de2bc5388f) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xda1a432825) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x14622c41803) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xb2d5e2ba)) (leaf 0x16a2944a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(bitC h 34 1 5 (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822e45b8b5)) (.fork (leaf 0xee17c2c857) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1de39c71867)) (.fork (leaf 0x13623445883) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e234466851)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x85)) (.fork (leaf 0x1131a5) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xc21742a81d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e634c59873)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1e61cc31833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xde1ac2784b)) (.fork (leaf 0x1622bc56831) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b21642b819) (leaf 0x120810))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1a224446889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1be3646b857)) (.fork (leaf 0xda1ac2682d) (leaf 0x130830))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x7a0d40e815)) (.fork (leaf 0x15a2ac5282d) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1b6334658c3)) (.fork (leaf 0xd619c31843) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1dc39837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f62f45d83b)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11e80c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23a4738e5)) (.fork (leaf 0x11518d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e635c69893)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a452889) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1021842f821) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17627c4d893) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ea1d439865) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x16e2d459893) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x114a27)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc3584f) (leaf 0x106605262))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2c4578ab) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1da3746688d)) (.fork (leaf 0x1ca19431845) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023f47a8bd)) (.fork (leaf 0x15629c51883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb0d5a2b2)) (leaf 0x17a2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 93 [94, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1722dc54839)) (.fork (leaf 0x1ae17c2b853) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ee39c53867)) (.fork (leaf 0x19a2444688b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b635469893)) (.fork (leaf 0xde1b435863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x6604c)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ca334648c5)) (.fork (leaf 0xc217c2b84f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1722644b889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f636c6585b)) (.fork (leaf 0xf21d439865) (leaf 0x134838))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xda1ac32863)) (.fork (leaf 0x1e22c457831) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0x1b617c2d853) (leaf 0x121892))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1da3345686d)) (.fork (leaf 0x1a625449883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x10616d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x15a29416825)) (.fork (leaf 0x1da2f45688d) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da344668cb)) (.fork (leaf 0x101163) (leaf 0x129822))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1c22844f891) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021e43b859) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ba36c668cb)) (leaf 0x17a2e45a8a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f62ec5583b)) (.fork (leaf 0xb215c2a819) (leaf 0x11f80e))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239c64869)) (.fork (leaf 0x11018f) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21b43584d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x12222408809)) (.fork (leaf 0x15e2b45582b) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d232463889)) (.fork (leaf 0xce19431823) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1d42a835) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ea3945a8a5)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x118a2f)) (.fork (leaf 0xfa1742d855) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x13e2644b893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde14427847) (leaf 0xba15426845)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xda19422825) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1de3a4738a7)) (.fork (leaf 0x18628c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb4d62234)) (leaf 0x16e2cc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xb215c29817) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c53867)) (.fork (leaf 0x1922a444809) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c234466851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12c828))) (.fork (.fork (leaf 0xca15426845) (leaf 0x20238460881)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x19631c61883)) (.fork (leaf 0x1ba1742d81d) (leaf 0x124818))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c698cb)) (.fork (leaf 0xe618c29833) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xda1ac2684b)) (.fork (leaf 0x1622bc56891) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xf21642b819) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1d239454869)) (.fork (leaf 0x14224446889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1b43584d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb613425843) (leaf 0xda1341680d)) (.fork (leaf 0x1762bc5582b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d236464889)) (.fork (leaf 0xe619431823) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x116a2b)) (.fork (leaf 0xf21dc2b837) (leaf 0x13683c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1722dc5a8b3)) (leaf 0x1e62dc59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5989b)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x10f18d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b635c69893)) (.fork (leaf 0xde1ac2582b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22a453889) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ae324638c3)) (.fork (leaf 0x1be17c2b84f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22844c889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xea1cc32855) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x122814))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3bc738af)) (.fork (leaf 0x16a2644a893) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1c23646a859)) (.fork (leaf 0xfe1bc3582f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ca1d432863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9611421803) (leaf 0x10ea1b)) (.fork (leaf 0x15629451883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x1d2394628a5)) (.fork (leaf 0x104a07) (leaf 0x1388c0))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ea3cc728e3)) (leaf 0x1722d44a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 93 [94, 89, 77] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822e45b899)) (.fork (leaf 0xee1642b817) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1962ac45883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1b6354698c3)) (.fork (leaf 0x1d21a432849) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x105145) (leaf 0x5b036)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ca354628c3)) (.fork (leaf 0xc217c2d857) (leaf 0x12589a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13225c4a889) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1b235c2c857)) (.fork (leaf 0x1e22c457891) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x1b61742d81b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1da3945686d)) (.fork (leaf 0x13625449883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2b45288d) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1a2334658c5)) (.fork (leaf 0x1c61cc35863) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4c821) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1ea3946a8c5)) (leaf 0x16a2cc52835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f62ec5983b)) (.fork (leaf 0xb215c2a849) (leaf 0xc4581300))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23a4738c9)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12f82e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc568ab) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1a232463889)) (.fork (leaf 0xe619c32863) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0xfa1d432855) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1f636c5d89b)) (leaf 0x1762d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xc21742d81d) (leaf 0x123816))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f63d479873)) (.fork (leaf 0x115195) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021c428831) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xea1b432845) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023fc78881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239c718a7)) (.fork (leaf 0x14624c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11a804)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ae17c2c857) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ee39c71867)) (.fork (leaf 0x19623445883) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd219c32849) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x87)) (.fork (leaf 0x1171a5) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f637c6d85b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xba16c2a853)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21642a819) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1a228448889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c63857)) (.fork (leaf 0xfa1b43282d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xea1541a815)) (.fork (leaf 0x1622b45282d) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xe619c31843) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x2023e47b8f5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x202384688a1)) (.fork (leaf 0xee1cc33837) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ee3cc5b8b3)) (leaf 0x3642e85b0b416628849032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17e2ec5983b)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239c728a9)) (.fork (leaf 0x15e27c4888f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e636c69893)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22c454889) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1021842c821) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17627c4d88b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1ea1d439835) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x17e2dc4f897)) (leaf 0x16e2d459833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4688b1)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23646a859)) (.fork (leaf 0x1021c43786d) (leaf 0x107607262))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622bc4782f) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3344684d)) (.fork (leaf 0xea1b434865) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c62cc51883) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xb1d5c2b6)) (leaf 0x1ea2f45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1722dc4c839)) (.fork (leaf 0x1ae15c29847) (leaf 0x11d88a))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19a2b44888d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1e6354698c3)) (.fork (leaf 0xda1ac3184b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x6a054)) (.fork (leaf 0x1ce2bc53827) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ca354668c5)) (.fork (leaf 0xfe17c2d857) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422644a889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf21d439835) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc214427849) (leaf 0xde1ac33863)) (.fork (leaf 0x1822c456831) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xb614c2581b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d83f0780ed1d43906606c)) (.fork (leaf 0x1a625c49883) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc3582f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba3346584d)) (.fork (leaf 0xd219431845) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822844f821) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1e639471863)) (.fork (leaf 0x1021e43a859) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ea2f45c8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 118 [117, 120, 114, 126, 102, 54] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xc21642b819) (leaf 0xc658523e))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23a472869)) (.fork (leaf 0x12223c46889) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1b435865) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x15222414809)) (.fork (leaf 0x1762b45588b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b232462889)) (.fork (leaf 0xd619431843) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4d88f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ea1d432855) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee39c5b8a7)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2023045e8a1)) (.fork (leaf 0xfa1742d84d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16e27c4c897) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1e61d439863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xea1942a845)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ca1b432825) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x2023f470881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15224444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xb215c29847) (leaf 0x11b806))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c638a7)) (.fork (leaf 0x19226444809) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c234466891)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023c460881)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x19631461883)) (.fork (leaf 0xfa1742d81d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f63cc71873)) (.fork (leaf 0x16e27c4b893) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1e61dc39863) (leaf 0x133836))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xba16c2684b)) (.fork (leaf 0x1822c4578ad) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b21642b849) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d239464869)) (.fork (leaf 0x1a224447889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1da1b435865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xba1340e80d)) (.fork (leaf 0x1762bc5588b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1d234464889)) (.fork (leaf 0xe619431843) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21dc39837) (leaf 0x115623444))) (.fork (.fork (leaf 0xe615429843) (leaf 0x17e2ec578ab)) (leaf 0x1e62dc598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 43 [44, 41, 35] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x17e2f45d8b3)) (.fork (leaf 0xee15c23817) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xde1ac3182b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x79072)) (.fork (leaf 0x1722a453889) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca35462845)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722844c889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1d439835) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f44087d)) (.fork (leaf 0x1101b1) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1822fc5789f)) (.fork (leaf 0x1b616c2581b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23bc738af)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1bc3584f) (leaf 0x105603262))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a23344684d)) (.fork (leaf 0xea19431845) (leaf 0xeadce252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1101a1) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x102a03) (leaf 0x138840))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1d239c728e3)) (leaf 0x1722d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 43 [35, 59, 11] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ae1642b847) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x19623c45883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ae35469893)) (.fork (leaf 0xe21a432849) (leaf 0x12d82a))) (.fork (.fork (leaf 0x103145) (leaf 0x5702e)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1742681d) (leaf 0x12581a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x110197) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1f636c6985b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xee1cc2b853)) (.fork (leaf 0x1822c457831) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1b61742d853) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1da3946686d)) (.fork (leaf 0x12e25449883) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1da1b42682d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba16c0e81b)) (.fork (leaf 0x17a2c45682d) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1131cb)) (.fork (leaf 0xe61ac31823) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1c22844f899) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ce394718c3)) (.fork (leaf 0xee19c2b837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1da394668c5)) (leaf 0x1ea2d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(bitC h 36 1 3 (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1762cc5583b)) (.fork (leaf 0xc21642b855) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e23a473869)) (.fork (leaf 0x15e27c4780f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba3646a895)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12620c09803)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19231c62889)) (.fork (leaf 0xd619c32863) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17627c4d81b) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21d42a835) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x17e2ec4f89b)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xc21742d84d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63d4798d3)) (.fork (leaf 0x114195) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1181d9)) (.fork (leaf 0x1021c434851) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e29c4782f) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd219422825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc7e881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18622c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb355f2bc)) (leaf 0x1ea2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xbe1642b817) (leaf 0xb956b236))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1ee39c718a7)) (.fork (leaf 0x15623445883) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1a233448851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x7)) (.fork (leaf 0x1161a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x19a324628c3)) (.fork (leaf 0xba1542681d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x16e27c4b817) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be36c6585b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb215c2a853)) (.fork (leaf 0x1822c4578a9) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1822f45d8b5)) (.fork (leaf 0xc21642a849) (leaf 0x120890))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23b4668ad)) (.fork (leaf 0x16228448889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1b235c63897)) (.fork (leaf 0x1da1b43584d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xba1540e815)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b63346588b)) (.fork (leaf 0xd619c31823) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846c8a1)) (.fork (leaf 0xee1cc33857) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x17e2ec5b8b3)) (leaf 0x3643c85b0b416628849032))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2ec598ab)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d239c728c9)) (.fork (leaf 0x15e2444788b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e636c698c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x640a813024043084)) (.fork (leaf 0x1722c454889) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1021842c851) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x2023c4748d1)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23646a899)) (.fork (leaf 0xde19c2782f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x720dc1a833)) (.fork (leaf 0x1de2fc588af) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3746684d)) (.fork (leaf 0x1ca19431825) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023f4768bd)) (.fork (leaf 0x16629c51883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1021fc3783f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xb155b2b4)) (leaf 0x17a2d452835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f22e45b899)) (.fork (leaf 0xae14c23817) (leaf 0x11d80a))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19a2b44688b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1b635469853)) (.fork (leaf 0xde1b43582b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x6704e)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ca354648c5)) (.fork (leaf 0xbe16c2b84f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b22644b889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf21d439855) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xea1cc32863)) (.fork (leaf 0x1622b454831) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1161bd)) (.fork (leaf 0x1b617c2d81b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3d83f0780ed1d43305606c)) (.fork (leaf 0x16625c49883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc3584f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xea1941a825)) (.fork (leaf 0x1da2f45682d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19a32c6284d)) (.fork (leaf 0x10c163) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c48821) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021e43b839) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(bitC h 29 1 4 (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 118 [117, 120, 126, 102, 86, 54] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1b21642b855) (leaf 0x11f88e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d239c54869)) (.fork (leaf 0x11718f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe21b43582d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1322240c809)) (.fork (leaf 0x1762b4558a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1a232462889)) (.fork (leaf 0xe61ac32863) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x14227c4d897) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c237c6b89f)) (.fork (leaf 0xea1942a835) (leaf 0x114621440))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1de39c578a7)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x2023045e8b9)) (.fork (leaf 0xba16c2a81d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16e2644b893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba36c6985b)) (.fork (leaf 0xea1cc31833) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xda19426845)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1ca1b432845) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xca15422843) (leaf 0x2023f47c881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3a473867)) (.fork (leaf 0x13224444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb5563234)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xbe1642b847) (leaf 0xb8569236))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x11e23445883) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e234466891)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x5)) (.fork (leaf 0x10f1a5) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c632c61883)) (.fork (leaf 0xc21742a84d) (leaf 0x124898))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1e638c59873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6985b)) (.fork (leaf 0x1e61cc31853) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b21e42c857) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16224446889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1b43582d) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd613425843) (leaf 0xde13c1780f)) (.fork (leaf 0x15e2ac4582b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe61ac33863) (leaf 0x128820))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x2023846f8a1)) (.fork (leaf 0xfe1dc39857) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 43 [44, 47, 35] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [87, 69, 21] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x17a2ec5983b)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a4738e5)) (.fork (leaf 0x11318d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e635c698c3)) (.fork (leaf 0xd618c2582b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x610a212422843084)) (.fork (leaf 0x1622a452889) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce324638c3)) (.fork (leaf 0x10aa13) (leaf 0x12689c))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b22e44c889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xea1cc32835) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1da3345688d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x122894))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1de39c5786f)) (.fork (leaf 0x1aa2644a893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f23646a8c9)) (.fork (leaf 0xde1ac2782f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1622b41882d)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x19a3144684d)) (.fork (leaf 0xca18c22825) (leaf 0x12a824))) (.fork (.fork (leaf 0xa611421803) (leaf 0x110a1f)) (.fork (leaf 0x16629451883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1ee3cc738e3)) (leaf 0x1ea2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(conC h 4 (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee39c638a7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21a432829) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x109145) (leaf 0x5d03a)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1aa334648c5)) (.fork (leaf 0xc217c2d84f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422644b889) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f636c6589b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x20238440861)) (.fork (leaf 0x1622bc48831) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x17a2ec5683d)) (.fork (leaf 0xbe16c2981b) (leaf 0x121812))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16625449883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x10216d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xda19416825)) (.fork (leaf 0x17a2b45282d) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba344668cb)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1822844f891) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ce39471863)) (.fork (leaf 0x106a0b) (leaf 0x1378be))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee39c6b8c7)) (leaf 0x16a2cc4a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1762ac4d83b)) (.fork (leaf 0xf21642b855) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1f23a473869)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b235462895)) (.fork (leaf 0xe21b435865) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb214424809) (leaf 0x18620c21803)) (.fork (leaf 0x15e2b45588b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1b232463889)) (.fork (leaf 0xce19431843) (leaf 0x12781e))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x10e1dd)) (.fork (leaf 0xfa1d432835) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1da394568a5)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xba16c2a84d) (leaf 0x123896))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x117195) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f63746d8d3)) (.fork (leaf 0xee1d439863) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x102121) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ca1d436865) (leaf 0x12b826))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x18624c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb4561234)) (leaf 0x1722dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 0 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xee1642b847) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13623c45883) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ae354698c3)) (.fork (leaf 0xd219c32829) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x4f01e)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ca324628c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1f636c698cb)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc54831) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xf21642a849) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a22c448889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3646b897)) (.fork (leaf 0xda1942682d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xee15c1b817)) (.fork (leaf 0x17a2c45688d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3943a86d0ce19832c6104a)) (.fork (leaf 0xe619c31823) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10413f) (leaf 0x2023e47b8e9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xee1cc2b837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1f63cc5d8b3)) (leaf 0x1161b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 101 [102, 103, 97, 109, 117, 37] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1d239c72869)) (.fork (leaf 0x15e27c4788b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1aa34c62855)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22e454889) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1101c7)) (.fork (leaf 0x10218428821) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21d432855) (leaf 0x13583a))) (.fork (.fork (leaf 0x102151) (leaf 0x1be35c4f897)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10e195) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b23544c859)) (.fork (leaf 0x1021c437831) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea1cc1a833)) (.fork (leaf 0x15e2ac4782f) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xda1a432845) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc7b8df)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x12622c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb255d2b8)) (leaf 0x1ea2f45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1722d454839)) (.fork (leaf 0x1ae1dc2b853) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2b44680d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e635469893)) (.fork (leaf 0xda1ac3182b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x72064)) (.fork (leaf 0x1ce2dc53827) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa33462845)) (.fork (leaf 0xfe17c2d84f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1722644a889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xfa1d439865) (leaf 0x110619268))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023c440871)) (.fork (leaf 0x1622b448831) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1b616c2984b) (leaf 0xce595242))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1131ed)) (.fork (leaf 0x16626c49883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac3384f) (leaf 0x131832))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x620bc1682b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da3346584d)) (.fork (leaf 0xd219431825) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1c22844f821) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e434839) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2e45a835))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 43 [41, 59, 107] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b21842c857) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14224447889) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xda1ac3284d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x19222424809)) (.fork (leaf 0x1762b45582b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1d232462889)) (.fork (leaf 0xd619431823) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ea1d432835) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1622bc568ab)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x202304588a1)) (.fork (leaf 0xba16c2681d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1e61d439853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbe15c27847)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ca1d432825) (leaf 0xf15db256))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x2023f460881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19224444809) (leaf 0x13a844))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb6565234)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14a2198c8a1163d0bb609c82ed03590c4e1898b1485db2c64176819f11dd0cbe1fc8b7d07f50bb609c82ec865b1cd442f87830ef90cae3c18787165d0ca679285111e4d0c7e7b485bd1ed5070e7bc81c31ef50c5e3e487c703510c561658a8a86272b0438d87fa86231f143e181a8861f2e44233430d962a20145e687fc86131dd45df877685e32c443af8bbf0eb90bb60cd81ac85d70ec423642e9913a2a944f442e794a22c7a172cb150f7e2b043fd42e3925606a216fc38d16350b763df8b2285b7070c2f0411f823e1c0458f42b9869a0ae216ccb110c3a1e143b342d7962a2b0c3fd42d583661edc37986ee85a72aac54642cf887210d40d542cd96462a4c5f08a8e8597277c4f081a88577256415d42c1934e268459742bb92ba06b215cc347034d0ac638b89e10ddd0aae589877f17761de2154c89b145627aa150c4c113ba2c7a14bcb1d127a066c4a04293877e0eec0d3428587260e640d5427f9f363eaa0ecc1d91bf909e60ec8dfa84ef07646fc427583b237da135c1d91be903ae0758d1084c303ac687425f81d6343212ec0eb1a1509360758d0883a30744681424983a23402123c1d119fd09160e88cfc8487074467d41d583aa3392120c1d519c508fe0ea8ce0847b075466f423b83aa337211cc201191d08de1008c8c8447080464542218402322210fc0e718d907e60fc8c5c843707e462d41fb83f6313a102c1fb1899078661f820503c230c210cc2051859085e5848704842b2c343464213961219b2108cb090c45015e5858056841f0c244518b1e841b1ac4571884884170f2c0d34209962615a4103c7110ef9080e58d855f064e0e120fec7810df21d920fac6d70db22cba0f7ce0f1c22078e1948b1a83b337c40008df2812b1a2c04a8b1483ab33640d98cda83a333dc67c81378e3a2c4c09b871f1629072e6738b5919d105be6898d1502c305840b78b110e722c4a075cd050372341a005c00b196e3312005c20701d6080464881ed190607f463981f918c607540e881d903c607bc0e5800b1f523e9c5f9400b801630020e5c1cb181d07be0f78c1883c7078c61341d983b230da0e8c1d1188d07560fa8c5481d708040f680e703f207ec6518ca5192a323c63f8c8118ee31bc62e8c4f040607840ea8c2f186230ac60f80eb1839080e61f82031875081e6538cb4840b081460d81af183908160ea8c1e84071afc5874201990a06d464341ed81ce07f463840e78402080c0f681e103aa31046218c3b185e30c46158c1f01ce3072101c1fb18a108060fc8c5e83fb07f40fd81f518a507f60fc8c6083f731240018c4a83f3315c0d88c5883eb07440f68c4483a307640e88c3483b3078c0ec8c2483c707bc0f18c1683df07bc0fa8fa71f4a2fc20fac00b17fd07be0e58c0c83db07440f08c3283a307640e88c2283b3078c0ec8c1483c7078c0f68fa51f462fba0f6c00b17f9078e0e58c0a83c307440ea8c2083a307640e88c1283b307640f08fa31f422fb20f0c00b17f507660e58c0883ab074460881d503b23e7c7ce8be883b3002c5fb41d5839630120e8c1d103aa3e847cf8bea83ab002c5fc41d1980e072e5858c0280172c1c5fa400980122e9400541c780122e8c00541c380122e8400541c180122e7c00541bd80122e5c005400780122ddc0054005800a2cfc00341b9800a2cf400341b5800a2cec0034003800a2ce4003400180022cdc00141b380022cd400141b180022ccc00141af80022cc400141ad961a2c2459541ab96162c1c59441a996122c3459341a7960e2c2c59241a595a2002a0d1c8c5000d06864618006833f2304003419d917e001a0cdc8bd000d066645c8006831f22dc003417b916a001a0bcc8b3000d05ce443800282cb221400141578e5e001a0a7c72d000d0536395800682971ca400341498e4a001a0a3c723000d0516390800682871bb400141418dce000a09fc6a7000d04f6352800682771a8c00341398d42001a09ac69f000d04c634e8006825f1a6c003412b8d32001a094c697000d049634a80068247197c00141218cae000a082c6550005040e32980028203193400340ff8c92001a07ec645000d03ee321800681f3190400340f78c7e001a07ac615000503ce309800281e3183400140eb8c12000a073c6070005039600386050009035e00386030009035600386010009033600385ff0009032600385fd0009031e00385fb0009031600185f90001030e00185f70001030600185f5000102f600185f3000102a600185f10001029e00185ef000102962ef8008814712bc00440a18952002204fc3370009027619a800481370ccc00240998662001204bc2ed000102361758000810b0ba4000407585ce0002039c2e5000101c6171800080df0524002406d828e0012035c145000901a60a1800480cf04fc002406582760012031c0fb00010186054800480bf0294002405d8146001202dc0a10009014e04f8004809f026c002404b81320012024c0970009011e0368004807301ac002402f80ca0012016c063000900ae03080048053017c002402780ba0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x6cc158447d88fa2c822c3c28b16c60a3a1b4c369161d0b564f082d4865b0cb458940ab836a02aa2c2c7791625160e3bf8b128b03200c58a457f90022c522bec7fd162915ee3be8b128af31d9c58843f587ea2c722bbc001111115d64f58b1e8ae700144634571838e179a2b7c943163915b649f8b1c85df00041774215812a08522b5c941163915a600186508acb23e458c456191ee2c62280c501163d041e0d9810687e70fcc58e43f787ee2c721fcc3f916390ff61fe8b1c896306f425843fb87f62c722aec1b90e6115660d8807686db0db458c4031835e00c2283c507163d140e2818b1e8a0b141458f418b83162c420c2c185162106060c08b10830f061c588418983122c42298c531164114ae2958b208a5f14bc590452d8a5a2c82170c1b30ddd092e1258b14800f001c170424f849e2c521c3c38716350dce1b98b1886df0dbc58c45578a662c822aac9ef163d154e3b18b108aa31d94588454d93e22c7a2a1c8f1163114a60e38aec8a4f23d458c438f871e2c6a1c2c385163514865478b228a3f2a4c591451d95162c8a28cc9e7163d144654a8b228a1f2a44591450d951a2c8a27fc6cb161d13ee0d8866289d31b3c58744e18d8a2c3a26ec6cd161d08fe3638b0e84471b245874045801217b2021c04500862c6430f8b1083f708fc1118cd1194e32dc65d8cab03f602de64980b71929088e65b82228307060c588435186a20d640d344d996462b043df841e89ab12144d2846889a72b8c23244d19a921e246a542e985d22c7a267c4bf034d081e5898781040d051658982ab028a1e140d644cd92c625ac597447788ee30f2111c223197d0c7e18f8f6e898f0c7c7b6445b88b631a222cc45918f113160ad81630415130e58e889d136624f225dc7771625020605c81f3010112d61158b5b045d12be58e847f090a2c64256c89d12890efe731839b1cc902060d883bf010112ae6cc88111b3512a675a895f1d6d026658c836d01320dba253c79703b606b4252c005035512866eb82c71ba9127e6d38da91b32366c6c68b751b09124e3fd8b1488df11945a9846e86eb15a458d437196320dd45a18370890f0ec4235447d8a622e14294443781c22d0c06e42d7962a1a2416b44338ace055429a43d78c3623c2163c2c7162a21cc587438b85460a2a11bc6890d89087e589871b07ad08060af828a83db04741ed41d596220474156818281fb2c6407e810111dd07461c58b1a823f06bc30b411d823a047c58841cb962a1c4c40587fe81d7246448a81a881cf10dc2198b2c817f398c1d58e648017072c23e80eb03a207e467a81d5046e087c00580e703da080466a8cd7194e121c6498cc7017e3192243cc6d1902121c64a8cc918ee1aec5874487991e31f46468ca1196232dc660421f843e32746538cae846f329c11b8cb11986002c66b447d82de347a0e5cd331a6211f469081cb1a4511f60fc8cf104920984120c16f1a3907e6120847d0446330c0fc8237196511f66698223196e32fa111c1f9194e32ba0fdc1e1193107e60f0821f193d0786111847d090e07e40fd847703c1121e22d8c6a88fb116463d4477963611dc5878c3b0c6630e223bcb131876015461c44739bc6001c6f2446d9c3a001470f4463963638ac1ab8e2c88c33b9419c8ee688bf118422f8b1f1e82294c79f44619632118422f8b1f1e7e29547a0446196223cfc2a98f4088bf3cfc1ec8f40863f0c7c7b584131ed10c7e58f831f164511767c581c71f1908e67c980091f2908de10f8ca1047211640f68c7e843f08dc22e845b043d117622c8c7c88b731940458c6688b331d404a8c7685cb2c5438d886505c90206040807688af06d40d5445586420d44177444d9646245c20844458e221dea21ecb1d08462f744a1443b963e27b45ea89ee884724ec58e414596260f5c0a28778884302440d5441f96462a2c5ee8a9284170f1c105425184a22c5220dc413163d106643486c4882f1d84588441588fe2c62209caa9164507ae0f481eb034d104655289d11529103e12a8115045d10362d982590455102e0f580768813143428781aa880702b405881a688032c6c19c838e87e3240448581ac87df2c7444e89a5122e2a941f5435b96420d6c58d4129961e1b2409486c487db0a141b743eb927a2c721f4c9e9163d0f9e12b81aa87cb022406c43e39e4a28bc79343e192d225bc0d643db84522d2411643d98a862c821ebc77516250f565908531171214aa150c2a10a550b8e49682e287a723240d443d19ee217547b9431f9ed23dac18f8aad16390f3e40b8813165d0e261c48b1a866f270419b43c99a9e35921e2cd9904b6366a1e1c89112850ef64a28b1c8773299c1bc43b5824205040d443a9962a21c434187c506250e361bc8b1e870716c411643818e760df637a86ee866f21d419b4379964214a45cc852c86672c842af83328413159c104436b8a522c821b4c12502621b2a0e0cf5303823d521b3cb7105150d9675a843b1d6d0d8e7928f27147228ec0d64361951e2f3c54a434b88d22e342324095812a2c3a1a3ce871d390d0e77881bd1de50cee7ba833a867b0ec458e41c383863dfa19dc1c31ef90cbe1978b1c8673129458d42d58e661c5c16a433795ba2bc219acabd15722cba0d0cb19033a06844774331851a2db4144417b963205e40bd88ee86170c2c19843338966)) (q (ReplayFast.packedGroup 6 0x3ada32bc11b0a09051e2bf8147092519561de813907d5194e1aa834f034d19460f881f3034d193e6a4878f1a9519366ff830b1c01192e76c84911db519266ff820f1c0118f609f857e8bc32b0c34482d7028e15fa07cc0f90af5173e2e785e10bae3b442ec82770c79191e5d385608c272c54405861281df332466380e901de06aa322cead1d8101e603c85588c873b04768464196420d4c311463f9bfe0c1c700415380a2054a233c47b08cd18f62ed8f0502023c4431dcf1d1e5508fe0b68b128203118422c81c3098e090419d826081f703ec080823e8c7320340d6463785922cb231acd771b1918c630d81a88c570fa40a5854c8c53055c0a4858081ff150c07f85648c4f2c840af8625964215041ea44338a8210ca311cb2102da159c1b546218ab614dc2ab461f85360af414745bf962a1c6c3448ac90925106e2df841a8bf72c7c2f985fa8c3302bc05981a6860f083c1838b1c8c2f2c642a4804106d918560d48609023d184e3898580861b02541864611812a1382307c84f0e6a21220c5cb11030a2d5c0c5460d963a0c0c21a83fc8c1705d40bb820a80c7102c0f581a700c6089a304c7430e8206a2303c15b034d181616182948c071cf439d81a8866b2c4c15587870f060cd2300c61b023d17fe01a83e488170f2c057840a86e70dbc5bd8372827704ac09d84fe86fb1cec1be45fd963a22742d045fb963e15342aa88990dfa06b22fcc9d313aa06a22fbc8930aed17d614f80b503ce0a522f9ca2b145a06b22c4c6790b1117c6553850c84a307cc0f885e4849f2c541278b4f04a1104e209850c899f12f426743e5855a0f920a9c0350166054c0184325864a0bba2f7c867162917b617d82ee837706dc0dd81aa8b7b239447583e88817024c03e840a8827104c2de8b1e8bd72c44156810f030517a64e882a10a7e2c7a2f3c6a909f5124624889b3163917961ae835f034d178e0218173134a03640448b1c891b27644ed81a882e705cc4d4848d163905ce4d68b1882cb05940b98a1a841f083c44f8b188bc33b0476183651d523a2c74a42fd85f60bf42d0cb1d134a0faa2cfce911d5516767488ea48b3738fc72944739c7e3962231c47308c516666cf8db48b2f367c6dd4595848636222c9cd731b11129e6b98d8e847708ec6b2407f80fe3502250cd271a8111de03f8d3a88db349c69d426b848e168475d4247848e167c7534247848e167474942478442166c740422184421284735422183de11b472a41ef83de0884123826b1c0d07be0f78e40844311dc11085991b9911de22f85971b6d117e12685951b41093612185931b15090e12184771ae9090e11d845f1acd08ee0b7824d1aa105be03f82431a7901fe11d816f1a5101de0d880ad00fe07fc03b445d8f1e074c25343818366276c3e3838088b721e433b43af938a18a218fcae50cdd08662f183ae83c3078465d821908ba333a11dc1e10476116c65e41c183820c7a230c461063d177e7908f308bbb3c8c79745db9e423cba2eccf071e29175e76a82788b9f3acc76345cd9d623b1a2e5ceb31d8917267588ec48b8f3a1c74f45c39cbe39d22e0ce611ced16d613a8e4a83b337040ec45af9b8607622d6cd971b5516ae6ca8daa8b53365c6d645a79ada35fa005c00b1ab916960058d5a83c316940f08c9a8b4b325c65642399f0608e2130cf81047109267c18f8684833e047c341f983f2351210dc1f91a85002e0fc800b1a8d07ee10d8d2a83f316941208261049207ec0fc8cf28b4b086c69745a3843634b211ccf850471070e7bb81c2863f3d9418f44c79ec2131a0e0cf3d0381118679d81c088b33cdc22c42799dc609e213bcee104ed0d0e76f834308c23baa1a1c3431ded1686751859f9d1e167673e859b9cce1286728846d83de38f213ace0d04e9097e705825e84bb382412e44639c0a091a0f7c26b08c611b470181ef1c2511b62368e2088c7118c71741d99ba60762122cdd1048908f66e7823c88e7372c110426b8b3209ac2398dc909423762239c4731bcd16666d985979b3a16566c385939ae211de6b1845f9a9a093669c824382de349211dcccd043105be22e816f049a090c6758ccb047505be0b78d1688bb32e422dcc9719510816615820484ff30a4102423984fe08e422e8f90847308e47cc427f84fe116c22e8f8e88b708e47cb41c183823d4422f8f46838307047ad445988b23d3c22f8f4488b307047ac427984f21184777427986863bea13bc27708c23bb213bc3431df109d613a827703de386a13bc46d1c5109d62318e3684bf097c13a81ef1c3109d62368e2684bf118c71a425d84ba097c0f78e1684bf11b4712425d88c638ca123c24704ba07bc70a425d88da388a123c4631c6107660ec824709423782123c4731bdd091613c82450942377a122c4731bd908f613b823d0942377211ec4731bd5088613a82210942376a110c4731bd1086e10d825f03f633bc123421b82de346a10cc21904ba091411e8cec843305bc68c42058442116422d821b040a086423b44c18982275c58f45919e920dd47a5458f9db6120476c458d82be0e2a257c47b095d162e23d8b1d154a12ba2c4c1b10cce198a222cb130f02111222ac1b100fa01da15bc00108a9071e0e382b70bcd0df60d9837c882306c40498076881706c4205433788222c8a004c009066d07f60fe8b108563) (ReplayFast.packedGroup 6 0x30c2c8473786a2069c26787428d8f1b1c58f468d853e02d40b6860487770d3c1dd868c8e47106c39146a18e6e1a82359c2ad0d651af635e8b208cf719ec59146d78dae2c8a2f0c5e11629179e3d886690bcd1dce5918aa513a22a32299c3750a650aa61548b1e8e1b145c38642fb897a0ecc17d82b68dc31b8458e467983fe02e41e584108ccb1ec433c86650bcd0dce1b98b188427022c10944a18b4612823b7c01f00320b3a3b6cabf0a211dae26783d48ecf2aac28744c98992132c0d347658f6614323b1caa516451d8624685208ebf057c588475d913a2c623adcb21057214fc29547599da209da37ec6fd163d01460288030817702ec0d346fd8be61bf42ba4757833206b23aac29f0455156605c85588baf175c2ec463382de08ec1e481bf1a69015602a86331625013e024804f0455073e75e830b1d9a0d0a030cd49039e352a02fc05d00c208aa029c05300be08aa33bc7850ced1d4e43388488c87190c13b45f98bf2223c2bb47519cca398c1d28b1a87a7232c1e9435786ae2c6a02dc22700b608b23a7cb151b0612ac3a6cd8d1b450f9e12a83e68bff11ec05985fe8e932c7c37d83e88e8f02d42c3474596261e04387857a893f05dc006834d006e1cca1c4cda9093e360c6c6428985222d4414441d1963607445bf83888e870c841d985ec8e7f2afc19b432589920c9239cc2f706ed1cce0d3840300611b9e6cc86e71b35061658882a303091cc622382da8e1b14540d58a390e191cbe1078f108e5b02241f74723954a1c8a395cb7907f11ca658e83030e491c9e044808b0b4110a63c482aa860f10ac5bf842882d70c1c0b58b188e4b2c741fe8b4b07ed1c8e58e848b01120fe238ec71d163d1c865128bbb143d1c7e58f8aa513a21c762ba8bb70a991c4e3df8ac1152d1c46001844303550fb658c834107d90f0e58e89a507851c3600181ac8e13043c383c2ad044d1c160d482cb115623242bb47038d622c3a380caa7163d1ae635c82e281ff159407f819f03591bde560851c8d9b02d434546759626218c33a44dd8d2614b20edc3b1016a126c34c41d39a92352c0e981db0355088e5878223175a1372034c22700d208aa307c8690c1d015602a8b1a82bb05740c1431596462b0418a45f7996e07821f9cb1d0bee0fca325cb1d01121b342dd85f797160fd22e7c1b90359164624685f68b1f16442c7864b1ce63a1473685ce8203164408045d78b1e175a1a1c58f0685168e32485a288c718fc23141ef8c9218fc10281ef1cb1097631f825c88bf1924102845f1b75097e31f825e8b6b18fc2da421b8c92086a0fdc64903f501fe102864900fd07e632481f88b2b19241028594849b1924102824c848f081431f8649048d088610286490c7e088473f4477840a192423b46f1840a192422f8db484771924102823a82df1924102816e83c3192410281e08487192410282431b1d169e00585a688c3164423041c18b22070222cc59108b1176632585d884ef163c13b42798b1e3b5c13c430b8c963c0a107c64b1e0905ae107830b163904ce0998106805f060c017818882cf059c0b581a68ddf11fc01646ed963a06a436c889107d51bae0ba8177034d1ba61e28da68dcf208440f81ac8dcb126c23246e396220a8c0af81828dc315b45e8856a8db3247448f81a88daf2b0433dcaa50cf515e65888579176e105a369cb210ace05c41b546d1806e0362367cb19006e0dca366cb1d011216ec1f9448788f6121a2c3c29f0b0d1b2e58a8ac10e361602364c11d0dfe08ba363c9d10be61552362c16d0d870b0c14846c1913606b2247cf25091e3c9a35fc2050c9205bc1e4823b09a234da35ec54902be0e5e2958b9d0a590e561ca83971659037e044808b07d5036e06d8b4901bd1aee0418257045d1ace08d86b28d6f010424583e48cb316ec32c46b38082153c0c646a7877e395c71c8e4285d711ec17546a586921a8e23f830f861e11a22d2c3390709002e32485a50d4a34d432686a300151a9610d800a8c9b06fc690464b96423bf42608efe8c93339c08e8ce88b231644590463f8c922c7431f864d1631163e2c7864b16311a8e0fd81f889f71aac34184fa8d431abc31786008d3f1344691469d962200d42a0804d8236060a019c04d006600c2247ca45148606b2244c489091e2cb234dc49508e1047e357862f023d06660cc8a228d3311ec23846978d561abc0d44695806a00c207bc4ff01ee1382349ca5307b11a3e5888a510dfe0bc21ecc3d9163d1a3617d832305dd0c261848b1280f3023c03c41998332286a345c2a302be0a32343cb2102be1504295468186a619fe24d846e8b072c4c3c0870f0b0501be03781aa8b9f3a0c74d8ead0b9d184e3098b148cf7274429046139582184a323c6470ac90e861d081aa83fb2c443c086f903fa2e9c2bc46778f0206b233ac7830b0919ce44685768cb3022432c41cd9a9207346a5467189a234dc23641e1994e078213fc04301b1081613f8043040919be7218e568cdb35243cd8d4a8ccf3c945228f26805b037401680d8837f35240df8d4a83773ad42248eb683172c440d581bb0076062a331c5d3064e10945ca8430829f2c4c3888a23029e15ea330cf0d1e35197e40e81ac81f32c4c10f871b01f119766a487971a95196e6b78d76829b2c4c58a870f0b0205342bd46598236089a1f0ceb507c2))) (q (q (ReplayFast.packedGroup 6 0x352a115c6690455212e736880c908f020c14246a3867e1a8a0fac1f50be5211623683c88f53010c020854284571ea427d422984522d541154843879235e2420c3c90b2510861d882cf084120fe24d8b1a907b3ad475b81bb0ac120467228e568ac325bc2b048019d521096736880d1d2908d6119823508491d3e5528810897718b425d414f81f2053a217cd491a96074c0da878e87a3395c1e8442b9af2360c3a78d8d10011086217842b063a10823abcdb90479015e02a80568c770c84177414f829e1d5a080c63b020120de44e8aa50ca920c60d183bc905719a414b4825806e00c2411c3bf1c71207e2418570903b120c596481b963211fc1b645cf892a173a40bc58f163d1d965918aab0ec91fd66cc87f51b3519ce45386728a07140c58f4145840e2c4c0d6862d028911de69a8477162510ee08e843a8d3f07dc3df828b053911de23b869e824304840d44815857a0a52409c1e70d891c4675a84431d6d1a7e1e4869f016d049e75a8eb703761c441f04109824e0422408c89d07d51fa658f889b0fd1203e2ea83368fe718b40d6478f8f1e1e5c0d647ad9b321fcc6cd46e9821e041a372c1b50359163e08d858e8d7f082c2324633879a245c37244c79d6a10fc75b433b898e0cea2c7c41b154a140205bc6e9016e18ca102c7ad0dd202dc10243d18f5a0f442c742758dd202dc35f410187a204020f7c6e9016e09d40f7445f816e1ba422f45c78f5a171a1a3c7ad068d01fe05b807e8b2b02dc3748594849b02dc374824c848f1eb437480b704ea091a23bc0b708ed1bc605b86e90de108ee05b86e9047505be05b816e83c302dc0f043c98dd20f22121c6e9016e090a2d3c6e90b4d002e374800b1ada36020e1c3d103850cee1e8833a901b1eb4741480b8dd235aa404c6e91ad1023e3d68e8480f7023c03d85588c73202c31c41118222041a402c127020d185e58c847f0c2d088637487ad016e393c1104803878a360a2fec41b0ffe0fca0a0cb1d163e22740a081a901d604842fe41418282050c1f448019b4a35bc2c947ff954a022458e45978b2e08f23fecb23154e1d920c1c54f03051fee08987ca808b128c02247f9913a192a084c109020d1d9e59189170ecd0f461e88f7115963dca1e8c3d116290e266c983888fef0fc458d855f06a60c9c24d838e8c13182443488488feb20441328b148fe709cc13781aa8dd3357c0fb8d608a0f2c546c28d910dd1140e2838b5b0a05093e09b824e8fdf0f9c25a47ed89222c6201fc03f07d91fae3978f1c8fd32c7c515854c8fcf12643c0460782c6181a3f2c59908c501de04983b700ed1f8e26786eb0a551c7658f8a2b0e3910b62168b4f085d1f8608d87bc8e43063c0d187208f7b0ab435d46df89362c6a182c48b06091b766648cc70dbe1b7459746238a9614b21adc35b0c462c6a2fbc0b70bed06766bc8d8d0f7905e60bc819d0e411f7e1858e5a8caf2c7c2a0865684d30a1413483948d432c74234846513660f341de464b963a26941de464991961a8231fc5490a59125e24b85cf88ea11a22dfcb1510e216fa182cb1d060a192a0aecb11006a05722b0c44312d2173a014cb11007600a40c043b3847a368c6dc42778766069a135c0430ac1081613a82770c9218fc102826b1d9d08f613a823c88c709d4231424584ea09122d7c2750b5d076613a81d8844309d411047db8fb62c723eecb1d01161f6e55583ea8b9f173c0d547d986320bba3ebc32116351f5614e86048fa72c8c55589110a411f461a9856706f10b4e591891705a51f3e2548ea08cb7369c1c484ab0cb51f3609c8937126603fa3e5c5bb044d13062608b208f832c842a4815f0a551e7e6a4879f1a951ef61e28da28a97152c3498b188f7321c438d8806817f398c73280bf07411ede0b989a50c2d183e57187b30c1d01ae03585068f6b18bc3be471395c61c4a3c0c25904a62cb237cce6307e239922aec6f910161e042ae42e18e320b823d8c3cd0a3909d66e382b51b8907e613a81f90f5e34fa0fcc1f91aad1ebe6a48d4b1a6e2da469a47ad9cf60f3473c470d9e4a1c3479347a7963e1bfc44e87a38a322f8c1f446db88362a941fc46d58daa1b6c0d645e383d2132c099456581120ab41138b6b0449149e58c85270bc615922f7c2c7052a0cc40f385ee8f431a2407b46a988e2120c23a8b2c86370c6c1774555963e15d45e9855480bf1aa435681a880a706ac1f38087009f014c02f804f01551e760b682948f37348c2508b111aa635540df8d3508d91e5605a82a306cf0d9c14647918ad61b84240c48116311e3614e865105151e2e44880eb0aed18160f386048b3b3af475f84a91d4216722a8c29f08060a2a036cb110f021bec2a8405b845a016c036828480ab0154587477f853e02d4145477d962621c410f477b816a1a92360cb1f154a17cc363871f0df61b022d6c9170b591de66cc826f1b350ff658e83fb169a0ff22d6caa50e8516a62d685a91b32366c6c88d8516ea360a3bbc9a5122e267a3bac011002e082c190849b08491d0e591850d179a14422eccae3051509e61e386e484bb09e42ec423d847a097210dc21b1aad09d60fc8d58841f083c789425f84be18fc13a8e4c8687097c724430b84be391a13bc343061502ee7698276817302e405d46b58d6a2c3a128c29f04a2089a37ec0c90df917e645385f88b23) (ReplayFast.packedGroup 6 0x90c0ce823c900f15242a582e91631200e5918ae3122e14323f3ca011e3114ee4d9847b01e9145629d852c88c7093428a43879b0a118a0c3c18716210b7e03e86f483a72c6c1c38b8905bd07366a48d4b03a62c442688b13039a223a37bcb230f7e1bda3a4c7bf0a391d0e0f985868e0f07dc2c3404d809a2c4234ecb11055a1a72253cac10cfa201a11ec5f70b4634fc428846d0792129c6b7824d047a200c2cb45798c3a15e20b4c35302d117462e88b1e8c871ac43214647963229441a743ab96462a941d5452980fa03820b4c1690c82130426c8b150a52102c25e86471732159c29642b39102013a11cc53d056608e237ac11b0e0d0eae246850c8743044c1ed437187560e82035c06b0a010b8616582e0814b13c405283da84cf2c641b8826707b612d408c88468c87219c32146d3963e226c38e4591862e1432294c64109822c7c29481690b222c5425b45918b221dea189c3c70625185e48b86168b930d1c2e446378fce0e3a1f4cb1f0dea27541f4426787260e6413343a387ce0e8c3c04529963e2c645288529134a22741eb8169164621f45918b1f113a11343b9871f13a227f42e383168a532c7c0b4867f16460f34552852909821d0c58a84b68a5319fc1e383cb11090afe42a852884db0afc31b426784da099a0b8c88901e905a63a4816916462f3c369868d097e05c410546d3879a2c7c36b8b15096d05a63a483530ace1b4c1b581690415154e3c285528e932c8c57183530cfd03fe58c889d154a0d3c07f861b091a1d222e8cab70ba11e9e52886ff05d10b4e59187b315c60b4a2e8cb1f14a21e9a022c5d10089228e59187b311432aac43d404f87ce013c0d5489f89f213d41ed45b796462a942db4899963e294437a89db05d103b61f380ed0f01224e0b68534911f07140d54529936214a2446c6b1137e0f4c3bb473f9646244439f452995b22a8429443d79632232c1eb48838c3211fc238464782e2220a138c647163109b6138826d03551166799845882af1a2415d88a9159225520a4cb1f0df6052428c404f8106013a0a4c14902ae15f2445c3e9076a0faa0e8c05503a1222658c8bdb123203ac1e983d683eb289c51481f48c7f055431f474d9aee1d343ab46718942214433887ba910f04d41e1488184aa2202442c5670da60dac441c169034d0b061608654910304641ed487f893611c243ec917079a19fa43dc50f17ce143243ccb2313a2136243bcda30489207e7548e45103d21d6344857e90e717cc2ba446b88ea1254235486f8ca21e723b3cb2315c61d9a1bac375164120fe00d8019003a062a404ce71011d1ed63f284ab10111d76588854116220a7441f463b8f6a2c4a1a7c75d0a8503e64e880f88333124c0cc858086270d3c31d40f9962a2b04589871b06261b2c07c819982560662292c52516462c8448b83cd0d022c6a41fc11b03111b8e588854102361b8a3e0cb2105721f0240bc7bf0a41163e5528816809b0ab402641999446066431481ac8a4b2c845918b15162221bc3df86d7163e15042c78ae30a4a2c445908b2310de2c543df86d7163e15042c78ae3055a1a7458d83d50d020f2c26745258a4a131441f846e8b1f2c8c3df86d7163e2b0426c850f0982163a437cb111642057c58a8b23016a1a7c36b8b1f0a8221ac436cb110546057c34e878c90d70d7425e852a90c719442a8481f9cae10922dbc48d0e8508e62db881e8387070c11c45a19122168234dc4750d3514562cb8515047903d632a80ff077903ce07980f50ef9218675e80ba90b3291c513854c909b057c3ca48498686396a28bc5170df1063e0c781ac8297152c2a485410a9a0fa40a580fe8c2f2a94389426196320d2430b42418482098236accc90daa331a41bc1e108d91b0e73887d082a30544361471393a21c4a253cd6f1aee129c42c480b9d5e3b02258c4750961075e6a481d71a9520266b7824d0fca200c231439588f6130a134c9a50c962eac2b7426784d2099c1ca47e3909a35223c5cd490f1e352a2fcc62d0b09171e46480c50f1516be05e80c30bf1127e008800f093d097e2d7825e83b3076412f45b58b5e16d2124c1d90b69070e0e182488483070c120408f811e171a3eac08f1d351f460478e988437086c40541f983f2202a122cdbf04891eee6aa88088bab2b2c2ea8b148d430d2c350474f8fc62c8238cc74f16391bf641b8b1c8c1f1ac4307468d8fa22c822d6c0d50df916462d68b2289af02f42c844b783ce1a32215c4c109ad08ae48c822a877712dc1dd437d8f76275438c837c842f047410b419d833a10aa132ccc9198e099407746f182a21f52231c6f108c5190e3d288488b33368c2cb45739d5e190a0cec5990339117e15d85f30ae606b211ec45f0479176e45489548203176c080480d8792129a2b9c8a9113615ca0c3c1891682061a331c49b0cc51e6e3cd88088dcf39bc40645998a2a368a0e5cbad0395145e0dc80be8a2b12ac6c244a58b32118a22bcf251e4e0d8c28b851508ad099600286d484c736646cd86e704ca098c252485f841e3c7214cc29905291666420859890bb348c5888b131a6e06fc422438b816a0e2a42dc6510529216621583c51b45215e75a8eb7087f10fc2238b2c83072c44020818290a736f4122456188921582428cd531011101616d840504951ba632886e8839f049c0e7484d88ba)) (q (ReplayFast.packedGroup 6 0x54658d815108fe0cfc05a830e838b2c546c283c50e150546251815103f607e465b81e10ce20e1c2da8d7d0cb635bc28387a5161e1adc65b81e10ce207ec0fc8d7d070e16d41c48d791a6e217423681c48d6f2c8c3078b11008202d459086e3163e234c35b8b1c8de72c546c184ab0e150b863d280c10e761bcc17044a382a207ec0fc8db104920e1c3388cb703c1054658d815106822c820a8cd230f6a168c0fc800b02a21f2c58d84a31a411f2e58988b71afa16a42da865b1ade2c8c3e5860f161d1f2e23f80b5061d0e1e0058d7d0b5105463da85a303f2002c6908d231b6209241c385a91afa22dc0f382a302a11ed665b81e0870f360c58a800b0b5616a42558d6f1af5093612683868e5304743d14709886e1fb406e45c78a9222f21c0c717070110ce21985c6870f1ed41c3443581121c2204ec09d163904d609281350afd027621a8728805f027401741118c0e044204ec09d0a010bfe58e83b105fd1c560108019053e0f9c04181e7096917ee0b5889d04c10b6624d848683fb2c4433b8735109e07f40d6861d05b2105c08e854b0a0116b658f8aa713a217ec0d68bd30b590c6e259835d05ea0c6a315c62b01e91b9e04487ca8b372b8c4098b208ae31b9c727859a88f32c54438871505ad08de58789bf046d0abe2dc82af08f215c23a0cb1f154a1d0246ac0b510fd1b46044848b053e1b42469c9d11005234626786248ecf2c8c1698be70ecd233e1658b22881b022420648cd96420d2435e48199032096c58a48c79d6a259475b48c59c9e2c6c2e085c310460c2a28ac55b0a2901460f981f10806069c1a8803500a10e7e1cf885491870b8c18a48c182d6150a456c65108a921d658d833906a611a22c7cac310e90a8658e8719154a22b20aac155054215044e88b1e8a6b149429a456b963a10f42b5816b0b1d22b645683ea81332c64020854908fe0d2404c48bf82be0d9a45ec6070a5922de5898d3509a222da2c9c65b10a511de23b85928c47188c59045c18b82393c72d48bb8bee11b245cc16b0add22de69f8850849f2c740738724843f0c2410f824e90d72c741de848110d51cb6045872c916b0d4c5904821857a0b1459647a38f462c7a3c4c1f70f7e0a42380c4bd16461c0416641dd83ba1e24588470f83ce0a7c147456d8ada1b84456470b9b22369a2aec70f0ab908de5878871046d19b66a48d4b0f261e6459745fd954a17f231fc4c10a55165e3cf866c8947128c590451f8f7e147a1fac41b0ffe0fd2251c567068218fa1d7c4a3165907460da8129050a0742108c70b075e084208fc8cb023d16562688b1089d701540e943998b2a0f142cb405387260e6402944e589ca13ac113406580ca0632210c49b0841060e588811b03050fde58e82cf07ed201620d81428c1b2c741d8860c8fb30bd43ec410d821a2012099c11302651fd66a58d491b32366c3fa882108b922ce2f989d10ae9124e48b8772860b0c1458e43fd87fa2c42095c5810256124a458cb2102da1a3213fc47b04fd22be328877e915b05ac13048658c36191a3fecb2313a21ff23c2c41b0b762c7448b81428d770d5c1a086bb1631105606680c7162219dc20b861d08291b96589862d0f0a0aaa336c66d0dca07323a9c7bf0ea50a961528570851b0b1c432828c9103152c1ea485b853a216a088c1a7099e04421d5cb23122e0eaa43dcb190a92010404c486f879a0ec436b8b1c90d715b404580d88d8f1b1c0d64627898227443138b1e90b30ec434c46bb8e7a180232cc1e71101171e0b48b1089972c84265836a836f0ab432c41179622045c0db818683c7078c4ef85c688ef17dc23b427583ce0a7c35d40b784ea02dc588413f827e04bc2be4615835218bc30a484787a6201e3408b1a8437086c6a481f903f6348c6908b671a95084602182108a7711fc29d417182e22c723cdc0b510dd118e1e988468477118c11e419d84760672028c01100a10b8605482e0810f021c58e44ed8a82201a052c4ed014918fe31f8b208e83216458f44fb90d62c821b0c36116450ac63a082b086ab24b427d42bf94ae0afa0a9c35502a5171e05e85c68ce319c43cd476d8eda2c8a282c01d0032073200fc023003e0732134c26916410ff602085ea85ff2c7417f843507f909a61a98b1a831309a458e402f8a0a00bc0c4402b871e00ac1c245fb963e274455385fa8e9f2c8429f874e908b27443b647498e922c8a2cec59d017511de23b88448b231644591414390f62c8a090c143024101a658e808907ea0fe4034809b009d0f2601682b2838b329c65b8b0f079209d46a48d4b0cda071413246c78df61b1a20ccb0f0c5e1ab420c406f8f662a9c28f402f805e01ba437c29f10dd021e043843907f122ae0fb87bf0f66103c58a4803954a200a40bcb231582205a454c41b0a3d0f6652a83d8914f2c842a5852a908b34d45898b111a42134442244fb8f8a13ea452c64905aa06a2447cb230f562b0416647f993a22c7a158c7c7056103fe58e8b19134a2c7c5528a510ff21bf407f488985fe0dda442c607005d00fe58c85490032006c01f4855873a1e02382c04703a50a9e4918704845b0a9c116472b855a0f9c027811507b501460b3805087ef2c7439583f68cb735dc2838d930cb507163c481c51625211e0d486970c01080e02a8202890326cc240419d8bee168c69f88511af2) (q (ReplayFast.packedGroup 6 0x3b2456c8f331b0a217455f8ea1194e11fc58c8e390b6a00c4332866b013d00c605286f90d6e225c78583bd12c2393c19a85c300aa0d1c0188695019e348466380b70486067443b8e4310920f42062c4bd097e02e401b86790dd60a7c1b340a3858605a4198402596461cec25e84bf01722c741a98633006e19e437584cf00660c3c24d805d0a5a158c0f382390bea0a7c2a882bd01ba176406c812d1146009405187ef063a074a01bc73b163a0d4c25e84bf0172032c1cc830f10fe082c01b89a51632127c367837f06f100de14f873b163a130425e84bf01720d4c0658399061e03440f3887f041600cc5878b230c66017424d8605052a17bc1b385d916260af41628735020212f425f80b906a6032c1cc860516260ee458785ef06ce1cd418786b103ce0a54162873b163a1304068887f041606bc0458b230c6612cc02e87c90f8e0c5c06280a5047204a425e84bf01720d4c1878399052a0b1415e8b2310fe082c39d8b1d093600dc0128b19025a078c44883d301a6074a094c03100aa0aac33a81290f0e27040a28b1d057e13341e1414584ce138c1b641018a1a083428e87851542071c159831d025a06f41ce84eb0669034e1d2827081a3087416983668197079c08082c316260b1415e82c701162c3c1a984bd097e02e424d84830196034c0688475028a14a4375414586ce0ee439a812d08ca0f2c399805506121df409b84bd097e02e41a9849b090611d423f8b19025a119410581af06ce2c3c591873b163a18cc0bc8b2d0f0205142e2824b013e02542f3417986a6156c1bc414587062cb43c08b5b09be1714202412d897a12fc05c8367098201741a984a30e2a14b4205855b099e0e0c5968781006604645ad84df0b8a0b6c22081aa820312f425f80b90196034c06882950a521baa062c29714e21c840bc856e81770d4c2b3889280bb02d402e8b0e8127079c14f870f019612d426988a280bb2e6424d835300ba11941a5860b163a024c16184330661024e0f38092814b2c4c43487350289024e1a9805d0b9e126c232860b079609e42a08b110a7a14dc3bf85f5014a0af41628821109e024a052c35300ba173c24d84650c162c4c1dc834b163a0f2c1e68469090a09e42a08b110a7e2c6429e85370a962e64591877f0bea0a7c4348735057a0b1441087810b8a16c4052861b0086024c55580bb011619ac118814509e2225c398886a8177121438c8b1d16222aac3ed809f052e05ac33281fc814b2c7458882bf0e6a0bc420b81ed0f061e1c55588a30d1e1fc41f582970f222b7c0b584cd03f9024e2d885c50a6e14f43c0829f0cb20e0c052811305b6069c2208033009d017629f8b1906a601740b989a5067a21fa02ec1e70a823484588853f1c722c6429e85370a962e64591849b06a61cec25b829f163a3a2c58986330c9201740498f1906d60ee43bf85f50bde17642b18cb70d62183c39a82bf057a1c541038857018a07ec2fb8d35116e1f2c2d48b130c1e35bc32d85b5078a134441b8843101a21dc18583471c9e1f7c39a86e5040e1c543588f331eba1f242c488050ee6329c0a2870d0a2e196478586c304ca172c11e8e431cae212c74a8eaf1d820974080872f01763af47548ea1157e26fc15d86850bb5031606283d303521ddc0f188911372270407a852708362a6c32c832b06e213ac2c240c596261cd4062871705621f1c2bd874b0c11024e5cc849b06a6146c0ba860b02ee0e645918485025a182c04981ff08a904b6375873706420c4c3ec8b1d005605ac27c84f50c66079c1f3829f07b61f74118409f890a11ec16a8b1d15561bb202ec3530666182c2af83270ba62e6424d835300560e3c02e849b06a611942e98b230abe0c9c29f8b1917320eec18d8313163a05ac27784f90c66142c09681ab012209d4331818880bb1bac04986790862017404f8409035604b4285403382ee00ca3d7c6790dd514a614f852889432c842f2868687cb11ec1f24373894221443dd87af1175059e0b3829f0c090a9601e837284cf1c5414f8b19054a1964133828506020dcc01e82b284ff022413f48d78fca073442048d3878a2112468c8510c9a078245fc9b91346267a45ec9f713fe15ea432c86516310e9e05a829487470e8c1d383e690ab214c46243a390aa0e8a446c4cd0ced21763da8506908b360c4204509914e14243114383965a1e041c14827962a36141e28d8d10ed200e14f81e7109e209c40282b283c3078442887bb0f5e20da3eac33f1a7e1eec45b8d23106d07662d381d883a3074458d407f867e01fa3e8ce730fa1170673987d4811f39cc047434386863972185c30b0b811fb61858e5c848b369412247579b4a1d5a10dc21b1af51f2e10d8d7c8017086c00541f983f235ea3dac1f91af917de0fc800a816f02dc6bc44a18bee12822d1c5f70b4507860f084a08d6f294435b43998c1621fa0cec19d07311e96571888c8b8f171c590461591a22c8202fc05f0c2908ee0ce823a8e770d4c0ed45158a2a2c82380c4c10e011c2e4228b228dff200c591406f80de2c8a1facaa507e904ce0f481328927124c59145a1858e025427440eb963a192407585a103511ade37f85f3113a2adc4f9467193a2205a2c9c9d1111d07662d481d889470b4c0ed8b1c88db0a8c45f4389899e1d6a0ecc59303b10e1e58a8d85078a16aa19fc1e10b45) (ReplayFast.packedGroup 6 0x8c6336896b0f150676727866e82f311145d4820680ff05bc6c28b1500fe05e40ce8db100de34d205bc5a300fe1ed42838d8502de02dc11887f510ed08ee106824483df08ec1268e4503dd055e06382ea81cb0334072815680f70f2c0f9807a81832c8c05480c082b3005c0ac82e08487027c19f824288733cb422c41c19e56070221bcf2b08b10c6e799831a867b202419e408f811e0cf21a3c347067910ce04785ca886315c474b4417898214aa135cb1904e209ac29386930bd50d461a88b2086b30d6458742b185622c6205dc7830f0e223203fc07f0175073e7548667039d102658e83b107ed0d2e2f2834a86cb3a841b2864487d72c8c1f5851c86e30dc4591440596462afc4e88aa512220d821f5cbe50a1d0f6658e8aa509590f46193802a879f126c35f43c391862c8a05bc0b71b190eee2fc82ba876f2c8c553859285d7035c3d582ea83972c543d58ac10396184a175c71b10e20baa1d2c55b0a6e155a14cc82105322cb20cccd4b0cba1da40cc43a3879e0f821cfc8190cbd0e7608981f1020d033e06783f6872f163c58a426584ca2c52116c2530459021e58e83b10b76021c30681aa87273aa41428424870f022c21e40c181821f0c18a437f855e18da152c2a503310d46375835106f106865898b1510e21c6c184862d033105ee0bd81a1143908167278204854b2c4c3cb84ba84cb1f0c23c41bb8d8606f405f82850f5a0eca093cd6f03761c4446b82a50ef2049a0a6c14d04c9091643b88d304890df62f282a2826705d4099437193a21bda100c29d040102ee2d180ba86db1f2c283436b811200b2120c2fd04810d664df87a082af26fc486815681cf2c74073848907f50d16225844f16590a5e7548297084901fe0f0864d00fd091e7868344840b091c75f8204841f083c2ee434f8e5e17721a2c72f1e3d0d0e7578ec2867b3ab42e6433b9d5a3b0a19ac5f70b550cae2fb85a8863b169c2d4431b9eba11820e0cf5d03810bf67ae833a85c3003c37441ed83da2c8a157c39f074500ce1ac803285470e5c590423d8a8e0aba099c4b90265087610e8b1a816f0dcc05b418b853e09fa03fc07f10a1059e1a385ca82bb121423f8864822f13041b5409d8726222203cc3d90a5d01be5918b2100de01e458f809d096e2c5204ec7b310de1a0458d407996362c840b6868c80df2c8c0378b1d0f661d9a037cb2100f201bc04e8b1f16462c840b68b0f047a0c6c58a407980f22c6a04ec2fd1642027405a84bd00ee059a04ecb21013a2c8c0378b1505c20bf442784c115c61bdc496892b0d72180c3a98b0e813b2c6c03cc0b504ed01be03783b116421a0458d406f80de2c4405a86f080df2c441518b230f661d9c5718b2105fa13040b68b15111e01bc560841b163e1ec4380809d016a2e6408b883f03160b3c39284e702ba133c328807886370a7c05a8604847b2b8c42786430e7a08f217ecb1b0c810bc61d882690d31002e005838685d718e425342d58c52146202ec05d0fc90ac61a282b085a7024421c8306856301042a782f910350aae24d82ea854b366c40c8d98817f008c01080be852f031c06480c4850f035c07280c4850b006400d80be850719c4591406f96462b04037423d86fa08f213dcb23157e1f4a13bc49b06a60d2a133c47b0c320d4c43f4265825606b2131c5711d29090e69f88d082f336140bc8b14847b0b8c55387128463210c413421f9096170210ec8490379011e721804682f3210c0bc420d908620320ffc6530cfd011e1a1804683fb17941bc41ed85961362037cb2313a201ba06ac0c901aa03942d641d39622069c303869c80cb045403241c7962a36141e284a4837b1b0c35387d083130f143a641799b1a056e1e283b2828b1cc42b7406d9622294403686770af206b2096c4a91d423aa2094cb210026003c0ad8614822f2c442a0811681c310dc070870900860d3a080c6f31ade196a06ece430fd9034e242846881a3391423940cf876e09da065c5f11645031637c8b19077e2c6a05fc0bf163502e658c81ab050a02e205dc373116e348a05cc47f0549028e26888371081027e69a87d480bb165c42040478fa2393c72b403186ea155a012c15f053a0a52003c0071622057c34e840b0c29001e00380250e760174591849b06a602d40188485090611d42ab852b0ac6156c305829f03ce102c3c086eb062605ac04f8b0f09360d4c05a802500ba14ac3058465006211fc58c8b230e762c7443e80bb16262aac0238092813f12d4045843d0c3e1e0435485c50b620e0c279873081270b5458e8aab01d6229404580010f5d011e0d886690dd600de17e8312806301740128353016a0e641ea400780ba00941a980b5000e0e641ea4007961e017401283d508fe2c6423a848300ba009405d8b130e6a21a4372848516461cec58e8353016a18cc24d860b04f60a0c143846509a6183c324855708160dd42b1855b0dd6081c3c0800106420c4c3ec84b50126087c18b816b01160154106843d03a6200c15d8047085a001c21f4025996e12f425f80b906a600dc33c84cf00661cec58e8b0f0dd600940518b13018a21a439a86e508ae0ee4591863309663c64260803103ce120c23a85f5053e0b1425a81790f0100c669a800b0faa0cfc3da85a9162621a439a82070dca134424281af1eba3a2c58e8aab05a6228c131881706c2))))) (q (q (q (ReplayFast.packedGroup 6 0x1cec58d4391897a1a1a1b6cb1102be22ba1b5c00d002a218a16ac2c710ce0a22070c08b01c10a5622f839b1635036614f80b501b10a0e318805e84d71fa4154854b03a9082612d839f162906ce58f86fb05a905c658c8b1f14a21e8c1f486fb02e1067e5918ac10e9105e60bc8b22833b157c265407982ea07c403c877e830f0cf40ce41799582147a0a8cb23154a1b643b04079961e2c6c0f88151016a0a7c0ba82950bde2c7403c889d16462a9424d868106a611a426a83cd092e120c37e80df05062c5425b82c5000e2c4c0bc8735014505e65918aa505062c540ba800b03e20a7c588810f045e14543c04151963a01e444e8b2313a22a940ba81b3053e245c30b86ff134a192c58a88330f9220b437e8b1b016a09a425b83d3000e028c588826f021e052c13581870a5a067c1ba82088147294437286c080f32c6c58c8e3b02a2002c6b78cb7067e07e45918b1d080a1dec30b81c5162a0f146c284b7013e18d443b830b15c60d24009800f002e05d413789d10e9e3c242fa82c503e202d403f844d1d420f8c74583bf02f2152429c85450146215c2cc85c91c9e011c33784251d52090478c855f00f105e658c8e3b02a2002c6b78cb7067e07e45918b1d080a1dec30b81c5162a0f146c284b7013e18d443b830b154a05d413789d10692004c00780170dfe2c4c3a786d31e1220b441986e51d420f8c745836b054605e478c86d507c2172472787df0d86090475484250cde1664653847686d70dd458d834106d501e600780131e321f9c26485e300f210ea1b5c1750a5909be588854907f90466005829f011204642dd86e7044a07dc0f3826e86cf2c842b3816d022d0d962dd87f911510d0e1d8868084df09bc1cb433d83c22c4c69a84d106850cee528875f11010cd639d8b1d10fa2a94286432b83ce0aca192cb1d08f60fca18dc00b03e210d2131cb191642057c34388a7163a2694131429b83e21fea13dc16b06ba0c92131cb1f16322274315423b9ade0cfc0fc809f0cb634d45898b111a42134441b823a848f043c30c80e284570ff415c41db86e618d46b7800a83970cd419584ab1ade07e2043cb1d06d6021a0d8c96112c61e2a026cb110a8201320c5c29f00fa0362013c039004d028e69a80a3162503261b2866f1d420322013c0270721034640880d1104610920abc0b50315012622484270096012407140d5831a031602a8428816f09a40ed407f85362052037c1e70efd002e5918b2100de2c6c39d8b1d06a6002c3d58ac10c4e21f4555852080df2c44587807f00de2c8a03fcb11161e01fc591406f80de2c4c0058263163e2c6c5908007039501fe005806f1626055c58d8b210e762c74555835310fa2b043d5887109361c6c05a867b0a422c7c260807f001601bc589815716362c8439d8b1d06a621f405a817702ea0a5c1e7847f045501fe2f483b916320c2426a862d0c5e06b441582ca806f148416683cd08cd002e5908b1b06a606c40af8b230c4e00dc19d8b1d155621f41b08b150f6609ec0038b1f0bf60d9c78c87670ef62c6406a80b5061e124437e80c5194e1e9c691874107c638e47848ab90eca2b6456f8ea11d923a2c0378d3500162c4c5878cb7013e0db42da86dd016e0c2c72787df0d86091c19e866f0636197403f43678a1228042a6433b8e762c820d8cb1116422c6c5918037162a01bc5898b0f0c1e06c4003877b0ba22c620d8cb2116361cec58e4093874a2c8201bcb23016a2c5401b829f06cd00de59080b5006e05d40bb8b1b06a60f3a01bcb15006e02d414f8366806f0cec58a8b21016a11b4588806f16262c6c39d8b1d1556245c2e8803701262c3a01bc177036219a437584cf006d0cee58a80b506760a7c1b3433b963211fc59080b516360a5e1a9839881930a5c064833a87132c8405680b107110e4e4a88ea0848f3a2c3618b1d011e109410f8247095215ca18dc3e1091e0c6a051cb111a42028a104cb130f1e161410487f286773a847458b1d0c8a0cec1c9883c869f2c4c438874507750a5e74580470cde3a2c58e864506760a5c1f04343906e056a017cb1f0a82046c017865686530ca4588426583ee20d42c6407380e6149211bcb15161e08dc1328696865318742a9422b95562c64589822b13be0d3c1a1854b06510d3e58c89a51192224407a4343962608ac43888c90ce61b940d6421f9d42087c19e82470eb20d9419d8e8b10010ca60b083d4845708ac452406f964201bc25b8b14863719143ac82478bae0702037cb230f56091c58e8b2102da01bc05a877f0e8607c42f2831b0dae18cc58d431b963e22c458d424186760902127cb19163a245c44c83d301fd04b6405812d0685039e044824f0b66039a123c247096e2c82123c247016a0b6458d4247962a0edc58f88b11635083e0e182471e320ca410742fd9646245c45042e1962a2c8c32482e085d719dc30e856885c30ea41e14287853a057c1d340318a7e00c431d424190c20902131ca2d0ab90436303810c824f3a2c0938b1c849b1bac1b3424184ba07063f5834f0381017621280bf050e093402e420f841e070621b81c10481070e42f85df0636098c0e14009957a0022131c2fd086e10e41318660824f191419d8127103d098e1f18f0a82b708340ad88450ead093605f82850f5909166c28b15078a0cd2068c0d104c5023e21987cf011d) (ReplayFast.packedGroup 6 0x11b4417883b15b22b7c26686a106720da4370887d1635020658e804b164602d400f8b13053e2c54560828d026a0c3c2408423025e18f201bc06116462c8401b801f16261344588804b047a057c23d831b011202d46a58d4903ba0a7c00581e70bea1594162840d045205f414c823301c60204050834a806f2c544e88021003e2c4c2688b11063602d4132847b01122c8c0058d49158200dc12885e502fa062a039c04b016a11ec1874061836a07345918aa50ffe2c7423d83b10135012e010804b15c62c8a025cb230042007c58984d116422c44025835d0445012e00f8b1309a22c840258b1d1622057c0308863080600d41f24061803e2c4c2688b21001e0db2025c04b003e2c4c2688b111642057c115869d0a82133c2958531016a11b4039886c80972c7c4e88b1f154a02d40108b21003e2c4c2688b1108da099458a8ac10599007e025801f011a130414f80211a9202d4591859b15c62c8458a87470e8605b456081f703e2179419882cd032e2a941c6404b8042012c0fb88350e8d012e02581b11641012e59180b5003e0234260829f1a92181458a8ac100961d1c115833103e2065c030804b0e8e07c41e6822b03fe2c6a030c521154a2c7c0fe8b208097007c0df8b11164205a458d401f80962c7423d80b5061e012c590835d06be007c3cd404b964212dc58a8b2315822c7405a805316320a7c13f816d011202342608d49004226044cc804b15c607dc0f881f306620b342f28197083613744608324803f2c7423d80b50112018400f8505090e0ec4167849507f216cc2dc826c811b190458d4053853e00846a481d516421dec0468b1f1646060c57184d104562c4c04b81d5053e023458f818309a22c4c0108b210ef62c8c571834d00a5025e267847d0eb6064c1ce408d96421dec0ea802116462b8c046800f002e22ba046cb2300420a7c590877b15c6075411582b901f2204c58a8ac11a92352c0df8b110f3e014c4318b0f13a207240308be1003e141408386b50712033c0fb878905aa06540cb82c908fa14b43118097011a02142a285a501ce074436040cf9646148433d841b0ffe033c58e4107964627441988707032e148433d847d08361ffc04b83f681cf039c58e40f983aa0084590877b16462b8c1158b1309a22c44083854904ca11b434581f50b8e1af431f8b15058e0dd4560871b033203e2115c01306d5075659081b182be05b42ca8b12820f2c440af854907fa008405684030456088a029cd49016220940ca833080970a7c01080b50bb22c8a010cb211636041c58984d116220d1401082c30c4e2c8a010cd4b1a92041c58981dd09a22c440eb83450042012c0d8815f0efe014c58a844d000e2c7a0d8c15f00160a7405a877f06a6125c1438053162a0b140d18337163d068e08d82390705014e5918627033d012e1a2835310fa2c8a010cb23020e2c4c2688b1102be002c1a2829d003e14145608b1503ce012c20d8aa5009e2c7c010869d05be08c2025c35315822c540258b19068a06c4029834510fa079c58c810716261344588800b053a075c6a58d4903ba193c32e8287058a001c58f889d03aa0ef437e87e3035a09d40d1811d13a215d2029cabf068a012c58c8ac1162a001c58f8107162606c443e85d509a22c440af864f0cba007c282842111aa01e437e820b035a00d40294231899e00ba0eac40d091106c624089a5016a0c3a025c47f0095027658f889b106215d2025c10716261344588854902be09bc1a0829d03062c7c025804103aa0d146a58d49013a008443d845d16462744552887d0b7a1bf20c8c1b1046102760838b1309a22c440af829d030601041a2842f1646014e58f89d1154a09aa025c1071626134458880410baa002c1a2829d0c9e197400f848b013a07340da804b052a0b4c1e083df065e014c0c842d38baa0b4c17f404b8ede122c04483770e720f7420180e300961cfc183419183222c8a04dc6db01360fd21a2c34516410d9658a871b10e219f42be400994ca0022197c32f16450d1658e873b16350cbe0fb81e703220faa0cdc1a30336146217fcb2315822c52083c10716410bce18785cf10390b0e59181f703ce107c0c8cac1162905e6181834507fd041e1cc8b1d08f614141cc8b1d003e0b3c0448b23020e07dc0f38b1515820d941d883f8820f0e6458e80890a0a007c1678b23020e0a7c0b681bf162205e41cc83b1163905e61fc83fb065e106c0b58b1f073627442cb82f308061e741618b1502f21dfa083c399163a0ec40df8b110a0a002c14f8399163a022417f8b1903e20a6c58f8a511646005c007801f059e05b46a483fb0db605ac0838017001e06443cd4107820e130425b88af02f22c521d2c9230e15041e394810685ff14141cc8b1d003e0b3c04481bf1622122c1828b1f16460bfc0108597074a0e641d88b1c874b1c8c1fd816b07350bfe1cc8b1d09160bfc0e6439b963e274438e4399837e2c4458d8b23096e2c5456080b502d219041a98707098218cc28e439795820c44287439189320eba1adcb23158214740cf870684c707d45914223964607d6571815f0f2a0e4458f8397163a2a9458a8ac103ea130416680b504c907d658a8b0f07222c7c1cb8b1d154a057c5f08add15ae005c00a87c1114e2c644d2889d0dfa2744131854d06b626244cb85f303ea2c4c3168222872f)) (q (ReplayFast.packedGroup 6 0x1e14359865100b5008605a8b2300562c7c58d806116262c3c01b89e113be00ec05388cb0042057a01dcb23163e0b2c1d48006806f2c8c571801900562c7c58d819f162a001a015cb2315c6006400187fd06e200ac58d806709362162015cb1d07de10140928103042a1a4418f821280530ab408a88ab08261592011c04301c603841ca40199646245c58e873b1635000e0308b13164602043e38003130e10641714003964602043d982ad0f7e2c543e487c703ee01845898b1b161e21a43588067011a2c74001801b004622ac12a811500fa0f6c20d8019164602043d982ad000622ac045808d022a07dc3df8b1504aa0f6c20d856d03722c743e4806116262c3c43486b10bf60a844bf8975083203dc27f8317091a04f40c7857680332c7c00c8975134a1edc27082b109c60154303810900e6069a00cc0df02d600dc1304003811a2c7459180810f661efc58a87c90f8e2c3c3588ae3012e000c002809900a626941e983ef07b21bf445f8443089a06944b8897308b6084a001cb2301021efc58a87b3011a2c7404b840b00c22c4c58d849b055a1f243e381f7161e21a43588ae300ce01244d28003163a0ab45878019036a020c12b87e10f7a02440278b1f023a106c2fd83d9089202ac07484e913a218b443940038356000c20d8aa5163e012c2a086f5023608e405984cf01160f6c116802b0ad6156c2b181a3055e03b421f84b08007019c0308b131636126c01d8003164602043e387c907a61efc58a840b011a2c741568b0f10d20314033806116262c6c24d803b00062c8c04087c70f920f4c0468b1d134a1efc58a840b055a2c3c2fd83d90dfa27440a580a10052078c1908283110900a6589802b06ea00a414185af0149031658f8541023602cc015802906ea1cd4141820713be19cc0758891035a04e432540b387a6078c1908607004100a60c080290e09028608e811b1165026e58d855f07a1012659187bf162a1ecc2058b1d055a07dc58c82610a9211fc020816b007e0dbc1f6804f0fc21ef4048841b163e043c02481af034e203c3ba404996461ecc0fb87bf162a1ef408787e1163e102c24d82ad0f920c5c24680010a22181c0d386190baa1a54435837b0091025e59180810f660ab43df8b150f921f1c0fb806116262c6c58788690d6226fc3d2841909fe2c6418b854908fe010400083ed01061ef40748246811b2c6c39d408196362c8c0408917013502060408b2315c62c6c033808d000e2c7c04b833481371cec58e409797ce2c8a046cb2315c60fac58f80068103018458982e5164501ee20d872680e7058c059869480cf0d4c58d40619646018458a84b680c3018458e873b163501865718917033e2c6c1a9836680bf0e94591405380a60134426804b1635014e58d840b163e0d4c0298607098a1f62029cb1f0a820d4c295404d963e102c267404b963e150408d82ad06a605dc0a980350d3a02cc5878b13031a1cd434a8869018900de58f8b23081606dc3f08541055a1fbc0d5808b01be1bb40b581af099e0c4c2818067022100be5908917079a1a0458d4025922e0f343408b1a80430a0c02f80430099007e010801f162613445888b23004a1e2c3f18b21005e2c7403d8053150229cc030804b0bca01e401b84bf163d012e0258053079a1b7c2374061823a046c1544053803e2c4c2688b11004a1f8c025807b005e2c74590815f0f162c8c05a8d4900a604740bf811b021e2c7c2f28aa50c7e0c3c240809c80a7007c58984d1162200943f18021016a2c84132815f01062c8c14f800b04ea2c5414680530836089413986ca80a7012c591800b003e2c4c2688b11004a1f8c13a8b15158201ec3c58053163200bc58e8897004202d4590826502be193c32e8521098200dc2f284a1061e229c58f84810a76162c26189db03360bb410b80f1042100de00f8b1309a22c44590815f053e02d4010800b004a1f8c13a8b15051a2c8c5608265010607c40ac822f026e09cc2c0402f803e2c4c2688b111642012c11e847b004a1f8c05a81d71a9635240ee83b1090e01ec187846b093a179459685b3063500965908037076200bc01b85b3003e2c4c2688b1102be01846a58d4903ba01cc02580b5004a0b142dc846b053100de00f8b1309a22c4402580211646057c030838b15be2b6441d882f006e2c7c017841b016a352c6a487930f32014c58c8b1d099a02041e68681163502062c586e110ea0da2039cb15003e2c4c01084d11622057c030838b105e02d41328b2315821c6c095406183e207cc2f2807303e607c42f281e7004202d400f8b1309a22c44132815f006e2c7c017841b00a62c6458e889d010100de01781b5039a007c58984d1162216ec58e8b2102be1a742a0803703ce07c40f986510bca133c17a8534806f007c58984d116222c840af8021016a0994591838b105e00dc00f8b1309a22c440af869d0816185458d4037962a2b0438d812a805f06d401b8b21163e007c58984d116220a7c005815f0d3a00bc25e84cf0ca20b7a01bcb2100a62c6401b8b1d113a018406b804b164602d400f8b1309a22c446a58d490f261e64010815f04ca01e40468021016a007c58984d1162209940af8b1d1646197414f800b1a9217941af835d03e601f41b5885b044e08a44178ad915be05f4104819110d629f41e68455012a08cc2bf408d8102) (q (ReplayFast.packedGroup 6 0xc40b48b1a80632c4c39a82e107522c6401881ec804300ec0108b1a80772c4c0b48b1a80431dec58c8049161e00ec0104049803a00f443c8b15000e2c6a00ec041007a2c7c4e88aa510f21b4c58a8049163605a45898b1f007a124c3e480410e76007446a807904162c3c0d7802080931dec05a84b716320c3c58982bf113a1cd438f802f0ee60cdc257882d157a02ec45e404186a62c6a01ecb1b164205a4589803d00422c3a01fcb1f13a22a9452886fd0da61b1a01ecb2102d22b8c5908353016a06bc1e78175033a0c3c2428277162620e44178829179e1a9403c8b19163e186c00384bf02520ee458a88a7082a2b0438d817b029900860b48021000e2c541d48ac10f7e07b41658ae30d02182c45a833307720682010c0b510d21cd40b486e5163e0e0436c803d15c61a94340834316322e4445a84d5004100f658f89d1154a0d8455c8abd016a05a41a98591112a1c7c2f98a2713fe27dc196873b058200e201dcb1f02d21cd4324862f0d5a180435d8007163e2c5424d80f308de182c1dc403985562c7424d86a308d218cc58c84910ca900de5878b150cfa04ec2bf402d92a6051c15d4029963e294417440218dfa028a00dc28f051205d420140198032006c58a80210f7e2c8a010c0210e762c6a010c01b162a006459187c30d6a07dc14f828f058e161c589877f02ee05840058021024626544cd800316222c7458786af0d2e0004375807d096a0b2c339871b0dca182c1cf830d1159008600c812303ee1ad40018b11163600843588b0e80431dfc5918297003b11fc23d824e80372c6c00d8b0f0d622c8c00c81f70efe048c4ca899b0d6a000c58880b7052e11fc07f401b961e006c00c81f70d621ad420580370fae1dfc3058269053e0a3c16281770c3e2c8c00589830472133c2f682ef02d62c6c24d8235085a12d4049808b087e10f200dcb0f0d621ad400c81f7053e0a3c3bf817502ee187c005899d005a2c6c1a98b0f0d621ad400c81f7053e0a3c162877f02ea05dc30f8b2300161abc0918995133a260c00e8b1f04720084014845308a211d42058037099e006c189841b012605ac1c187810d5213cc3aa85c505b6111c1c3402d963a11ec0448293004200b4034841b00bd00a600c81f7161e1ac435a877f052e2c6a010cb1f04720b1414f800b08f6022414985bb079212d40bc8513060608cc29b85030ab2133a00ec99d0e7d006e59182cb0ed900660148e39004226740018d2103f600ec58a8d85048a0f140158039194e006c00e8505050a0dcc07781db10ba21dc2da830b007e2c74745803d164600643588b0e803336c400584b7161e0ecc65b8d6f1a6a1abc06e804702de08840e381ef075610c42cf808f1e1604b412e8019157e3a84102820e807f1ad423d8089005a0a7a01dc02115822c8a01cc995133a00e401f847b07622c8c020803f0762022423d80390d6a16ec01d83ff080e0bc2020cb1f07ea050a01fc40b0d6a00f401f83c7006e1ac4587403f963a00e44ca899d007600fc18c880505fa0a7c195403f8d6a102c01b86b1161d00f658e802b0052266c4ce898300062c4458f8865075500ee20586b5007612f401b86b1161d00ee20582690d6a0bbc01b86b1161d00e6015826900522c644ca899b1306000c588816b0072021403a807100160a7c0f38b2300762c640ab85ed05ce150a01dc0ff05ea0acc03d87ee8073102c35a80370d622c3a01bc29f049900ae3558b0e805300844ca899d08fe2c8c5608b1517ce050c20d8037132a26740a1841b164600840158ac1162a0d2429f83050ee62aac01c803b06021404089803d005100ee29f8995133a050c20d8b23004200ac5608b1507ce00fc01482f900d606ac38a4037963e2a9406587ff0bfa2c7401d840905ee102c12a80410216069c01b404187b607ac01b403d878e1f6201cc40b0a7e11fc1a486b5007a00ec06d8b490e0600e41bb82f9049900fe0f483a080771ad414f86ee806f1ad4368402b932a13044ce80210a1a00ac0658b23154a2c743ff841b15822c5423f86b50bfa0bdc14f86d100c500ae58f84bd097e00a65918ac1162a102c0d38177161e1ac40374021933a265428e8b23161e1aac35782ca8033167c2ce4003804200640018b23109a2c54560815f016a1a7c58780290042000c0af877f03e207cc2f28b23109a2c5405a815506b607d40288b1a805300a4589815f0efe07c40f985e51646213458a8ac1016a1a7c2a084fb077221b420b81a080532c7c33d8b1d0e762c6a010cb23122e2c7439d8b1a8033000c0af877f03e207cc2f28b23016a00641e6897b1322245c58e847b01120a8c2a585ff01b21e3413d87a88033000c0af877f03e207cc2f28b23109a2c5456080b50d3e1b3416388cd05462c642a58541163e0fac4c0899903ea22bc0d785ff163a0fbc1ec86fd0bf62a943e6814b028e040c246400380422c6c58c847f007e002c5918ae3003200ac4e88371162a00a40108b1b163211fc01f800b013200645918ae300560dc458a83e713a20ab402085490006025403381f70e56106c02f85110baa102c3ba824b0c0e019421080488053050c3b9841b0ffe2c7401484088057008400582ad16321524033847f00820dbc58d803f01322c8c58f804b056200ac0fb87bf162a1fbc02687e100fa02e408681a68057046c1568ae302be) (ReplayFast.packedGroup 6 0xb63408b1a804b2c7423d80b9010d007e4df8806801300145c88003163e0f2c1d88ea1161e02d458a829f012e0f1c0548051026e007c00c800906be2c743058024803f00145c88003163e0f2c1d88ea1161e02d458a829f012e0f1c0548051026e007c0048b1d0c162c6c04180ea804b2c6c0418378803f2c3c05a8b15053e025c0028ea107960f1c054805b07622c7404689bf06b2007601b80e50359000e00180b5003a039c14b8b1a803b00740178b15011a19ea00ecb1d0e762c6a001c003000a3a84017804f129211fc58c847b090a019c58e8b0f162a1a2405a829f012e00340d78011015200b400f80248007005423f8b1908f62c7444e8763000a3a84017804f129a2c3c05a8b15053e025c001801d1622294401e835700c2057429d804b00b500f623f8b19000600745888a51005e11ec242806701162c7444e80051d42013c4ac8065161e02d458a829f012e002c020816102da2c4c33b834f007a07dc06e84e50a6500f64a4895916322c3c58a868900a200b43b880fb0079010623d8b1d01ce030a01ec0fd05d5007623d8b1d0ec600bc58a808d02be00742a080e70c7e1482001c0051d4200bc027894908f62c744ac847f090a2c3c58a8689016a0a7c04b800316322c7444e8763005e01940338b15011a2944035814901c606b400f884680072c4400186811635007e08280f6803b0d4c58d4005800a2c6a00ac3b100f2082a004c4cf01c211bc305820b00f20e7458f400581662c3c05a8b15053e025c017808d0e760d4c074816102da057c0ba829716262c441e7847f1632192400283750abe02bc38d8043009602ec1b2813f110d001658780e902be2c4405a8353016605d41e7816d16260a5c23f8b190c92006405184850c16058439d8b1d09362c5414f8097005e00140fb8041007a012c1478847000201ec44881a7070a09c400a80550c2216842c1840107e204c409e856e800b02d4074829708fe2c641a980b302ea0f3c0af8b110e762c745878b15053e025c046804d0e762c7465b800b01d2057c0b6823b1b060cfc0508d6f03f2027c080825f016a0a5c23f8e3906163a2c1a980b302ea0f3c0518db1012a011c0688b0f16222c4c58c86491a4234d441b8161162a0a7c04b802f003e023400480b501d20a5c23f8b1906a602cc305869b02be2c440b68b1302c2126c5878b15053e025c04683270966080c2c1809b071e0e1402b805904321c6c372812b012606b43fb80050759002678c80af0e3619ec2df805f0dca002406d80c714c6061c0958f0b06c6393c00e825d00ba07047548861118e0e8a026cb1f0ec6227452881b3009903a639d8b1d06a62c3c05a8b15053e025c073808301d21d8c1bc8b1e81cf2c540fb82dd0efd020e58a85671626157c38d8375161e00bc046867b163e020c057862f0611020e58a85671626157c38d8375161e0234588875d01060a92059c02f162a023400681af002205dc05480b3163603ac1ba855f0ace02bc33d80e681d72c54006801101520d7c0bb80e90ec60de458f40e9805e2c5404681170a41039e34e8b1e816700440078b1d01662c6a057cb0f162a023458980af0341030e0178b15011a19ea026cb19163a269401780d7010a294444e87cd07ae030a021c031163e013402188ce81c72c643b1889d01e9030e4cc80c281c30d742f286eb0739037614f800b09fa13dc11340db805e036c58a406f808200f4025889100dd036e026831481871d8c0178b150b6e030c0474025805e2c54046876302a2009429040a983ee0b74048401780960faa009c013002e07c4048402f815200bc58e40bd8d022c6a054cb1b0e762c82053c0bd161e18bc06d4043817a029c054862f08c6047c02186e281472c8400180a280e70034007801103a601cc58740a39622028c00340af809a233a051cb1d16421cec58d405d9ade017405140739642000c5908073015e2c6c1a9800d079d036e11b8b2281b3093c59140d787de2c8a06acbe11645034e0af8550818f3a2c6b78d350436196c4298ea11b06393c063821d1c720efc09340c78fbe35bc106815b03760322036c0c7113a02dc06f806c812b025458840739636046c1568b2100e6131434040739642150458988690e6a18545898073006a0352066c1e70d8a2c82036c0cd16220ca403682b50d9103461a387cf02cd033e26283cb06f9032e0018ec8818b2c546c2818881772c4c38d814e817304645914015815a005445640b7934a034a059c3b104cd00b64a8802c813b027458e40ab8c422c8203fc1e700fd01ce1af8072814b002c14d40a381a22c6a050c1cb0489026632d81d910a9025e438823f0bdd0256690833c81231bac3bf4007800e2c8a010c021164500fe01f8b22807300e4591402f805e2c8a014c0291645023e1cb8b22811b2b04591400980122c8a042c3d91645020e3138b2281031cb4591407b83c62c8a03ac4ed164501c61aa8b2280df0a9c591406b91322c8a034c87d1645019e38c8b2280cb1bf459140638eee2c8a030c4d71645017e3658b2280b71784591405385d22c8a028c2d71645013e2c58b22809b0ea4591404b86222c8a024cbe7164501063e18b22807b1f14591403b922e2c8a018c9d1164500964ed8b22803b2b5c591400796420074012800716350096587803d162a13642608041003a009406087bf0042)))) (q (q (ReplayFast.packedGroup 5 0x29459081e700ee0bec006400f84c6034a006c6eb0aa1000e590800309362c6a001c001001a2c7405181e7016a000c00c800f00c62c641a4803b133e05cc3bf81770026082c238400f8002028c0f3829f016a0a3c162861f00161dfc0bb8b0f001a2c7401d8339137e25d458d8353081600243058297064210b411a8483001e000405181e70efe02d458789bf16360a5c241800516320a7c147800906420ce43058235085a003458e803b12ea0d4c16284b71626187c0b082011622000c3b18647009e0204528806d004610fc2b0855b004d003e58f84cf015612d4189843f00210036590873b1635000e4c88b21001e2c7400180a3001635bc6d88cb7067e07e458d8e4f0ace157c04f8f190cb60264429800d018a00744248b1f1e120f8c39f87630926005c46588c90282237c46c8a511c723994588866f0196087a00bc005163100360018b1b0abe159c5898b0f06ea0234006871b018203cc00b401d8002028c0078b1b000600740058033163202d45ec82bd0ac6156c1ab81e7053e0a2c291823909360a5c30580090d5211d415b803784b216c42e2838302d612d4279808b028900ce0518005163500be058802d815a0a043b5401d8002028c0f3829f016a0a3a00bc08b02ca01c40d44011811622e2007cb210e762c6a006c001011a0dd400581e7053e159c2af8b130e36030407981650352005c0258683163e1ee412d84b480072c8458d8003163e0d5c00e802d001a003c0088350805b2c6c000840b0002028c005801f163e079c26785570a7a0abc44f8313001100960588032803f00041628044803b028c58d801d0642002200ecb1b06ae126c1c740098002079c20580908007028c58d800316322c84002c00103ce02d43bf847f052d000e1ab88cb11922f640408003001238e446d88df000a2c8439d8b1a800b2c7406b8763000a0124445850c8013007400080a3001635bc5908cb7067e07e418e8db104920d5c04080031e122f6446488cb1c9e079c14f8b1d1d16035c0428763011e071442988c5000a25441c980490a1a05041da88d914a215545888d230fce032c20781e1018a3994004401d96421cec58d4017811a005a004c66f0fbe1b0c06885d701921d6410f8425039e070a002c3eb02421442001c00103ce0a7c00584e501ba155a000cb21001202f458a800305ba02d40fb85871626004c00480051d42029c58d804b0e760d4c24d8001163a220c0378b1880072c3c0028ea10012007c0018b1f162a02d414f8097004a00147508b0f016a2c5414f809700121a2400e80f700321a0458d401d801200b458780b5162a0a7c04b80051d42016c04680190039) (ReplayFast.packedGroup 4 0x2c6400b89a5057a0b14016801b0002000c58d8b21097a024c00680d50016079c14f82390c16126c189869b006e1aa200ec0b5051d006e0518009164100660008b1b1642028c0f3829f051600bc14840179636003458e401196322c6c008800103ce020406e4011803a2c6c785800d0002005c78c8e391c9e028c0058cb7053e03346b78db11642150404a866f0a7a14dc69a821b0486196c42987df00220004051800b053e079c3a880bf050a0acc2d88821016a0a3a008c0010146002c6b7829f019a32dc6d88b210a8202547278b1b1d1606f40f384250022146c3bf40118002028c0058d6f053e033469a821b196e090c6d8809901a22c845cc853d0a6e2c6c0f38379003e00640118ea100220c8400d889f062500460008b2106f205d458d801f00160a7c0f38351080601f420884b5083a0abc00840239d522c845cc80a316360904792860b001213bc15b401d801a2c7200dc0011636007c1bf401980022c845cc853d0a6e2c6c051800b03ce0a7c26388570f020af444f83130035005e0008b1b16422e64199800b053e079c00b800116422c6c2af853d0a6e00640008b1b1642157c162804480330abc008832300022c8458d855f0266102c1a84017896a227c03e83130dd50046000825904a62c6c1c8838e801b0004051829f0112)) (q (ReplayFast.packedGroup 3 0x1e0018b2106a602d45888279000e0022007c00316321dec59040058002000c5908353000a004c0f380b50efe05dc1e740058002003c588800d164201cc20584cf0009003e0018b21001e2c74010400f96420bec007861900060b62007c0030002002c04481e90ff609f416c400d9642000425b400580061a04262862480072c6c00180a3000a2c82001cb1b16420d4c58d8b210e76003458f8b2100f2003c05a800101462c4414f81e7051e0b1c58f8b19163a22743b189a501ae000c06a80d902e200fc0158103131203da007c00100062c8405181e7001d003600080a3053e079c00e800116362c84008801902ee) (q (ReplayFast.packedGroup 2 0x40028b1f004a0052000c00116421cec58e4001800a2c7c01880030002002c590835303ce001c14382c5016a057c28a807f05e6096414f8005163e1d8c007889d00d2126c05b80df045e04742078681002a00d4155807904f200e40068b1300a600a403a809d06760614067842b0f1e077c26d82d103c9) (ReplayFast.packedGroup 0 0x2c6c0018b210d02))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48000004000000000001000000004040000088000000820000060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48000004000000000001000000004040000088000000820000060000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48000004000000000001000000004040000088000000820000060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 53, 59, 87, 91, 114, 122, 156, 206, 231, 234] 0x48000004000000000001000000004040000088000000820000060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
