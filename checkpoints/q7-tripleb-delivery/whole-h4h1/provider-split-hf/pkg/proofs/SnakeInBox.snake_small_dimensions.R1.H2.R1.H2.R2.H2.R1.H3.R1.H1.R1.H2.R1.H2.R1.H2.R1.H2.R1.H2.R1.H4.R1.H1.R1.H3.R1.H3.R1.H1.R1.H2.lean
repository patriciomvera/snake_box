import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21a433865) (leaf 0x12964b276))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11e88c)) (leaf 0x16e2bc548a7))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19e27c4888f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xf7de825a)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1da3ac6686d)) (.fork (leaf 0xf21dc39867) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12689c)) (leaf 0x3603c0588ae1582a048030))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x2023e440879)) (.fork (leaf 0x1ba2744d81d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10e615428)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ca38c62865)) (.fork (leaf 0x1021c43786d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd159b244)) (leaf 0x1622b45288d))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x15a29416825)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1035ff3fc)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x18622c41803) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x129822)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb155b2b4)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xe619431843) (leaf 0x1378be)) (leaf 0x1ba3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 88 [87, 86, 84, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 9 4 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 23 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 0 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c237c6789f)) (.fork (leaf 0xfa1b43282d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x120890)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xba1540e815)) (.fork (leaf 0x14224446889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfe5f525e)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f63dc79873)) (.fork (leaf 0xfa1ec3985b) (leaf 0x144858))) (.fork (.fork (leaf 0xba14426845) (leaf 0xe35bf37c)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da394568a5)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x113e2043e)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1d239464869)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd85a9248)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xba16c2684b)) (.fork (leaf 0x1722844c889) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x109e0c264)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x5602c)) (.fork (leaf 0x15a2744688b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12b8a6)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xb956b236)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x121e3c272)) (leaf 0x1b235c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 14 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 11 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 25 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 32 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c23746689d)) (.fork (leaf 0x1d21a433829) (leaf 0x12d653278))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x11f88e)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x19222424809)) (.fork (leaf 0x19e2bc4780f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xfb5ef3dc)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ee1dc39867) (leaf 0x144e82286))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe0dba24c)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1de33c5788f)) (.fork (leaf 0x17a2744a88d) (leaf 0x2b7))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x11161b268)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xf61cc31833) (leaf 0x1408d0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xd4da2246)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x106605262)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023f47d8bd)) (.fork (leaf 0x19226444809) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12a8a4)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xb5563234)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11de34270)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 27 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 10 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 31 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x2023846f8d1)) (.fork (leaf 0xde1ac3382f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xcd593242)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xba16c0e81b)) (.fork (leaf 0x1a626c49883) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x130830)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe65c5250)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ea3946a8c5)) (leaf 0x13e26c4781f)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1368bc)) (leaf 0x3a03c0700d119c32048050))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f63ac6586b)) (.fork (leaf 0xea1cc32835) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xdbdb035e)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762744d88b) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10c611266)) (leaf 0x1de3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x72064)) (.fork (leaf 0x19a2744680d) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf3de0258)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x11d80a)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x125643484)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 15 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 79 [77, 71, 15] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 26 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 33 4 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23646a899)) (.fork (leaf 0xf21a433849) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc3d802fe)) (leaf 0x1111a7))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x18620c21803)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14b866))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x12e82c)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23bc758cf)) (.fork (leaf 0xfe1dc39867) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb613425843) (leaf 0xdfdb824c)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x110619268)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xd2d9e33a)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x620bc1682b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1318b2)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x13224444809) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea5cd252)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xb355f2bc)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11be3026e)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 27 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 9 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1da1b42682d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xcb58f240)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xbe15c0f817)) (.fork (leaf 0x1a228448889) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xff5f73ec)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1f61ec3985b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe45c1380)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc5b8b3)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x114e22442)) (leaf 0x1c234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1f63bc758cb)) (.fork (leaf 0xfa1d439865) (leaf 0x13d673282))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12581a)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb215c2a853)) (.fork (leaf 0x13e2744d88b) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x10ae0e264)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x6604c)) (.fork (leaf 0x19a2744888d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xf1ddc256)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xbc5712e0)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x13a844)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 22 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 14 7 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 25 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 3 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc758730c)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xda1341680d)) (.fork (leaf 0x12223c46889) (leaf 0x14c868))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xfcdf225c)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ee1dc33857) (leaf 0x145e84286))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe25bd24e)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1be35c4f897)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x2bf))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x13583a)) (leaf 0x1a233c66851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e23a472869)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd65a5348)) (leaf 0x1622bc4782f))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x20230440841)) (.fork (leaf 0x1722644b889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1328b4)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x7)) (.fork (leaf 0x13623c45883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xee5d5254)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x11b806)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11fe38270)) (leaf 0x1be3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 10 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d6394718a3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xcf597242)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1422741081d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1025fd3f8)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe75c7250)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de3ac678cb)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x117e2826c)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xfa1d42a835) (leaf 0x1428d4))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xdcdb2362)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xea1cc32863)) (.fork (leaf 0x1422744d895) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10d613424)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x610a212422843084)) (.fork (leaf 0x10e18d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xf5de4258)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc05792f0)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13b846)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 26 5 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c23646a859)) (.fork (leaf 0xe21a433829) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xc357f23c)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x12620c09803)) (.fork (leaf 0x15e27c4788b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf8dea25a)) (leaf 0x2023045e8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1da3946686d)) (.fork (leaf 0xf21dc39837) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd216424809) (leaf 0xdf5b724c)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2844e895) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1348b8)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d2394628a5)) (.fork (leaf 0x1021c437831) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd1d9c336)) (leaf 0x1da2c45688d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e27c4c897) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x103e003fe)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x18624c41803) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe95cb252)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb255d2b8)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x11ae2e26e)) (leaf 0x1aa34c62855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 5 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 20 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 9 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 23 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 30 4 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1be35c6785f)) (.fork (leaf 0x1da1b43284d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xca58d240)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xea1541a815)) (.fork (leaf 0x1a224446889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfedf63ea)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x148689288))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe3dc037e)) (leaf 0x17a2d452835))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x17e2dc578a7)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x114621440)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f63b4758cb)) (.fork (leaf 0xf21d439855) (leaf 0x141852))) (.fork (.fork (leaf 0x107145) (leaf 0xd95ab248)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x153876))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x10a60d264)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x5b036)) (.fork (leaf 0x19a2b44688b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf0dda256)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xba56d236)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x122e3e272)) (leaf 0x1be35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 14 6 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 11 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 2 7 (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 32 6 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba3546689d)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xc6d8623e)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xba1340e80d)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xfbdf03de)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x10d1ef)) (.fork (leaf 0x1ee1dc39837) (leaf 0x145683286))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x12781e)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2744681d) (leaf 0x2bb))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x111e1c268)) (leaf 0x1e2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xca15422843) (leaf 0xd5da4246)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1722d41c835)) (.fork (leaf 0x13225c4a889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x107607262)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x5)) (.fork (leaf 0x11e23445883) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xed5d3254)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xb6565234)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11ee36270)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 27 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 10 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 24 7 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 31 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1bc3382f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0xce595242)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xbe16c0f81b)) (.fork (leaf 0x16a2744a893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x101dfc260)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1021fc3783f) (leaf 0x14585a))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xe6dc6250)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1a233c668cb)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x11762726c)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e23b4758e5)) (.fork (leaf 0xea1cc2a835) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xdc5b1360)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x20238440861)) (.fork (leaf 0x17627c4d893) (leaf 0x15587a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x10ce12422)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x79072)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf4de2258)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xbf57723a)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x126645274)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 15 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 26 4 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b23544c859)) (.fork (leaf 0x1d21e434867) (leaf 0x12c651278))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc4d82302)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1322240c809)) (.fork (leaf 0x15e27c4780f) (leaf 0x160eba296))) (.fork (.fork (leaf 0xba15429815) (leaf 0xfadee25c)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xee1cc33857) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe05b924c)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x110e1a268)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xea1cc31833) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x123896)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x105e04262)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x10ea1b)) (.fork (leaf 0x19224444809) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xeb5cf252)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xb4561234)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x138840)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 21 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3bc3f8700df1b43586705e)) (.fork (leaf 0xe21bc3382f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x121812)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xee15c1b817)) (.fork (leaf 0x12e25449883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xffdf83ee)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x102a03) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1288a0)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba354668c5)) (leaf 0x14227c4781f)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x115623444)) (leaf 0x1e234466851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f63ac718cb)) (.fork (leaf 0xfa1d439835) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xdb5af24a)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xea1cc2a853)) (.fork (leaf 0x13e2744d81b) (leaf 0x154878))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x133836)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x6a054)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12c828)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xbd5732e4)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x124e42274)) (leaf 0x1ee35c69857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 22 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 12 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 33 3 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1b43582d) (leaf 0x13065927a))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xc8589310)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xde13c1780f)) (.fork (leaf 0x16224447889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x12f82e)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1021e434859) (leaf 0x146685286))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xe2dbe37a)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x14227c4e89b)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11361f26a)) (leaf 0x1a233c64851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x124898)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xde19c27847)) (.fork (leaf 0x1422644a889) (leaf 0x152874))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10960b264)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x4e01c)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xeedd63aa)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xb8569236)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x1398c2)) (leaf 0x1b235c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 25 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x122894)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2744c895) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x102dfe3fa)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x12622c41803) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe7dc8250)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63cc758e3)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x118e2a26c)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ea1d432855) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd212423809) (leaf 0xdd5b3364)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xee1cc33863)) (.fork (leaf 0x17a2744d895) (leaf 0x1568fc))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10de14426)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x640a813024043084)) (.fork (leaf 0x13e2444788b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x12d8aa)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc157b2f4)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x128649276)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 26 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 4 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c23646a899)) (.fork (leaf 0xe21a433849) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc2d7e23c)) (leaf 0x16e2bc538a3))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x11620c05803)) (.fork (leaf 0x19e2bc4888f) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xf85e925a)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da394668ad)) (.fork (leaf 0xf21dc39857) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdedb624c)) (leaf 0x1121b1))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x2023f44087d)) (.fork (leaf 0x1422744a88d) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x134838)) (leaf 0x1de33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1021c437851) (leaf 0x13766727e))) (.fork (.fork (leaf 0x9611421803) (leaf 0xd1d9c244)) (leaf 0x1da2c4568a5))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xea1941a825)) (.fork (leaf 0x1aa2744a815) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x103e00260)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x14624c41803) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1298a2)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb1d5c2b6)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xe619431823) (leaf 0x11a62d26e)) (leaf 0x1ba35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 5 3 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 13 3 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 9 5 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 30 3 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be35c6789f)) (.fork (leaf 0xda1942682d) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xc9d8c240)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x13a2540e815)) (.fork (leaf 0x16224446889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfedf625e)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f63cc69873)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1448d8))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xe3dc024e)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3945a8a5)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11462126a)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1d239454869)) (.fork (leaf 0xf21d439865) (leaf 0x13be704de))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xd8daa248)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xbe16c2784b)) (.fork (leaf 0x1b22844c889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x109e0c416)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x5702e)) (.fork (leaf 0x19a2744688b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xf05d9256)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xb9d6c236)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x12263d272)) (leaf 0x1ee37c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 14 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 25 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 2 6 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d61bc35863) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc658523e)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xfbdf025c)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0xee1cc2b837) (leaf 0x144e82502))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe0dba372)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x17a2d44e895)) (.fork (leaf 0x13a2544681d) (leaf 0x2b9))) (.fork (.fork (leaf 0x10215d) (leaf 0x11161b434)) (leaf 0x1c2344678cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xe618c29833) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xca13422843) (leaf 0xd55a3246)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e27c4b817) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x106e06262)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023fc60881)) (.fork (leaf 0x1922a444809) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xecdd2254)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x7a0e41a833) (leaf 0xb5d64234)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11e635270)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(prev h 27 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 10 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 30] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 31 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xcdd94242)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1308b0)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1021fc3785f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe65c5388)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1be35c678c7)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x116e2626c)) (leaf 0x10e1d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ea1d439865) (leaf 0x13f677282))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xdc5b124a)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1b235c2c857)) (.fork (leaf 0x1762744d81b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x10ce12266)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x73066)) (.fork (leaf 0x19a2b44680d) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf45e1258)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11d88a)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x125e44274)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 15 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 29 3 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 26 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 33 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23646a859)) (.fork (leaf 0xf21a433829) (leaf 0x12be50278))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc4581300)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x12222408809)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x12e8ac)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e23bc758af)) (.fork (leaf 0xfe1dc39857) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdfdb836e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1da3345688d)) (.fork (leaf 0x1422744681d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x110619430)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf61d439863) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x123816)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1622b41882d)) (.fork (leaf 0x16e27c4b893) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x105603262)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x15224444809) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xeadce252)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x11a804)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11c63126e)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 30 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1be33c4f85f)) (.fork (leaf 0xe21bc3384f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xcbd9031e)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x13e25c0f817)) (.fork (leaf 0x1a22c448889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xffdf825e)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1f61ec3585b) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x128820)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x11562326a)) (leaf 0x1e234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f63bc7586b)) (.fork (leaf 0xfa1d439855) (leaf 0x13de74282))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x12589a)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xba16c2a853)) (.fork (leaf 0x17627c4e89b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x10ae0e41a)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x6704e)) (.fork (leaf 0x19a2b44888d) (leaf 0x149862))) (.fork (.fork (leaf 0xae15429843) (leaf 0xf25dd256)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xbcd722e2)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x13a8c4)) (leaf 0x1ae34c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 25 7 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa3746689d)) (.fork (leaf 0xe21b43582d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xc7d8830e)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14224447889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xfcdf23e2)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2023c4688b1)) (.fork (leaf 0x1021e43a839) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19a1442684b) (leaf 0xe2dbe24e)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x63e))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1358ba)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xca15424845) (leaf 0x124818)) (leaf 0x17e2bc5382f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbe15c27847)) (.fork (leaf 0x1b22644b889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x108e0a264)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x87)) (.fork (leaf 0x19626c45883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee5d53a8)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xb7d68236)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x139842)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(finish h)⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 25 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x122814)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2744c895) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x102dfe260)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x20220430841) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xe75c738c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1b235c6a8d3)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x11862926c)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1da3ac728cd)) (.fork (leaf 0xea1942a835) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xb212423809) (leaf 0xdd5b324a)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xde1ac33863)) (.fork (leaf 0x13a26c4a88d) (leaf 0x15687c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10de14266)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2402803004003004)) (.fork (leaf 0x10f18d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x12d82a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc0d7a2f2)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13b8c6)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 26 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235464859)) (.fork (leaf 0x1d21c434867) (leaf 0x13c848))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xc357f2fc)) (leaf 0x34c398570a814e28843026))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x14620c11803)) (.fork (leaf 0x19e27c4788b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf95eb25a)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3945686d)) (.fork (leaf 0xf21dc33857) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdf5b736c)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2844e88d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x10fe18268)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021c434851) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xd259d338)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xde19c17827)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x131832)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x18628c41803) (leaf 0x14685c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe9dcc252)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xb2d5e2ba)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11b62f26e)) (leaf 0x1ea35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 5 4 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 20 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 27 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(prev h 9 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 30 5 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1b42682d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xcad8e240)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16228448889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xff5f725e)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xf61cc3585b) (leaf 0x148689510))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe45c124e)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1f63ac5d8ab)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x114e2226a)) (leaf 0x1c234466891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f63bc758e3)) (.fork (leaf 0xf21d439835) (leaf 0x1418d2))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd9dac248)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1a233c2884f)) (.fork (leaf 0x13e2744d893) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x10a60d418)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x5d03a)) (.fork (leaf 0x15a2744888d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf15db256)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xbbd702de)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12363f272)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 14 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 11 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(prev h 3 3 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 32 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3546685d)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc758723e)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x13a2340e80d)) (.fork (leaf 0x11018f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xfc5f13e0)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x2023c4778e9)) (.fork (leaf 0xee19c2b837) (leaf 0x145683504))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12789e)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x2bd))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x111e1c436)) (leaf 0x1a233c66891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x18a15422843) (leaf 0xd5da4346)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1722dc1c837)) (.fork (leaf 0x1422644b889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10760740c)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x85)) (.fork (leaf 0x13623445883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeddd4254)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0xb6d66234)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11f637270)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 6 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 27 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(prev h 10 6 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 24 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 31 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d6394718c3)) (.fork (leaf 0xde19c2782f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xced96242)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1aa2744a893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1025fd260)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1458da))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe6dc638a)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1da3ac668cb)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x11762744c)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ea1d439835) (leaf 0x142854))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xdcdb224a)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd219c32863)) (.fork (leaf 0x17627c4d88b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10d613266)) (leaf 0x1de33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2102202402803004)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x14a864))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf55e3258)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xbfd782ee)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x126e46274)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 15 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 29 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 12 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 26 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1d21a433849) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x11f80e)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x15222414809)) (.fork (leaf 0x19e27c4780f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xfb5ef25c)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1de3ac678af)) (.fork (leaf 0xee1cc33837) (leaf 0x144681286))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xe05b9370)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2844e81d) (leaf 0x2b5))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x110e1a432)) (leaf 0x3b86f0d019e3286304e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xee1cc31833) (leaf 0x140850))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xd45a1246)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x720dc1a833)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x105e04406)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x110a1f)) (.fork (leaf 0x15226444809) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12a824)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xb4d62234)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1388c0)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 21 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 27 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 10 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x10d1df)) (.fork (leaf 0xde1ac3384f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x121892)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x4207c0e81b)) (.fork (leaf 0x16625449883) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x1005f93f0)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe5dc4250)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da394668c5)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x13683c)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f63ac7186b)) (.fork (leaf 0xea1cc32855) (leaf 0x13e675282))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xdbdb024a)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xbe16c2b853)) (.fork (leaf 0x1762744d893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1338b6)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x6d05a)) (.fork (leaf 0x15a2744680d) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12c8a8)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xbdd742e6)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x125643274)) (leaf 0x1ae34c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 15 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 3 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 33 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c237c6b89f)) (.fork (leaf 0xe21b42682d) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x120810)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1a224447889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12f8ae)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f63d479873)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xe35bf24e)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x17e2ec4f89b)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x113e2026a)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f23a472869)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd7da8248)) (leaf 0x15e29c4782f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xee19c2b847)) (.fork (leaf 0x1b22644a889) (leaf 0x1528f4))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x10960b414)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x4f01e)) (.fork (leaf 0x19a2444688b) (leaf 0x148860))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x12b826)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xb8d6a236)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x12163b272)) (leaf 0x1ee3646b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 11 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(prev h 25 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 32 3 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e63ac71863)) (.fork (leaf 0x108a0f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x10210418821) (leaf 0xd0d9a244)) (leaf 0x1d62ec5582b))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xda19416825)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1035ff260)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x112a23)) (.fork (leaf 0x14622c41803) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe7dc838e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb0d5a2b2)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13783e)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ea1d432835) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12681c)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023c440871)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10e615266)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e27c4888f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xf75e725a)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11e80c)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x128e4a276)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 23 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 0 2 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 34 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb12166c8ef06c90b2e1e28454858f1adc47242bf857e052a0b7c16f1ae50b160b78d70858711bc22f42c188be254422a42bf91d2049c095875a81e7238437580f284c3098415f40f38c5603ca15fc72511e103ce470864d01e6192a15dc39b11d50ae61b388ee856f11d415ac1c708b50ace23a845a856322dc48042af9a32100468d42ad9aba11f46af42ab91d21d744da875a82df35b40b78d6e854f1efc15342a993561b7a05cc0b902750a9e3de813a833b067447142a586ca23ba151c7930f2a240214ec8f5038e0a72096c0d7025a052a150c8eb0f0e26d43c2429f934223a42f8813b0e821c543ae429d88e2117214dc16f093d0a2e1d188ea828305042fd88f085032384375862b05010a1622c88f485071c4c3ae428191c213b443f864a84ff23ac0a582790e561e3213ec15107d909ee1a383450291065e0cb88e284f31e5c3c8814a84d323a427587970ec109962cf88dc84c7123c22a425b8fee096a12fc8ef07020d9a12dc7fb029509662d188dc84a7123c24886b2849b0414083814884932554353424789261152122c7b50f7204ea121c78b11d508fe16582d1029108f66c58d9a831b06345f3423b831a2f9211ac18d17c508ce0c68be0845b06345ef417582ea2be2115c17515ed089e0ba8af4843f05d4579421d82ea2bc20aac15515d5086e0aa8ae884330554573421382aa2b92108c15515c505e60bc8acc841b05e4565420782f22b220fbc179158d07d60bc8ac483e7002c55e41ef835629920f5c1ab14c507960d58a6083c706ac52f41e18306290a0c4c1891465075e0c48a308317062c51241ad8316288a0bdca15035a05ec50341d5835a280a0e9c8db0c0d070e46d8512837f235c27b41bd870623ba0ddc25f0e4e23c20dbc8e30cd6264433441b584ea0af20c9c5d30baa240201fc03f026506365ed800117b9061e35c86bb0d7a1afc0a587a70f5624020c2c19311c500be07b802f01f9060651d8a3d0127150c04988ec82f32b040ad8ac282ab2b7c570815382a61814472815511e5054e471815311e505de567894115a105d6576815f15dd05ce2b988e681d72ab45558a7f12722a0204bc0eb152d002e0058aa7152e03b4005818f03562a9c04b8a5514ca29dc00581ab03062a9c04b8aa9151a2a3c53f8a8114e6298c0da8a5281db29a449b8a6a812f2a5c525892b1499002e0db80970356299c0c78a59031a29240c48a3901da05d40bb8179030205cc0058d991b2e2722005c00b13ad05ce0b989e4830306144f74179830227f20bbc179141905d60ba8a1c81db061c51540978356063c0c18189031629ec53e8a6914d6299452a8a57149629145198a2501da05ec0bb8a05140e28044fa809713e503b650a8a0f01d906de0d5818f03062a445498a7f150206cc53b8a6514ae06d65218a3b124628f20d9ca8114fe29a44998a6a835b06b44f8815713e506b60bb89f48357296c0ae8a5c831f060c0c68a468307063c0d5818302f605dc50b8a19142228145038a0113ea02544f941ab8316289a0c7c189146906360c6818b030e28a20c6c189146d062e50f8003144106265168159145d061e0ba8183143505d60bc8175141505e60c0817913f506060c2818113d906160c281871b2e36544e34187801627520c2c17313c5060e0ba817b141105d60bc817513f105e60c0817913d506060c081831b2a364c4e241838016274a0c0c17313c105ee0ba817713ed05d60bc817513d105e60bc817b1b2636444e1417b801627420bcc17313bd05de0ba89e702ee05e46c78d8d137d05e600589cc82ef05cc4ed417582ea05dc6c88d8f138105de00589ce82eb27740b9c8d913b1002e46a89ca801300244c2800a82e300244c1800a82df00244c0800a82c700244bf800a82c300244ba800a800f00244ac800a800b0014488800682bf0014487800682bb0014486800680070014485800680030004484800282b70004483800282b30004482800282af000448180028297236c46b88fc8293236446a88fa8277235c46d88f88267235446c88f68263002c4698008825f226c005412d8e7a001a095c73b000d04a639c8006824f1cdc00341258e66001a091c70b00050486383800a823f1874003411d8c36001a08dc617000d046630a800681e7184c00340ef8c22001a071c60d000d035e2b180068183158400340bf8abe001a05ec55d000d02ee2ad8006817314c400140b78a56001a05ac529000d02ce29280068163148c00340af8a42001a056c51f000d02ae28c80068153136c001409789ae000a04ac4d50005023600384d30009020600384d1000901fe00384cf000901f600384cb000901ee00384c9000901e600184c7000101de00184c3000101d624e800880e30a14002406f85060012036c281000901ae13d800480d309e4002406784920002032c2470001018e0ae800480b3056c00240418266000201fc131000100f60978000807704b40004037816e001201ac0b3000900ce03d8000806301dc000402f80ca0012016c037000100ae01a8000805300c40004027805a0002012c0290001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x78c1ad818103ae06b40ea838e88af13bc02588dc88ab20f42f9869307d5114e66481bd198d112e3a6874305160a921d7c8f5091a11520acc37d075d020e0ac808701050e46479848d07210ea61b583a888930564061809f01050bb60ad82ec838b05640e2416182c2200c41942eb91ba15bc175433f867a257c19f433b868224a419d444791ea1162154c2a911cd111622a88f48887117c47a43ed87da23ca220c6b511c910fe35888e4887b1acc4724007800e1c22219c66911c50c7e18f88ec80030004387442f909623c2216c78511d505c60b884ae81c3038446e436f86de23ba1b6c36d11dd10ae1b588ee8853166c46e44278b322372212c59d11b9108e0ae856488431f4c476441f8f9e23b20e9c15303a5092e000824a882f1f4447644158eca23a2209c76311d110263c788ea880f1e3447544038f0e23aa1fbc78911d504d60ad813486430c844764323864623b2192c32511d9055e0ac808281cb039446e40dd81ba237206fc0df11b900e60ab80388333066447143ef87de23ca1fac3f711e50fce1fa88f287e30fcc4794195832a238a039c00300e50fae0ad85e883fb07f447241fb83f62392120c0070481080610088e487d3213c47843e78ca223821f2c75b11d10f8e32588e087bf214447843dd8eba23a21ddc76111d10af615e88ea8627211c478420788ae23d20f2c1590a65062e36f88e68013002425c40ed8806102447f404d91e2220c18981fe8097013402588e909e62382064c20701922ad45568aab01da032455a80eb15562ab455b85cb152e2a6c542818b14d205cc53540ed91ba0432067c0cf11dd03261dd81e5152e03b41ee83bb0192062c5438a6d03c60d6c0c081d7035a0e3c0ea89ff122e28021eec3bb11ba2a0454280c9031503b653f8a8501da062a064ca69019229aa1ecc0d301a204ca1ebc8dd0dce150413243d58462015c07b43d3966219cc599438f871e284a0f2c1e5153d0ab61568d62878f0ab46b043bb83ca2a820c0c181147d0d6e1ad8a4e87732394052823103f10ede4768721102e1f321dac75f11d10ece69f8d41087223ca1d7c8ed07020e1c47487210fa90b4e62782d318a10eae5c186c117090e9665087fd19450e865c186c717090e7633d81c1029600140a443979782063c5df439597222e4c5c18b8516ee255c5b74393989e1e64628436591de0d94498836e872309d41fb434f82a20fd216fc279069e052a0cdc19b11c50b060c786f911c610dc02e8184829f053c0a688e50df2238a131c36b12c20d9211cc88f11d507ce3fc87f5120107ae3db81e184c623d20d9c8dd01ca245407041ab8c4e18b409d418f91ce08e437f88e283070b0447a417991d202bc05a875a82ef18ec31e813a82eb0fc44794155886e0c720a0c15709b904fe09f814111c10406474874310f61d92074c04100ce04ca06ac0fb1252040204bcc4f05be3142005c177072205d40aa818915ba05e40f581e10016060c0c781ab157a2aac55f8a690366025c5358a69155a2aac51d8a3d01aa15e446e40979486295c04b8a691556292c074409794ca294c5318a79151a025c55141e183c229cc0f980eb151107ae0f980eb03d62a34552800b157d0e461b08b0682ef2c6c58c8391161205dc585439183122b6410d822b041b0d845824189841a0e440f28aa5031207ac54743919576079454f8a9715722ab449d8aaa83cb06245458a890366062e0bd8a6e831305ec0f08a7482f707941c883930312062c1c7817a87270604520439186b629421c7ca0f00be28421c4cbcd000e2f3a1c1cc07000a30221bfcc1506fe305460b828f11dd0dfe474837f182a23bc14a8c1686ff23ac3a38c1686eb33541d98cd285fb0dd417e88f11a6e221469a437591d20dd417e88f11a6a221c69b437591c234d42148d3685fb34d417e8d36855b0ab46af83131ab90ab647882ad1abe0cac6ae42ad855a23d21b4cd7b02e235f20f7cd83001236120f5c1e114f207bc1ad818f14a907860f58369030207821b4c35b14a5060651d818111ba024451e436195f6239c31f8afc84ef2fec479827717f107e60fc88e486bb238c0d28053032d0d6e52580a714990d5e5558aad0bc2177c0a54353829605740a4434f8e321d921a6c6bd0d7609e21a5c53b0d4d0cce18a833286931d0c43d887285cb0b9419cc79911d10cce3a982b8866334642038d1a865f1f2c476432d85ce0b840a4405991ca016404e81488407080c472432b88e60ca618988f0864f116c47a406b866e01ac19e431d84ea0fb218dc837107204ea18bc64d11c10c563a188ef070223a2189c8a908ee23d2187c5c502950c362d088dc838b071404140618e9e1d4409d405f80c2017c471430b87fa0ffc0a443098836107447f43078f4a1ebc0a543058f9a23b20ffc84911e101660fc81ff00b20c0e10581488603023c06e42ff900e20340a542fd884a220447442fb8cca238a17cc3f7128e0fc2030c0610a2223aa175c5370b35009601282eb11ea0bde25488ee855b35746af82ad115a23b2175c0251192239a013c6cd12010096012802705d60a9217ac2790ebd0bce59b8b4c85e32e0c1078b8485df1f5447642c3877a0b0a0cec8e3033a251c0cb42ed8be217a20b1cd4902c6352a175c8ef073d0ba6650834919450b8e477836485a331cc64442cf99be058467042c59ad2)) (q (ReplayFast.packedGroup 6 0x30b46214555966219f459945539a32218c68d44ff966206a4599435599420d5465143f391d61e5c27f417591e605d44ae83f28a9733f46874545966219ec599450596b22d8209ec13d03e105863cb85048183030436282a302c224022a1cb830d9e2e1217fcca105fe328a05fc2ef017e0c1229ac27307d910ee21d88e287ef0a4c1488132848723ac1fb89b3048514ce5988675166514c64798d0b055e12cc6888d210a2914be5f4826117d514b6663829919910fee5f481bb17d50fe61fd83f88a3b12ac23284ad197e12bc119851c8a4f1ae429342f985f223ca295c14b05be1c644c58412820323a4390810085f309cc17c452986360d22293c6bf1201149664c8cac810b02140ab452397d209745f5452180b6132a204c8eb04f2052c39584088a3f0df415c40b187c602c41f344ff89fe23aa28ec4b319e6145428dcd010a33344469045179a7e10ec6a0451588ce0dd40b783c7041a0b140f743f987f223fa289c6bd02951446477842b12c60ae2286cb6116ed13fe27f89b30a19141647484eb0a09143e43f83b48a1b23ac281888f0485141643f8501876a26b41dd44ff91d6140c44783f689fb23a413c814b0e36040227cc6bd0a9210f227bc53503c913d60ff811b07bd02de27583b5016e0c5a279c8e50c021aec22044ef823e03bc22044e791d221ec272c72101670f74059841489c311d410344df91da1c8445a830488ff23a4276888307b9013647887210bf20132194c47f06510ee6472849702a20ee21dbc8ed116a0eda26ec0cb019a04ca12ec1bb04ba23b226dc0cb019a12fa26cc5f710c60c4a25dc2790d9212ea15bc8f509260ada26bc8a511ea0cac0e3832689ab07340e582968407138c0a0414591ca08240a2820289a713940a0430180860c021e6c83f11ea0f3447944d1906a060c24688f2898304e40a681348417237406584c0838b032c0e2409d91ca082c04e81fc899f237429e85c304c9133647883df07d21c6c2fb814a824f0fa409381fe85bf0b7c474409381262372101c8e5040224b4101430191ba088418044cb808603340b38038899309cc12542c3858623d2263c8f508ea073419342b7856e23d2262c8f509261114261c1d1039e04ca260c8dd0442021c06e41a18342069413d44bf87960f2409944bd834206940a442f985f223ca0e2c0a3010e07121c6c57503c90a661c6881711d90a5e14b8299026512ee15186c304f112e641d80018e5a00020ddc1bb0e4623a2232ccad195e0ba464a8c771901118e46e80e51242037a0ebc1d7192d117e63e8c9688bb31f4648445b98aa31aa22ccc29187d0e266148c4486ff0e241bf439d97122e7a1cbcb8917490e3e5ae8b7287072d745bc435386a62d320fac1f5165109de5878b28845b07d45914213961e2c8a0ebc1d708ca31fa0ebc1d708c631b20ebc1d7072e315a0ebc1d7070631020ebc27703ae084c1168bf084ef09dc61541d7871e075c22f8bb6871f0da422e8ba086d30d8422d8b8a86c30d6c22c8b7486b70d6c1c78b5e86b70d4c1b48b4e86a708741b08b38843b07d410e8b2483eb08440fa8b1085c30b9c3ce879f05c20d4a17ec67503720e72156c8bf0c11086e467851682f705ec10d41ad82f62a6c0d6835b156508460bd821105fa2a720b1c1630559119e23382ac896f345c69344b59a2a349a259cd151a4912c667a8d06895f33d468244ad998608d2255cc9f1965127e64e8cb2893b327c658449b993a32c224acc73191512466258c60890f31346304485989a318a23ec227186906365d5818c88f72eb40c6447797022e52239cb7f172911b65c08b9688d72d545b4400b80162d12115c00b1685086e54d821082f7086c0bd8a70843729b454341ef9aea07ba106cd751af103260648b2c83ab0324595400b8192002c597418983aa2c4a064c46b041a08ac10d80c903122b6a235c1d5162d11a60ea8b1483df35dc0f7416f9ad605ba156cd5905590f1e6aa83c682c734cc0b144679a62058a11dcd2f04750dd6696823a846b334411a4233999e08ca167cccd059e0dd466c42cf859e3392232cc6908c7314c1cbcc3d070709dc613422797ee089a10fcbf5043d08665f9821886ff2fbc1094277845a0dfc1c18bed04ee2ff21c1c38318150dfe1bf8c18831b2ef40c641f7977607da0f1cbb903c50e265da81d6845b117c116838917660e5c5e1438987122f4222fcb9d08bb2e1c22dcb7108b32d6c1c7cb4b06d32cd41b0cb21043b07d45864211956206b20fac35b06c208741088ad3155e07d21b0c36115fd0d6e54c82fd94da2a0a0c0ca01030108f64ff818083df08f40f783691b0107be0f78d88847b08f417e83691afd0bf60f78d8682c7058c6a382fd1a79058e0b18d50847708ec6a282fd1a7508ee0b18d4e846b08d41ba8cdc846b0b3c674423384660dd466d4233859e339a113c227046609dc60242338706304a113c37f1841087e10f822704ee300a113c3831821087e1bf8c1e8433086410f82771801087e1c18c0e84330dfc60e42138426086413b8bfe84330e0c606421386fe306a0c6c18d04260e5c5e5421387122f620fbc23b03ee0e5c5e441f787122f5a0f1c23503c60e5c5e341e387122f520ebc23303ae0e5c5e241d787122f4a0eac1d5044e032456b821883ab0d8458141ad835a087c10981f715a906b61b08b008303) (ReplayFast.packedGroup 6 0x2cfa2f1cb3116662c7c4a68b1c845308a447942038ae2080a2f0c8c711cd099e1b8838506ee23fa125c267049516a647086e50b5109f6479848f04f910be478842f135e0fa22ecc5750aee04ea0d3c8eb00ba0e8c15e41a3834e068c47f41e58a6e0792017c39f005d05564798155086e09d44bb83ee88ef23bc1cd84768b472c2c13b88e116762cf427f8b1d042506f60de88e88adb23bc1d183f705c511de477828708ed159e167847f995232ac1d28c8d08b911de1bc836e88db23a438a847e884b2e0c10a8b8487f711dc2368b83170a2dec5b7895716d902f621280bd08510aa615484a911e908d619488a5029d030636680c0843308d41fd41e383c60862258c0c916810fee2d184b0844f168c681421f843e0fec1138c368877087c6194439843e30c2119ccc1046508a621c88eb112210ea112c22511c208a437888dc878700541e144d1879a134212bc2910ad908f647386fd04790956477839b050e0db2128c25111d2095c12a8567082912e63de84b8871b1a3429c838c89830594260434f91e6123c1a7457b80ae15ea2ebc79d065a1e7c25b4417882e23b2280c50111d10cae254832b113e0c9a13bc37f04ed049643f81248ba71c8443d83dc8ba313a420945cf8e4223a2257ccbf04650f0e25f8568878317cc1f5429587820f0c0994173852a23c2067c0cf02e6237207fc72108fd03f607e891b01fd11a623484ae8b9b3094616457b818a059c2bd421d843a0d4c17984ff1639169665482cf8b4a32ec16745cb90b2346a2e4c6970d2a04ea08ec11d029504465568aab022114be475839311d10b96627896718a10b7617282dd11d512a625488ee8a5b10f44d2843e89ef1a242a784f6852b17e443e81fe851f0a5414788eb0e8e23a228dc8e516da0eac5bb8b8c888f2384276852c87432374540852e86070dd42d1851a860300d425e420984120c0a160c8dd06fa23740668300829f23d424781c7088d042e0a782c082132e0c5c283a10da22402076c109021603b4126439597260e545b68b768b8f157c2a1814a8b8b030c06281328b7f32b46908cbf1a2208cc2dec5a31a010cee13a833a8b7714f40a5440f881e23ca12ec0f7125e03e20ddc25d037623a22dcc0a50679024e37385410851024604880928007161400181488403000c1a8814883fb05341f641f191ca080449381fc8337238c0cc891b033504e609c822103e1048e43d84cc817308c40c2403581f600d407b40a98152048c05c45b7987223ac62c8c5b0726309422c4129882a02cc094814a8b6b041404d80fc83830e2c1b741b996622ccc0dc81c1029116c61d685af814a0cda187c5c3061d16ae084810b11fd01c603881488b5323842fc887d07c514be108858288c311c4230451d8aee18a428384d28a2b11d418f44b782be052a229c0c711ba05cc0c541818302344c25b852f0a2908f62b5818a83130604229823d18be31c462c851c827f04fc58f88e311c22c2c27f8189164e2cea298c1810a6112b60c0851488d3114c25642cf88a60b3a1bfc13f08d10da61fd837e84330fec10c404f827e013c1b48ba4843f0fec10f447d87f611f22d3c13f031107d6027813f03e9032609f80c886c304fc0278360845b013c09f822c86a704fc0278352843b04fc027821c842304fc027821081d704fc02780ea86b704fc027835b16f111ae005846a83af04fc1fd804f03ad119e0c0846682c706040b1423b830208ea1bac18106e912c611e84b0895f08f4257423388a608ca11ac453198a08d22d2c23d19e1168e11e8cf284c315bc2b8813a837706ec13088ec8b430544100459f85e22e4220fc275066d105e20f89ad082d167606380fc85c3313c1708c508b332e0c10b8b848ae70a24146813286d723bc1be836a856b23d424982b484c7098c4774559955a172c55541ad91da31e417481ac83f7239424b815103f514be6918d0b1a1d14b637783e28a4734642c28d1a8a2f013c09f821d05e60d4c1e98b1e89e30b4c6218c231859115e3a087450275104625488f5118e239a115c74310e5075620888f2801704fc11581d5163a0ecc2cc800a83ab075400543b389fe2c2211ecceb079a33b209fcacf027e2b420c0c3b311d623cc6a085170ae5013e027818108ae08f2027c8e1009e06042ac88dd09e208f2027c8e9047a013c0c043fb87f623b4291852f11d1114e6648cc70b36114c29688e88b370e2c46e4599831203222c7c3d316151636476853f0b132034197415582aa23ca2c3c8f5091a0b0a2c2c86310c2052a26cc4d911e109b613683450675160e556810d1555160647888e90e36105409583128aff09d41cd834089f313e4472457d917222f4221457b808600e228fc51f11dd133647888e90296133438d812b082915e64c9842480a3171c2e48900804b00940288038883310c420c4573911e238a2b6c2550ad110b6475888f0a1610b2092c3b5024a0f722b4c2710495159e43d88f08717159c40e838b11d1159e40c88ec810b026404245658b9e1734480456387360d920dbc8e30cde18040db452b91d209e4295451d98de321c64c851c8ac323a413c814b0e36105216ac2d502911186247846083632cc40d88b328abf2e0c3658b848abb0f4c58f8212835b32040bdcc95195103ae0bd80eb035900c6018831e8ab7012c27680dc8ab308f402581808aaf))) (q (q (ReplayFast.packedGroup 6 0x441e144df8c5223ba1e3c6b711cd0efe343854e872f137c47642178c8e23ba05ac21711b902be05780b48187030c3034257877e095a0f1c7450a39070e02f81c2834b078c1cb4073878e06b2023c047020e0694029807284bf15cc12f454d8b56153447f46c986fa1442022c28d00891a6e0e781d10ae505960b38165026518a61438628808b059c02243e791de17d20f1c69b07cd013e02781e28127024c46e46bf8d0a1afa363c8f110f61c840ff429588e20a5410345478a8e108a09ec08708e204f2361c2950c9510863fd842084670bcc1c1417b82f608ca09fc13f0ca1168e2d186508caf316c32b469b8d362e3208bcaad022e2aaa348c3ad0d211b061fb85628d7f1b9c35bc9a703151ad646388f485771d0c14782ba82bf057c04b405180a2085a34dc3ab16dd187e1cf861e8c2b08c407b40e991ea18b426281d101d10976052823104b917d61cf86148a67089c68842d594fe2c2c29982f3000a0b52298cc4f18a217d4298426584ca10a22dbcb0b11c2238c58f84ff0d350b9632b82e50b6d1ace621869c8d631d0c147856311d51abe1cb82f117191ab61cf8690831323ac61c839303111aae47a848d03051aa647783d907291a96477838109b60d9a350cba703ed0aee15d82cc8bfb34642fe8d1a8d3f23940e383b886db0e7c1b645c7967619422a2c5450b8d14ce53f88dd16162384179821d0a660d5a17ec2fd16651a7662c86568d37084c17946998396073409945638ac623ba349c04b00920f72147c28f11dd1a4605083368a032054280468f934e21ca346c39f07b2098a33acc5d0936193c2348c850966326433a420985e62d8a035c06b04111a2e179838e8b330e5c5c682f30b3206e225bcca119460d5425b4689985e310a25bc80d096d19fe64a867d98b2195c64046118e42184233bc215000a171a0c4cc4303110e5e5b183968ceb16fc2564673800a0d5a241c1e316c62e8c1cbcb6d0a362ddc1cb43419746078a038c341006e01c21eac0a507a901d62418075068119c606880a101ed146625985bd0a3212b2280c2790a0119be27483b48cdb0f342c2c34911e106de47186f9036d0d9e1b388ee88ff34642c28d1a878f320c64a847f078e32a2335c09b01f905062ec813b0a0e0502332c72110f619922a6c22f01f50e362a6838c8cd323c4333c72110f622d40ff46658bee214a22dc45908b519863fd8416828b231c4734059828a016232fc537035518c6390832e83cb1a5c0f24265815e09922a7c6310c060f020f2c54f03c9000638b800089bf150426f465d902a1c841ee4659918e239a320c8c711cd0d466508351194518e640a8279020108066508ca306aa080417f45898a7a162210acb83042a2e12270c8f509c1140628084e905bd189e0ae814a8c3b26ec19745318f3a052a1e3c2e918ed0b161e382c4872b190447742d58c72189a0c0c395044e060429882d4843b18e430e821c8a2f0e540c0418998ca0e540c444b18c72187428b44ad872a12b222dcc6508b5013e30e8639009d1256632849485a3319416841f58c3a07d21b0c61d0c720d82116c61d04590d4e30e863906a503ae30e80ea85e718e4179435b8c7218741ad446b8c7211aa005c63900162d545b541d798ca18e430e84b103ad05be1ca816e858b0e54162465798ca31ba329c63916a5194631c8b508c9f319463844df902a137a326c279048513de13084f68c9723d42218953040d19261d182a48c8f0ae449a836e8a271aec2894045808a00e2216c823085919161ec82a48c830e7c166463f85e22db22c2c5fd02ba16121cbcb8f16b20e3a0a1c59507b904de1cb81e2826b050c09b8134882730e41728c3a872b23cc6b284991acd09665be839482eb054c24c8174842f09944c4825882f323bc06783a305c502d64748179016a26dc2094215842e08540a4463d91de0a3c06782a5073d18ee24688f28c732d1c0e48b488b3f23945b78b7b0b3d0726473869b03922392316c8f50926183e47a860f088903e608b80f885330a64474462991de0e04311439d8b7a34421b4c39d06d1189e30e83d311c206e4088821c8c4b23bc1b689650855188e47783a30c3f031c1b643a187160dba108c61d04220e8230eca69019e29aa1f3cb6316ee0f9a30dc439188d186647688150a820cba30bc8ef06fa1856063842a8c271d243a5813a8147028c19b461191e221ec1ef460f92f20c9a2acc68b0d1a04ea108c21101d6156454b41fd91e612fc13a81fc87d718ec1f544b786a2201c25b45af892e16ba2d8c275092e16c219fc34701360cfa196cc4f065a3142306c0a5066d182e0f18b8d1745175e62785d718a118260d682ce83c712c40f1436989620da20fbc4b103ed11ee258847a831b12c40c644b7896e052201cc0d300ae00e2031c8f304ea0e4403183ec88ab180c22a442f885e049c08f814a806f0d0401b8336878320e41e04607839a0284041450597220e541d585048c0b12a4463844289d723a413c82df09d614022fec40f03aa05222fdcb310cfe2cca2facc4f0f3e31421f3c2f117190b5667b8cfc80070754001411d816204741f34097989e314404b82d48007103c00145eb80c60fd2183cc4f060e31422f4c8eb086e017415e427d91e610dc13e45e7918e239a2f2c0a5073e0cda258cbb1044a2eba064c4b10192178c59340c98192) (ReplayFast.packedGroup 6 0xf1425386aa833f08c402e819e877723a41dd841485370a6c2514025804a04ca20cc16908310876258821d11c11186178854311c907f6040807b00fe07f20dfc8e311c206a4340411b91ba012c0df40b38166046a05fc381017d0d4e33888ee83e307c447a4177838e11820a0c1770281013e1a9804e8c9b231c47340b7816e2382319c6d711cd0a5614a88f48287050c4744623811a1bc22ffc6c911e90fe634688ee82db22d4332407980f205b2179c62311dd04c609882f2823f0fe447440ef81de047a2f7c6e311b916161e28584840718cc10145698d7e239a2aec5ff11b90ace15988f488431084476452d8d6e23d2177c2ef11d911ee23d88f48a4314b4472444191ca1b342204137831e04da284c2930a41053e0a788f487db0f242b441e58f7207921c6c7b907190ea60d883a8840b15742d1401d803a0064036406b91e606e41a7406580ca019c1f6402f846200ba01fc06b040900b6033802d007d00be052802e89a722bc459890081e7238443f84ed01e506ae0bb813b0c261764269416d91c206ac43f816c89470dec1b981a2888f231c473416d8bde111a01ac3a300ba00d201cc8e302d204cc01c805702da06720b8c4a302e113f6475888f0c99093e47482790e8619bc27e424b849e092a1ddc98907750a864758509111e0a82120c6e911cd043e117810f048118de31b88f2864b06ec19244c1898206564a481948cd70ef4479462386fa188a086c10d0b81022604484488c7f1bdc473463784d609f22decd211a2216f425782e91959185624983368c2318dc47345eb8bd60fb22e8c49911721112027c04f068116ce65582ce8b5f238c25e8149028e066a293c151046208120c3c5270f42061a282cb610b3e2df4282433d803e006404d827b0679166e14782e2837b205c0de414180c205021adc39b006f09d401b41a58c2223c2027c21106fe2c9c2e38b6306b60694027427384e616ba22dc4ed11061952103c8f508e20ef410342df902a1a9a05fc81706fa02fa08dc1ff07be046c16f4189987210ec0c440a1814203f21fcc7970ba10e1e082866a813f027c30a403982660a5c01c4383952e160c116436191ba205417542f38d8a12ea15ccc2308b506e61e683bd0d8d06c61c3859a80db2cc459981b911c20f4c47181b100d904de05385b301ed044e15c88ee81f70c2c1fc8053045e044c07d404f84220dfc59385c704260bcc1c18b5906c2013c31f81368a4f149c3d18186862f13b418b46fd8716085a260c18f098119fe0e38b6c89df0b4424d44e5846e002208fc11f0d9a13ba15cc4dd057107be29f81ee816f02dc47443e989ca23a207fc8e9102a03fc474411d823a0fa2155c81509da0aaa0d7c23111c901b60d7814880d301b403483ee8cb70b3c33f8ca880ab052411f8055059113060a9865b030907e6472823103f10b760e584c085b3017416e82d90a99018e479848d00c5191632288ee8b97172c68c4083839a020a0fcc8e5091e05440fc45a191ca123c2d0455d84ee171c2ae8648801f23cc246800e8c8b0e8c32243dd91d213b443f861307b9069e02e83a3034e1e6416446f78952231c47a41f7971a07da1c7c38f042216da0a1c81502851bd635e834a8b3310e42cc4189988e0622378c07d0bee07ba376c87b0e861a3a338c39b031e1bec33886d4831332340c4409391ba15c404946e98ad61472371c0490702037a30cc9bb0c31125662e8494850b23d41de848d05091b7e1c98c24831323ac4748c23072630b462e84950311001610980048b9f173c1ee46dd8e421d9a22dc8eb18720e4c22d46d991d21c8440a88e910f621cc1ee84e306351b5e130851c8dab0fdc3544585879a1612369c53f065d1b46474881509c60aaa336c60f0cda11122c2c3bd0b0909561c082548d9f0bfc65446798e5a10b2002cb5916da2394324850d000919864758c3b05a61aca0fec53d03f907ce12d867903e515a614885688b7f12cc64084ad193616fa281c8e50df21a1428142ef916a0bba101c509040518061cf85b882b31f740ac42ef8a7e198205fc0bf02520bba28dc43b188d057e0af830688930744224450391ca180435d851a881323ac13c84090a06090a366c99b058d108629e84208d4f14f43fd87d68b73124c2dc4513844a062a0f7c6850a261a9a0b7c16f03dd062e47386850df2062a051c49301450c1629b83048d9312340c1451b858e266c27944e18a360d02049c8dd102a138c04942b389c225f415946c192fa081a000c83700011afe373823c8d5f03ac1094599988e151662e8650800b1abc2cc8b8d05e600142a245ff80920e0406e45ed846a0c121f5c8390d2a17b42ff83ea8d6f1234222456788be159a1dbc0e501be118c04883b687072d645b083830d5d1a1e64d8cac8c9f014c185414f877a11c40a741f191ca123c0e3814f03ce07c223dc475029d07962b781e485fb0bf459840039a32000c68d42cd91de0e6c16641fd8296096c211400f8026003c0fe42bb857623ba10fc47b043d06360c6821e88fb11ec23e420d831a11f20b7c16f0419125632784948ca7193c64346518c9e3212064c0c90ca507de5d481f68c932cf43284499893223ca323c68d11dd140628088e88c531b044774607819e19222fac6c911dd0db61b688ee8a9f17d4477451d8d7e239a000c7b5000110b621688ea8787)) (q (ReplayFast.packedGroup 6 0x7da075c0eb0b8e19242f186ae8abf157c593864907a62c2c357446b91da1c8445a8619072d0ff623583fc831b002c13b83fb0a8606322bdc00b04ee0fec2cf818c8247048c474400d8d7a00320fac55f03e915e662f86508983317c329448598ba194a21dc43b090910e621d8c48881f10e42424341971e0d02064c0c916c909de0648b6680170324005421d843a2d8a108c21104ed0dfe108837e81d703ac13b43df802a13021d8c40f11b905fe1ef88f48207040c473417d82fe05f2179c2f311dd00261d88008890f121c476431d863a23ca141c28311d105de1de81768847231c47a420f8a92108a03cc20f11b901de03b807881df03bc47242038e8a080a2b4c39f04b90ff61fd83fc831b1a840c643fd87fa06321a4c88f0691157e075837e8a8723945b683ab0cb9145e54b858303e9132647382418df60902260c4bf0991122e061857285730ae4474429991c223a446e80bd01e604940a540e191ba06cc14c80e0813f0e8c04f425591c6063c0a984c08273072c09c409f80ba027a11bc25511dd002611b848b094a0022287c1b10855142e477839f06d512860de881507ce23721bdc37d0a9d0656471843702a20dec118805d0329121e45a8630835b32340d643e3809601241f1431d891a0c72211c53f0d7a1fec211447f831e1102207c8e909d202bc21340bd91ba13b405e401d9a32346c430840f16622ccc00e855508fe238433d84ff11c50b9633082e50d39120e47486130a1d11e647388c7096223ca16fc24505bd116634e865708261162217c01d0bf619da1bdc8e300ba10dc05c427d91e609c413e428591ea11c4142430d914e0c9a111ccf719fa1bdc28b417188f2088c1bd8170841f15e418641f98d96083c47240f191e62394114888f11c608c40fc815101e20d960ca8184840b0fdc322413d827a2c2c37588e6836b23ac1cd81b4827b04f437388e6827b1904217813f11ce04f41b2820511de239c1088a7f07021bdc2a7436591ea23a4475888f0c6a23cc2c284a0828323ac0a080610cf104f647386f702790a562e988e8827b23bc10283a3042229fc32088f5027a23bc10283a3042229fc1498364827b04f434c829106c904f6102821114fe190447a842f11c2089409e88ef040a084453f85970b2a0e8c063861704c60a9424188ec827b23c409e8294890723a414785d2885f1bac473440b8a16120a1ffc8eb074617a21e9c8e3163a0f4c16a43fd8a0a1a82126c8ef0362144206ac3fd07fe09341cf80d50b6a193a1efc4c303c10466478842f0232102c1ef436191d2237427686eb01fe0d8430943af91ea0f241d742dd87960b72242c485090e104c6234005800a239c2f386f70d5623ca25dcb910cfe2dea137c3ad014a09bc30a42138422084a250c8e70bc21bdc355448390461702228c25303050d363738541116a188a098c4a1094a23fa013c7950f2604c401384ba818b0314474400d91d21aec1a6800c860323a42af85430189040e37c83bf0c65036e01484c2818b09e4006c66f0ac1001602084510d820014471813f0906239c2db821114fe003406240b991c6054405c40c591c203ac1088a7f0af60a3c54b8a810ad6015c22880c504222a0406d83e6818b03141de88f2818b114406288ef073e0dac47688e9039223c443d872102860f1c346818f020508e621c8491188e0b4433a410391ca0294081400d8022003435b400591ce23cc1e283bd11e21b04008800d08a201041e68635000a168c108856914fe08e4008800d0d6d08e6474828b0601001624188f3078a0ef447886c10022114402083cd0d8a0014474887b11de18941ec868f059a08e2362c8f3077a23c41e286c1079a1b1400288e88d8b0a3c43d868f111e23bc14988ea800b1b04008800d08a2010435b8a7f04222e6400283408c4b0a3c354411f823e1e5c27486248d83073425f88f28d7f071c0c588e48b8b2d640e38b61173223945b68b77068219dc5c64569851e084453f85c506661914475430191de0f64152826307ee23a4475888f0b0905f60be830085ab2c9c2e34005838e16dc585827711c2072431a88ef008a0b5458e800485ab238446e85b71616011458e821305aa15a454b428b90f61a3c477888f05151ade47785730702044a353cb990d41120e0e38b9909050bce1fb82f281db03b407e412591d213b4092468d91ce1bec1e3400f91e610dc007465d96f62e4218bc87f062d175e4758c3907261aca2aac5fb0aa916ae2eb869c857b017c1478275073610dc3bc82bc861f0c3c2d542cb859623d2123c24711e916ae37385aa8bd323ac13885e88a8f151c4704627918e23d20a6c8e300ba238c0a684370309170e47a848f0889102e38d814a843714f420541c38cba23a2033c21b038500ae033802b02650a0e40a82828b5714ec05a40f980a603e20e0c39b0381151e27683e2879f23cc26483cf05f1102e2e187fb0a8d101627185d281db03b4202840b0b55115e09d84570405048e09188f08c4b26bc1da45358a6a23ca165c48d0595156e1be855a85570aac47445558aaa189c036426d891a09b22dec05301a90e661cc83730c4912b647583ad04ea17a2093c8f10bf221f409344ab9902326c2558469096616f42564681859e0ba465440018e9e0002193c8f50d820c9a338c275075a0d0a332c81509da220c36e44b191ea) (q (ReplayFast.packedGroup 6 0x18ac479848d073e09b419e847501ae1bdc2c783f109a2131c16e84bd0792161425f834907b2059411480570856066c0cb838b02a6063c23683c10c65035e46388f5073e23742548616817723c425482c2810f23cc46388f5010e23c41de848d0952060a043c0070bf223b402f88e9118e23d447988b503721234254818280bf231c006c8f511e61234254818307960f243234007918e23d4479800711e20ef447a88f3091a12a40c14007800e23bc46388f511e6123425482c319ee32dc4d38c3917322db447283ab1616169c0058473010e308c10688eb11d20e4c24888e109fe342c6a98d29073e09b419e8617097a29fc0f681f904ee150c35081891a32060c26884c707920f6c1f0834902ca066a003c08711d221ec475874300be1b9c46388f511ca1a144768541069a22d446188150e421404243810109ce00341a588090176035c3ca85f3118a12a44d382a309a21bcc0038349058e06fc0e982ad0d05021e46388f511de2384479848d09520e7c022826301a212fc0c1405f918e23d425488e111e623bc246805f118e23d425488f3091a099c63b88ed196e269c46388f509522c2c2d38a8103da09dc2a188e109fe23cc2468d0b187223ac6a98d29191a2e640c686a10302231c47a84a911ba23bc479848d010e136c0c1408791ba238411088ef118e23d425488dd07020d9c14488e111e6157416e80870d6d06064748c230726103c30d82d10a8a326424f81f9185a310c34e8c8108ca3254257821903020b3c6548ca119460d544068003031233dc1de818284cf23c41de818283f32c2c0f688f509c20014104866d0426223c58f413191ea12341de8182820f30e4475851b044d01d630f88ee804b0fdc012407191e60ef41c8400991e609d435680c700ba0e6c21b800f001212fc1fa83f70bd601d403882c9020e0b5c16d822f0262099a0a4cc2f18860b9209ac1350291025e5c281f91705008e0118021012d108e03d807d05a50236040808d05a5006e00c801b012d010e0218422812b23b412d8094844f151436f81288447231c47a407385721172033c073059d010e46e804311c223bc0638067044e088c476850a844f237447788e907020d9c144828d0d31088e47988c70bf222d40dc86aa835b354c47681ad059e089c479858704450f9613b84bb0d4d02b645a85530a46096c36940ab815a02ac1f2416d81de05b2021c8ef0086237447580670a1223cc00b8698882f230c462818686bf23ac47985a3095907a668c8d1b0b96148c42f856481bb0b44094849d08d216fa021c8ef008623b4479848d118e017e0c182c107920c3a021c06711de269c0f488f3091a231c47488dd00be07740e681db0306161426d84bf0ede010c265810101ba0d7c28741e991ba019c47988c703d10f8e2a982fe8597003c31441e991de12340e581cd030615cc352411b895e354c28c406780ce23a4479811b03d10af647782bd0a5907a646388dd11c21b9447780c70c5617e443e83e3070207a4193416b91de0e0408981e08237237403388e911e623bc0248381088e14b419384db03d1044e47783c90796044a033c8f300ce23ba003c6e10de61ae400340958a721ee420b4067891a019c463860e80cf231c22a887b0a5a0f340b582cb0d1e198c1e58327075e0fe4026872110f612841f48295082a025408d876f00cd115615988ec824f1a1437388e1023a17e437a41138b6e044a08ec8f111c218ac43e85f9024e047215ec3cb0b6e1a920b5c743057a23aa0b4c16b02d2115222cc45919010bd604082f484672dbc11988e48473165c2bd86a10471023e0dd808e8b430f6404f813281ef0e8c1fb80d101ed14c634e84c089e320443c983b489cb0e2c1be80bc81ef00cc07b448991ea11bc36142498492071c2d043a789120e9c272430b8a3613c2094cc2d025108ce1048530822b082411940fb8616045407d458f91c217e414044ad91d612b4479457987ee158a27dc3cb02fd110e24683bd088512b6256800f07ed04a621c85d281af035c09444ab91da31e4255445591c217e422a406780ce13ea1fac8f3091a12fc1fa43598e820d622afcb1d11c6157c116858e89e3151427885788a632ddc297c2f10c151456244848111fd0d0e1d28c8d1929023e047851484f709ec1a144b98d5a011425f41b391ba06cc07280e10096173a251c54316b21412050c8ef073619141ec80a107ed10fe194832687e3231c47a848d0c090c3e47a8699056506de31081b685eb0c3c46e40bd91d202f417a4389985e0e221f7c8f307de25f41f8430d86520c321acc715097105ae0b5861111c5095621e852104aa10fa196cb990d410c1e68c885f1a3501ce6468072806f123401b42d3860e14c447482d311d5025e04b832d0a5d068e47681a309460c8e1ac832287a707b41e98b0a892f09d424b83ad0c19157e58e855e8aab155434545d38a8a15e4209c413188516f663b87c918f1163e104858f0439115647088830a8d0ffe3178454802f23ac00b801507ee0ffa083c1070b7908463bb8771082907ee47280a50772253c0fd41ed8422171c32485e3042507a60f481ed01b90d961b288e28b6f07142b9455b811e156a036c36900da1a2a2dac2330c160d04178854c80a3014446e45a3891a09d4348441f891a107a2cbc2770b3d15365b6868a86ef0ddc2a6459596ee) (ReplayFast.packedGroup 6 0x20611188ef01021044479848f118e071c05282b503ce149a040ca8106fe002c04784ff163e2c9c2e3827707f6001c475804f019a23bc20880431872150c04088ef022610442854081810223bc1c0841107cd02064748c23072611f424880811616084c10480d511d603e44748743019a21ec65b88c71aa623bc208800711e6023c694817f015a33dc098408191d623a43a1872110f60e3400088b50dca17e40d5826901010256168849c81030204093404f918e269c477841111d623cc111804f163e223c04a848f02e60e044748585030505ce477841107cd02560278b1f0df205f434288ef0822010c07c89a7019a22d4003850302e623ac3a184fd06920fcc04a84f905de0c6c3f187e7054105ce474838111de10441f3404f82fa2a041bf800b011e13fc28b85c704ee0fec2c18a9701f232dc4638d5311de10444758007019a22d447982231a520e0c104825903022e64350821f031206c41c08315052a04044748c230eb21c84207814f19ee02b40278b0b09a205ca0c4c8ef08220f9a0c0ca8106fe023c27f85170b8e09dc1c1820904b205f400583fb01f232dc4638d5311de10444758007019a23cc69480d5043e05fc21d83e703620e0418a8295020223a43ac80ad19ee04c20bfc4ff04122e64270417d91de1044089850a813f0f2c04f41558b5632020a3c8f3079209f2066c2230952033208ec3b90d360db2044c8f302a2123c1188089042e0d940328029098612fc46381e0822723bc06340cd91de23b41be80c708560e7a058c8c70bea23cc06684db04fa05fa047c8e1028e0f34477841110fa1b942fc862b0162088c47983bd011e22d40dc811d11d202041c088e50225023e111814711de23cc26d88e1079a1044476851f06fa0ef41e488c70c5616a404781550619023e47688e110fa17e404781fe82ab0c3c0ed828d0ab623a20a3c8f3118e23bc20886aa824f23ac411883907d6052c38f872b10a604ac09389b9080501564748c2300a9049e4758823080d03ee3fd853f090e0932077c5f701de0c4a07cc47911dd00ce01981c30b16083a056c3a518ee23a43908c231a1630b42eb80dd09420fa40564081810207ba06dc06501b503564728b6d0756165204fc8f3086e0e8c31b827d02a2027c0ca817d02ca067a05ac8eb072630e430d84951a1623c41578cf91aa630b42eb803f09560e9406e858718ed001e46380068147100442940878462035203ac5cb060e064c0f44071984623a44758c3907261662037c55506d1015661685d680670d34280400791ea00cc4798007078a12340c14033800e23d425388ee805f08bc184400d87160de4236874111d100260d781fa800f001c46388f5001a23bc1cd88f3001209d447280a309520b2a006c007118e23d446e88f3001a09d424688e511de1792004c02f0dca001c46388f50d0a23bc1cd80c7046e23a401988f10bf2002434682f70aea15dc1b5831b0cce23b2004c8e911de23cc2468275086e003c00485a306be0bcc14988ed00ea069c0de8100806723d447788f304ea12341cd833705ee0b2c019860e801b231c47a88f3091a001c13a8437001e00bc477805d075a0d7c2d1835b0afe0fdc164806f001a23cc13a843711ea23bc007887f09da1d0c0d3805511e609d421b81a700ba0eb416488f5091a05540a3823f0dee07041da405591e21bdc33282170c8a23b418883c2801b23a4006807100aa23b42f583cd077a23c445a812680e31bdc23b4063991a119401f8c9880a3323424f849b19320ba463b8128807f121420984c0806f23cc21b83ad01f601c2017c007075a231c47a84a911de00bc47688f3001e12342d1857f07ee15b41b7864501a60c441ef402f918e23d4477800711c2003446388f5095223a425088ef000e00bc46388f511de12a400388f3001e12342d183bd08860fdc1e78644805f23c4479800f06be10dc13a85a302020fdc0d3400d91e6123419d805d075a10dc13a85a3001e0fdc164806f006e12e40318054800f231c47a84a9118e001c02888c711ea001c017800d11e6124c01f88f10cd60a72028c2b711d901162e58307120100fe47a88e90bf222d40dc86aa801b231c006402f918e23d44778cb70952230c462808719ee23c458585a7173230e44758d531a5232344798d0b016a1b9c01f8a7f03da00bc47988c711ea12a44708007008900be4748c2307261d0c43d802f048215ac07c88ed18f20ba411c85cb0aa60c1c17a827900a2000c12783bb01220d1c0d8832481f315ac47888e910f61d0c37384a9116a205439084cf09a202ca017c007118e23d407c88e90dce150401740f9856e23b2022c8f511de0e7c022827309f60fe201fc0b5118e001c47a84a911e600fc120869e81af23cc47a84a9038e0af205ac8f311de231c4708007016a231c00388f50952237404380d7118e001c47988dd11ea071c15e40d791d623d447784a901ad02d605a88ec81af23c4474872110f61d0c45a860106f612842c684d1016500fe47a88ef0ad208c4052839f07ce015c2ce827301b205fc22484be805f0544249802f046202941cf81c7007d02d646e88f508f60b040e284be805f0e7c0528231005e03e406780b481771b3c1674087918e001c0a788f280bf17643464007918e23d4479848d010e02ec47588e50d0a001c04388c711ea23bc02f88e90e86))))) (q (q (q (ReplayFast.packedGroup 6 0x11c403588f282b30ba40ac88ec80db2d641aa835100da056604b84250401055e37b8156826b079437c88e9102a080c00081010b92115c46188c50c0604d20abc8eb02b2058c0ab816a822701c46118c390c36323447588e90726015461680d700c6320468c8d1b0aa612bc64a81d50402044a0b5c8e911c6223c31a887b02d623cc25888ee82d708ac1e686ab11e5058e37b815711e623d435583cb07920fe20b0c635111e080c294415f987223ac350861b044e1514305809705c105660ab88f511e211c437b806b11e5046e08d8c8082af231c47341518c7223a20a4c8e90e42220c155414796b20074291868b08c20da204fc6eb11de0e7c22982e308560a3c0068261013d050668584b4826f0abc47941178b6a182c1168117042904d6013844082630dfc1e9412798ee01c208fc8e10dde010a08ec39f070d046e0a4805482270e7406cc49d0b4a11a467e84b51a1e348c06c40dd9a520372086c01b0cb502d661c861b11d60e4c24a88f311e20abc67c8d0b016a035a076c0ed03d903ee694837481f308ec05240f59a3a03c667b854a81d323a43a18160814b029407440ef870215cc1b840d78a3630b40288c4308d21a74259806301ad00fe242803f0726173206dc0a70b4a14cc06d40ed87660b5206cc0a701b103a6051816e81cb3254211867c806703ac1d9803281bf126c29284690235037605380db9a42036606c816e81af029c25780d702dd03661ba80a281af0c0c05140d5987223ac24886df081d033664d8cae817f326424f40b1993232ba005c00b08e502b600583fa814f354c23340a59aa6058a051cd53058902860d884110855027e1bc84e4811f24c41bb408989e223a2043c11f11d1020625283a680d7110c47a405f836e238a027c41d02e10136185810680970b9c19c4043862e2382007c00f118e23d201bc5011501003e00788ef0822231c47888f3077a23cc3554035843e103c05a403383ea171a007c2230952001c0668035071a00cc01b88f3001e09042b5804311d60a3c2b14043800e00043a88042806b00cc01b8223011e23bc01a80c711d60cca019c03311d200dc46380d68087150437388b50446156409d83c70be6063c1244033806e003c003822311de11ac021800701f2003c477822308d60df401b803311e60544047804b079a20d40f8404b8c2e0a2c37682290111010e05888ea806f088c254800711de003c0638043006e0a3c28f846a80872394019803791d223bc1c083e68067003c47780c7019a23cc003846b006e11ac43d80c7118e00cc28f828d05120c3a01bc5f511d5003e11184a9118e001c11180cd11e6010c21b804b11d2003c477808f006a0e340268509028e130c247860f006e023c11188f3001e23bc0218509028e130c26d85c2809b1d2c309831b0be601aa01bc007009623a406688ef0446023c021800f0bea03ec284814709861c8443d88f3086e22d402681b109ce00dc1e6834f03d6136405f404d8086144201bc4f5099900d60a3850911e6013c2d0400f844612a400785630085003e4778043044612a400780cb0595003e47780070096003c066804311e600dc474828f11ca1c8443d81b106fa0d8c20a80fb082e139c47285510df61a14474872110f622d41118441087a00d407784cd0296096c41b88390b020cbc351805e806f010c47784110a2100d61de817507a215f2007c8ef018e010c4b1828f019a001c47288c70d0a012c474872110f623cc1118411118623142fa80fb07ce06c41c284e7082a148c0c3800f079a013401a8105031e03f40538253006e1112026c8ef070a0a3c02588e910f6033439081b1082a001c02180c7044617d407d84e70a46003c1e688f3086e0e9c02e8963052223944638685011e00dc22285d10902095416c80a7026e011c07680fd088203640a9815707de0fdc0b2826b026900de02188ef0446023c28482910d31003e540837f001623941d58b6d08e6012c611808f09fe145c2e382770a8611f400380f904462a5c196840f11de010c28482911732033447480c70bea03ec4798437074e160c4b1828f118e354c342887b074a34a434787711876003c0af82d3006a063c0b6400f801e138434c821d064e2c2c238804c801f30b435985f518ee32dc68580dd001e02841c3803719ed013e063809e809723bc02182870822158a021c8eb019a001c47784110096013c4748743008610b445a808707cd010e4778411134e231c021804b009e0202043c7eb02b101ae390887b116a23cc33380a300d5020647588e90446023c47788e511e6054404088e50462031c47981510452021c47988e5091e08a407880db06c9021e1b280f5054902062c281f0809f088c477804311ca23cc4638411038e05aa025c22311de010c47288f302a2123c20888c7134e23ac063804b11d2013c4478585073e09741ea84c5032214d2027c8eb009623a4540837f0086001c07c8223011e23bc4728b9909fe145c2e3857b04ee167c3508c23081e1d0c43d80c711e6123c65b88c71aa610440668d29163e0e0c11983e706fa02b467b839f010e0f541ca80e9077a0be2025c22311de010c47288f3018e0e0408e404391de104402189a7019a001c4758001116a023c089804f071a1bec2a8882301020efc0a085d90096144c08684630bde039406f88e9012206c4390861d076d) (ReplayFast.packedGroup 6 0x984294831b053e0fac1768229111a230c36d845b0ac2054c01381a90a92094c0cd806502c9027647388c3011101164708b0b000a13fc10980550d1600fc022838b0055011618083690572320c06880df18f207941d28721000204040bf86d102761e443c986ed07d60d5c44688c302a2009c2a481fd0436176c54b804503ae027206dc43711d20fb413881bb02450306474874310f623b4089881503ca1c84000810107d21bb408c86d102761e543c9888d0ed61dbc1f5827f1186036c2a480c109a6176c0fe40df81a212bc685845f01be14cc174858719ee0362015c8ef0d560e7c015842a8113238c00684ff11d20e4c53f837f16b205b46118b99041a2c7c0768059030e032428286a7081e23740e4816311ce071c0e581cd017a062461c861b092a052463c8071015621ec3a184ed01121bac4a888e5118e342c6948b6d16c22ddc65b83c70d1a23143798117008a015464080d1095e086425980a702de028c1ba8d21073a01ac67b400d82c6239c47788e910f623740798743025a00340c980cf073e10aa0c9c8dd00b2239c0c381cb039a18ac375819111de231c355839f0056010a0c8c8e700b2061c46381cb031b1aac1e486a8831323bc474874307ee10dc0c440bd831a23ca006c8dd071623a427686eb001a098405e418d91de239c46384b083130e8c0b583a107da09c40d38250830f239c46388f482e7231c47a405980b223d446388e6828f231c47a412d91c217c41404123834e0eea081c00300f6051a034c069064102a6067859a80b3016447988e70952231c296405980b20ef4479405980b2239c05488e9095223c426888f10bee12a4463866911da0acc47940a991de11e447381030152231c25482b68153040c47388c7095218b446e88e911da205402c85410206239c4d388c70dce12a4478887b08d60e5c45a8721090e001c1d8824711c60f341a48669025a23ac2f980a90736133440685b8822323a446e88e109da1b9c40a809305d60442081c8e70206231c25488f3077a14b2081c8f300b2239447389a70952040c46382b2820723c446e86e711d223b42358541102a22d43908007090e0ec4471818b020615bc31e883702c2048c31d88eb101a15fc479412d91e2237437388ed0a8220540d283d7090e0994096412b91d223c443d88b511d22054390829507d219a40d283bb09c604ac0b9418186b2080c1ff82a709ee115a0bdc8e50a921af42904177991a0ba40bd41738e4222d42f985f705be052a088c8e911c213b403b887f02e604ea057ca7f026223742af8209155a2aac08885df05f901e64748721116a237440a854110f601e40bf81ff09ea17cc12d86130fae0a54271824480f323a446e84e9015e01e2099c12506ad048609b8cf680b312a402c411991d20844376411391d223b440a8721079a05fc47981e50a6e1ee42f688e481bf117c34040d185d21a1a055c2e9093901660b188e911ba23bc479805910f6123c05588ed0e42205406888eb0e86044c46e88e9015623b440a81630e42016447980df015623a406888eb11ba058c47388f30e86231c0c0411382ee135c26880b302261802068c8f300b216c446e88e9015623b440a81630e42016447980df11e6016447388ef118e23a406888e711e623740b180ab118e0602089c58911d9037e1e6817f046a07ac18240d18896078406880d3097d02ae47988e7118e0aca02cc8e902c621ec47988ef11ce308c53f837f16b205b406488dd11ca2db40c388ed18ee205402c88eb18720e4c3a1814906022c2c32e81ed08fa2d842488b7705a207dc47580ab11d223b440a874310f60c0463b8b990c16231c25882851a5233dc6858cb7022502ae47688e910f61c843688743102a0794000813b07d6031421080db0f6e10fa02cc8dd02c6239c47788f3030e231c47488ed102a1c8443d8059042212c426886ec80b323740b1805911ce23bc47988e5030e231c05580170312037a055c8e711de23cc463818d11ce239446e816311e6061c46388ed03ca05fc0c088dd02c6061c47388ef11e6231c47288e90e961d242e488ed03ca05fc47186130c060fac37c81330c6a2054390887b1186231443482fb086602ac09081f311d223b440a8207064e112c194845301b60cbc08c8591057d06362d1852d075e0f2c102418985ba23b40f2817f03020f641d1828f0549060647488ed0e4221ec1038327065213d40c081a4830f23cc47388c70565037e02d80de81b723b43fd80da82eb1bf40624117952e2d6453f88dd022e16d40ba860a830323a447688150e4221ec273841504b604ac2dd832e82ff23a440a8837107204ec309840480b312a446e817f019e058c47488e100b223b415d80fe80b323cc02c8475064d05fe479805911c2058c46e88e70dd605fc15988ec82ff237447488e109da220c0b988150852197c46e88e9102a1c84470888309da10a42a385370be20f7206dc53d065d0276257849d043212cc06d4059918e239a010c01911ca008404e894500b105f62b5868c82eb08b404b86728267239409d85c90c06110206fc2dd0b4604ca02dc8eb086e016c14981b481af323406b80df02b2182a0b9c8e90e920a0a0b8cc95003619f2021c8dd11d20a0447080430c8612a42cd80a1016e0a620b1c163082223ba0b6c0c9015905ae1d183d905c5058e47885e711ea)) (q (ReplayFast.packedGroup 6 0x231c47986aa805f23c40f2817f0255005e00888eb11d21d0c013803d005e179c00b402f804e23cc1e288e711ca2374474801111d6001c01e802f0df2002402c81c911e2060401f88e50df2140c474803d10f604d4018851c807f1af42a48450807b129c477402f8c9a23cc2c3802e8073161c479402f91d2002446e88e711e2163c013801111d623cc46e800911ce193402c8007005e23cc01388dd0012239c02c8011000e193401e402f91de23a406783990ae215bc47186e711e205a43a1831b0256238c2188081078a13540c1803908321204017403191de23a413c80c502ea0eec1c581bb0e2a09840ad829708ea00c201ec8e311d623a437388f102d21d0c47288ef0a3a21bc095818f0073238c218835d01020f140ef81db03b207740e581cd09aa060c02784190902106c01c824b0b5e068c087851506e60c8a013c17311cd001e00488e7000e00f4013803f118e239a01ec11111d9009e47388c711e9001e02c803d038e004402c803d11ce009c4758009000e239402f800500aa23744748c2314fe0dfc098809707ca0e4c13b80ad097611f42078c390c3612540288c2d00c6010c47888c7095223cc1de86aa808723941a688ed18f232040bb82190aa623cc68584b311ca0d3447685530392001c47186f909e612642548c8d196e18242998d2111420b0c07a80f8804f23bc02c803d038e00f446e88e90012004447588e70086231c476881514fe0dfc003813104ee02b44718203163a0e4c61c8c2311ca128c25486f908fa1a9c2488b99004e12c447940279a521d0c2648635111e147454b8cb70ade009c29480af09c202d2021c03d0bce00fe47788e9002223ac00488e7000e23cc47184a90b0e23c4258805a807b239c46388f4802f161c479401586aa1692008c0150022002408888e6802b005c2548017002a071c02c401591de005c02c801505260a4434c401591ba239c47780090dce0054472863500b2072437c84530599005600b805911de005414882930d31005600a80cf0599005600488dd11ca1324471805d11ce23bc373805903920f1c0c7801501ee00f408588f2802b237402c800911ce005c00a86e703920f1c0c788c711e6238c02e843706ca00ec1de848d0d520f3c0354015802e016401f88dd11d2239c00a88ef001223c4008809303ca0c6c03c83a3015204aa01fc1c711c9005e35a88e6802b005417b801500b223bc00b88dd00b20024473801511de001c47186350dce23940c5860705260a4434c401783a2073c13786d4802b1ad4473401180221bdc473401191da016400a801103a2073c2b688ef126a034c1ec83f70cb20dbc47984bf07da0c643254011802a239c008863511ba002437380590392239437c88ef08a60e8c171829305221a6200ac8e7118e23d2008c8e711da002402c88e911ba23bc01f80150b1e23c400b81d1039e0fdc0a28489002205aa00bc8dd002a23a400488e711c218ac08f887f09da03cc03b88e3000e23bc3738059039223941d18017019e15bc287844b090602dc092812f029614ec46188c50db6109c27c85db0bba0ac200bc8dd001223a447380150b1e016401f88ed11c223bc1d1862b11e21b9c0e483c7031e010c479825707b200f40a6401580b200fc0e388f30012237447284c911de23b401f8059002a063c28e817905260a4434c401591c610dc02e88ef06ca00ec07b816b002a062400b403f8446239a013ca7f11ba084c11681331615009664682e90a49002600488f2801b0dd437b80a48013239c4778059001223ac46388f5039607341fb84a9031900264748163008a21ec6948a7f06fe2d640b68c23173208344738cb7001a3234064805911ba0e4c3a18d0b004a20540a4802709ce2c2c0f68b610a0a1a84207800911d21c8440a887b02320f3441a86f70d55002661c81570c3613fc0048495028e0c0402d8951038e001458f8b6d185a01541098b770d1600fc0318369095e0ae46418067192a14cc46386f700d633dc06b83e301b1019609b80f0804b239c0b1804511d21d0c1c9887b1a5229fc1bf8b5902da308c5cc820d196e003464680c900b223744768c7905d2016c4718b1f004a03b461c8b610a0a124435082d100e2126c29284af0432002403288c711cd019647a81c7039607345b68b770dee32dc0d6802b00aa0e2c180860a805700ac10b405b918e18d447a86f709a20d22012c8ed001a125c47288ef07360cfc474874302c621ec473805911ba238c02e843700b6009446388e6804b23d40e581cd04da0fdc06d83d902ca00942d7405b90f6072447080f3025a13b4463862b0dee23d4355809f03960f241a9404591de12c446388e6804f23a446e88e1025a0d82006c187095223cc0c388ef00b207340e585e1001a23ac1fb818c801b00340c388e70bc218d4474888f0b0a1aaa006c8f311c601640c3800d11de239c0e6895100b612fc1f8400d82c602f402c8187038e239447388dd018212a446e805902c6239c0c381c7017a23a46858743072621ec6948a7f06fe2d640b68c23173208344718b1f01da032428286a7081e2db447281cd039632dc0c48c390c3612544638191008a064446e80590392058c4738187038e02f4474874310f6238c47281cd09da1bac315800d004e23a446e88ef0716206c04480cf073e10aa013c08708da0ed404e856f0ae2) (ReplayFast.packedGroup 6 0x214009800f16b21414350862b11d60d2447180211872308c056820d072612440ae80e90a46123465b8d0b0e4221f467b835500320fac2f884eb03fe0cac2de8076811f023c0008c8d003611a401f839d095e14942a2853118ee155c2e28090811f172400f88e100f223c443e8083001a17643468225020a06ca042c079007a23c2009c08111de00ec149801f11c201e4478800d11d218fc358887d0d1e08a400980a3013200e2040c63f11de003404383cb00c60f2435b81cd010901ce06180c7010e0e7c03940798c4e18fc47983bd010d007e313801f11e211c447984a900d5007e00f807880ff23cc031808680b3018c047403b801a18fc2b1401f91de189c479801f079a18fc043401f90f6003431f86b10d1e08a400f856305220a4c00980a309ba0734042401f801a18fc35889a711e6123400f815d11d60d24471808b0442021c01083bd00c60414041872110f6003403f80810d260724073832b070202ca009c8f300260f2c02c803b06390206041872110f6003403f81b30d26027c0738381000d007e041800d013604141cf80c701fa238c31a8627003e0ca445a808b018604e4053834911d618fc314401f814e23cc313848d073e00340638105013603f4471863501061c8443d801f00320d2447584df04ea19c420f827b0ffa18fc05086b1065e0a541108080814f18fc01e40a58dd6027a03bc5c5009b155c33e804d00ed008647281c70926008202bc1ed027a2a02007c63f11d6015c473800f11c618d4447807911e61614043405780ae239a041c8ef0c7e23b4006837d07cd00e600680cb010500d601c8034809f013c00640a38af223ba04fc17d11cd00f6268803c80df16dc006406389b60032005c00b00c500fe2598039007e00d601a806e80f301e40064035806a028a00bc035002d01de01a807680b300d402c4045806a011201cc0350071015601a8054802b00d400a406b806a01aa04ec035048d024e01a84b0812300d4159408f806a17fa046c0350cd9022601a814e810f00d43554057918e23d201ec83511e900d646388e6806316941d28056803723a447583931872308c646861b006200d41748126802f31dc3508c39002e006c01e40818122164c0d9404f911e013c439407f902a0382008c5050021003e007800c80fb025c230852a8017002c05683ab16b20322039c3cb01dd015e64685a50b6601b4039400f801e239a012c02500ad01e647488ef070218fc2a74077812a1a1c23484af09660e7401c803f014601be31f816e80af155c646805680bf0f3441a852c809f0a3c18a8366802f31dc350821f01aa13bc0838525095e08643458369002e0174090804e80af01bc03e8078802f31dc350810711da017400a807f00f60bfc02b80171849015e63b88ed00be015c03b801480f3323463b88ed0a4a02c40b884b680ef01fc17f406f98ee04a42ab8c7711da149405880e505fd0196357806480af1494257839d096a00e40b780a3007e010400e854b0b4a1a2c02b40698d0e0d0c066405786d2015a011c023011a006c03740678c1610bc032c1150a5e15341a0401b8046006c10a4045895e14cc022406396de2394178800a809f12bc64a82190b4a12cc29980dc802f23ac61c80170726013a02fc38908b1017661c811a80b312fc29640578712116464a405582aa0052022c2190089014619a8262809f13bc01e4045896a037201ec03d0a8a149425782190d1219f464a85a50a6612d401c816f014600fc0328040802b325406684af073a050401c816f014600fc0208003002a152a021c37f01da04c2020cd2301f500fe69080fa807b30bc21c40399a52029a01ac495017d00ce16880be8063125424d402f870a023a003c143000d009e21a8080802f087c06a40118d420ff406a400d91e600340088007002e0f241e583f8802f23cc00885e70d550046254800d91ea231c4734009806604c2003c00700b2071c47a88c711cd001e474800711ba0024006846b11e2239c013805911e60ef40ef83f0801b239c37b802711ba0164004801111d6239c00388e511d2005c00685030e860fcc017863511d21b9c0b0856f0d7d00be478846f196e1b9c37c8635039223bc229888f118e34a41d58a7f06fe2db40058c2311e60ef42be817b0812052c1d48125161600140f6827709460f9401a400d801223a447388dd001a163c017803911e100be46388e6801b0034017858711e500be46388e6805723ac3a187951112090a006c8e311d2004447583931846002447283ab14fe0dfc5b6800b163e03b413b84a308fa016401383e5081e30e430d8495002e1d0c694800711ba239c37381c911e233dc43d88f31a16231c0178c7900e202ac01883c900561aec2a985f7196e11a4259800d1a420e7425780d119020154002869909da18ac0b380570caa06a4071847f033900ae47488f111ce005c00888eb11c600c41e686ed045223cc01383c900b2113422780410012239446e80070e8600bc46388ef010200f40ae803f03b2073434c818f02ca015c1ae85af033a06141a283e1053600aa01fc8dd00b2002400888eb11ce001c4728027002e23c4474874311c600c41e686ed045223cc1e4844d089e00bc0e4815d0d7a07740e686990882059402b8153033212f40d08068807b23a443d874304f203141dd838b0376077418f403191ce))) (q (q (ReplayFast.packedGroup 5 0x5e58f8213003200341c08017008223ac041800d02920e041f34017803a002c1098b090092082c00b88f280332c244748c2301d20e4c3a188f3010e0ef467b84a1020201f43cc860b008e17f425b804c802f003404382dd07921ada005cd0b17320024014800f16b20dfc06484a30d4223ac00f8c7716da14344728067020e0044010804111ce30e465b80130106002c6508ca3074a2034646800300da00cc02e868900d2325425780450062086402a8cf70cd60062005cb99001200a40078b5906fe032425186a1003e31dc5b6850d11ca019c0838011004232dc041800d012a002c01c8021005223944738041001e2d645b680090a1a2e64033837f0192004c0118103002e016447940179732002401484a30d42003c5ac80110042007c63b8c39196e00344798087077a0f2c1e48cf7009a005c611403980ba01a4257821900720034063403991e6021c1de83cb079233dc1ce80350a96159c00b82b88017007c63b8009001e2d645cc837f0192004401484a30d422db428688e500ce041c04a8021196e14942578219001600fc1ce8cf70cd6021c479401d91d623cc4718021008221f4473862b010e00f4031804e802f005c0288c8c802f00e435b400b803e31dc004800f16b22e6406480110052128c3508107012a2db4005804111ce008465b8013003a040c00b4019810e23ca004c0210082018443e88e70c56017c01488e50392015c4a881c90052239447588e70c5600240528a8100862c7c44788f300ca18fc00c81cb039a15cc00683810c7e0d9a032c8e90b0a0fc202bcb0b01d607b454b8a8100ae027a02fc8eb00be010403088eb010600340a483810c7e0f9a02fca8100862c7c31f801911e6017c0274061808200a447288eb0042020c473800d161604fc07581ed0c6a223c37c8a97150223cc2b58057047a0aa434a869700c201cc36c401991e60162004c04111d6020c0068a970b06031c0048a810952052400c404191e623c423888e7077a0fc201ac4b5008200d2014c029038e18fc04e402d91c62c7c27f8064805323ac4738021001a0f344798089079623c403b806f11d21bb4114888f038a12fc0168029017101de47980630c7e0e52010c09311e5007e006837d0c7e0f9a003c083000e027a00cc1cb039a097c47740138c4e23cc65b863f010223bc5cc88e91a16308c03c8cf711e2007c58485a711c218ac1aa815d0032020c00686b101fe2a040f68277015a0834042801311d630e400780e906920e4c5ac852311c6124404580870a0a008403186a1023a186c0f1808f01022e6400f8b090b4e020c470807911e20034474863f0d6203fc54081ed04ee) (ReplayFast.packedGroup 4 0x4c2308003084a00142518635111e23cc685848d007e0e74257852502be309431f808c800f238c063836d018615cc16e88f28003003431f800107020f9a000c001152e18fc0108b990012003c5ac800b161623844738013001a23cc00388e711d223cc4d3863f11d6223c2c28086800f238c0168027003a346468d85fd0662103402983e7073e00ba000c8e70042269c02088eb003223a4000856b0aee15d4540831b0692008a000c00111d6006447487431046239c461802911ca23140078b5916da00242868041173216b403a802b003a182c04b84610212175413f40018106010400c88e90e4221ec4758743005223942a8882311ce1bec00085c10a0e17240038a810816008e01088e7003223a431f800b11c2003c5ac802916da0024286804111d6004c0418b99001a238c1c78341003a17f402384a10096040200ec02111d2342c47988eb003e31dc004800f16b22e640058b0b0b4e03240088083074a00a425186a10726308c31f8c39196e013467b83bd010d006600683810c7e0f9a00bc48b06d9002e31f804111d6020c006800b1502052447980728017002c5cc80090052003c5ac837f0192128c35080111a16239c0108b6d0a1a0104475801f18ee30e465b80130106003400e80170082008401e887d11ce18ac475807f009d)) (q (ReplayFast.packedGroup 3 0x16c685800511ce23cc23883bd07e1001667b8469000a155c012867d095e32541ce863f007e00d400a85530a9601ec05d40058c160d0404b8461006e0e3a001c00319ee11c4479863f00d5000e0008c8d17320024014800f16b2002c58585a70192128c3508011008223ac00f8c771872239c0108cb70026020c0018107006611a40028d0b00b630942ab8025095e0e7401f80351a32346c2a985fd0a960754100810c800b002c47088e311e60b740068381018e005a001c00b11c200341c0800711ce008465b8009001e2d645cc800b1616169c064801111d6007c63b8001191a00a45b6850d0c16056427784690082) (q (ReplayFast.packedGroup 1 0x8465b8083173223ac61c800f003e2d6463b802916da0104004850d00162c2c2d380c9094600443508001191a000c4748c2300e2006c1c9874310f6) (ReplayFast.packedGroup 0 0x8e70c4e23bc4798001001a18fc01d8087052612fc061400191ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800084004000000000000000000000000000000008400000420000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800084004000000000000000000000000000000008400000420000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800084004000000000000000000000000000000008400000420000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 53, 58, 82, 87, 218, 230, 235, 251] 0x800084004000000000000000000000000000000008400000420000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
