import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xc9d8c240)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1468dc))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x102dfe260)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xe5dc4250)) (leaf 0x1e234466851)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x13b846)) (leaf 0x1ce38c33863)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0xd8daa248)) (.fork (leaf 0x1ea2d459895) (leaf 0x151872))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x1358ba)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xf3de0258)) (leaf 0x1f23c474869)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x1346614c0)) (leaf 0xbbd70238)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 7 3 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 23 5 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(pinD h 34 0 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 11 5 (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(pinD h 28 1 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 19 3 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 37 6 (by decide))⟩,(inc h 3 3 (by decide))⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xd1d9c336)) (.fork (leaf 0x1c230450899) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x10ae0e41a)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0xecdd2254)) (leaf 0x1fa3746d8cd)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x12de54278)) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xdf5b724c)) (.fork (leaf 0x1822fc588a1) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x138840)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xfb5ef25c)) (leaf 0x1fa3d46a8b5)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x1428d4)) (leaf 0x11e88c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 9 5 (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 25 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(inc h 17 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 35 7 (by decide))⟩,(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 13 4 (by decide))⟩,⟨(up h 96 [95, 88, 80] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 31 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 21 4 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(pinD h 41 1 (by decide))⟩,(pinD h 5 1 (by decide))⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xcdd94242)) (.fork (leaf 0x1b22844c895) (leaf 0x1488e0))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x106e06262)) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1298a2)) (leaf 0x1b235464899)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12a64d498)) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xdc5b1360)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x154878))) (.fork (.fork (leaf 0xc216428821) (leaf 0x11862926c)) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0x12d8aa)) (leaf 0x1fe3c47786f)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x140850)) (leaf 0x11d88a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 8 4 (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 24 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 34 7 (by decide))⟩,(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 12 5 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(inc h 29 6 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 39 0 (by decide))⟩,(pinD h 4 1 (by decide))⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xd55a3344)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x10de14426)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xf0dda256)) (leaf 0x1c237c6b85f)) (.fork (.fork (leaf 0xf21dc3a839) (leaf 0x130e5a4b2)) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x12789e)) (.fork (leaf 0x1ae32463847) (leaf 0x2b9))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x122e3e272)) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0xfedf625e)) (leaf 0x1ee39c6b8b7)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x1448d8)) (leaf 0xc4d82302)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 10 5 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 26 6 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 18 4 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩,⟨⟨(up h 60 [59, 58, 28] (by decide)),(prev h 36 6 (by decide))⟩,(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(pinD h 14 1 (by decide))⟩,⟨(up h 99 [100, 107, 35] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 32 6 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 22 4 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 43 1 (by decide))⟩,(prev h 5 7 (by decide))⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xcbd90240)) (.fork (leaf 0x1ae2644b817) (leaf 0x1478de))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x1318b2)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xe75c738c)) (leaf 0x1ee35c698c7)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x12964b494)) (leaf 0xb0559232)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x12589a)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x11562326a)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf55e33c4)) (leaf 0x1fa3c4768cd)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13f8ce)) (leaf 0xbcd722e2)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 7 7 (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 15 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 34 5 (by decide))⟩,(inc h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(pinD h 12 1 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 28 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 19 6 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 38 1 (by decide))⟩,(prev h 3 5 (by decide))⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x123816)) (.fork (leaf 0x16e2a453827) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x10ce12422)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xeedd63aa)) (leaf 0x1fa3744e85d)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x12fe5827a)) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xe05b9370)) (.fork (leaf 0x400608be1782e058040) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xea1b432863) (leaf 0x11fe38270)) (leaf 0x15229c14827))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xfcdf23e2)) (leaf 0x1f23dc6b8b7)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x1438d6)) (leaf 0xc3d8023c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(pinD h 10 0 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 26 4 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 17 7 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 36 4 (by decide))⟩,(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(prev h 13 6 (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 128, 32] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 31 7 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 21 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 42 1 (by decide))⟩,(inc h 5 5 (by decide))⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x122814)) (.fork (leaf 0x1422744d88d) (leaf 0x14a864))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x10960b264)) (leaf 0x4c018))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xeadce252)) (leaf 0x1b23244c859)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x12ce52278)) (leaf 0x11a884)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xdd5b3364)) (.fork (leaf 0x1fe3045f8b7) (leaf 0x1558fa))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x11ae2e26e)) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xf8dea25a)) (leaf 0x1fa3e47a8b5)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x13be704de)) (leaf 0xc057923a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(pinD h 9 0 (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 25 4 (by decide))⟩,(filled h 11 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 16 6 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(inc h 35 5 (by decide))⟩,(pinD h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 12 7 (by decide))⟩,⟨(up h 95 [96, 91, 127] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 30 4 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 20 6 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 39 7 (by decide))⟩,(inc h 4 5 (by decide))⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xd65a5348)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x110619268)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xf1ddc256)) (leaf 0x1de39c718c7)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13e8cc)) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xe3dc024e)) (.fork (leaf 0x3a06c0d019231862048) (leaf 0x63e))) (.fork (.fork (leaf 0xd219c24829) (leaf 0x125643274)) (leaf 0x1b634c2d853))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x130830)) (leaf 0x4007c8f61e83a05c078)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x1458da)) (leaf 0xc7d8830e)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 10 7 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 27 4 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 18 6 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 37 1 (by decide))⟩,(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 14 6 (by decide))⟩,⟨(low h 100 [99, 98, 104, 108, 116, 36] (by decide)),(finish h)⟩⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 33 4 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 44 1 (by decide))⟩,(prev h 6 6 (by decide))⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xcad8e240)) (.fork (leaf 0x13225c49817) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xca13422805) (leaf 0x103e00260)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xe6dc6250)) (leaf 0x1ba35469895)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x128e4a276)) (leaf 0x119802)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xd9dac248)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x152874))) (.fork (.fork (leaf 0xc217c28821) (leaf 0x11462126a)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xf4de2258)) (leaf 0x1de3b4758e3)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x134e624c2)) (leaf 0xbc571238)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 7 5 (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 23 7 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 15 5 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 34 4 (by decide))⟩,(pinD h 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 11 7 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 28 5 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 19 5 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(prev h 37 7 (by decide))⟩,(inc h 3 4 (by decide))⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xd2d9e244)) (.fork (leaf 0x1c62ac538a3) (leaf 0x14c868))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x1338b6)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xeddd4254)) (leaf 0x1fa3746685d)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x13d84a)) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xdfdb836e)) (.fork (leaf 0x400608be1702c050040) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x11ee36270)) (leaf 0x620b414825))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xfc5f125c)) (leaf 0x1fe3e47b8d7)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x142e7e284)) (leaf 0xc2d7e23c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 9 7 (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 26 1 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 17 5 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 36 0 (by decide))⟩,(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(prev h 13 5 (by decide))⟩,⟨(low h 96 [95, 92, 88, 80, 128, 32] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 31 5 (by decide))⟩,(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 21 6 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(inc h 41 7 (by decide))⟩,(inc h 5 3 (by decide))⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0xced96242)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xc214426849) (leaf 0x132834)) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xe9dcc252)) (leaf 0x1f23846c899)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x13c8c8)) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xdcdb2362)) (.fork (leaf 0x1fe3045f8bb) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x13783e)) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xf7de825a)) (leaf 0x400788ee1d034058070)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x13ae6e280)) (leaf 0xbf57723a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(inc h 8 6 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 16 4 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 35 1 (by decide))⟩,(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 12 6 (by decide))⟩,⟨(up h 95 [96, 93, 127] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(pinD h 30 0 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 20 4 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(inc h 39 5 (by decide))⟩,(inc h 4 3 (by decide))⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xd5da4346)) (.fork (leaf 0x1e2304588a9) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x10e615428)) (leaf 0x7e07c))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xf15db256)) (leaf 0x1fe37c6b85f)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x13165b4b4)) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xe2dbe24e)) (.fork (leaf 0x3a06c0d019231844048) (leaf 0x2bd))) (.fork (.fork (leaf 0xee19c31827) (leaf 0x13a844)) (leaf 0x1aa34c2a853))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xffdf825e)) (leaf 0x4007c8f61d03605c078)) (.fork (.fork (leaf 0x1a625c4a893) (leaf 0x149e8c288)) (leaf 0xc6d8630a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 10 6 (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 26 7 (by decide))⟩,(filled h 61 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 18 5 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 36 7 (by decide))⟩,(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 14 4 (by decide))⟩,⟨(low h 100 [99, 104, 108, 116, 68, 36] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 33 0 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 22 6 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨⟨(up h 73 [74, 75, 105] (by decide)),(inc h 43 7 (by decide))⟩,(prev h 6 4 (by decide))⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x121892)) (.fork (leaf 0x13225c4a889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x105e04262)) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xe7dc838e)) (leaf 0x1b235c64899)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x129e4c496)) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xdbdb024a)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x11762726c)) (leaf 0xd212414809))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf5de43c6)) (leaf 0x1fa3c47686d)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x137e6827e)) (leaf 0xbdd742e6)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(pinD h 8 1 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 24 4 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(prev h 15 7 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 34 6 (by decide))⟩,(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 12 4 (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 29 4 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 19 7 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 38 6 (by decide))⟩,(prev h 3 7 (by decide))⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xd45a1246)) (.fork (leaf 0x1762b45582b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10d613424)) (leaf 0x78070))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x12b8a6)) (leaf 0x1c237c6d85f)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x1306594b0)) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xe0dba372)) (.fork (leaf 0x19231442845) (leaf 0x2b5))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x121e3c272)) (leaf 0xf21a41c829))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12f8ae)) (leaf 0x1fe3dc6b8b7)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x146685286)) (leaf 0xc458123c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 10 3 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 26 5 (by decide))⟩,(filled h 55 (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 36 5 (by decide))⟩,(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 13 7 (by decide))⟩,⟨(up h 98 [100, 66, 34] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 32 4 (by decide))⟩,(cycle h [20, 28, 52, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(inc h 42 7 (by decide))⟩,(inc h 5 6 (by decide))⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xd159b244)) (.fork (leaf 0x1822844e899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x10a60d264)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x12a824)) (leaf 0x1f637c6d8d3)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x12d653278)) (leaf 0xb45612c0)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x12689c)) (.fork (leaf 0x1fe2fc5d83f) (leaf 0x15687c))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x11be3026e)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x12e8ac)) (leaf 0x1f23d45a875)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x13f6774ec)) (leaf 0xc157b2f4)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 9 4 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 25 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 35 6 (by decide))⟩,(prev h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 13 1 (by decide))⟩,⟨(up h 95 [93, 127, 31] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 30 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 40 7 (by decide))⟩,(prev h 4 7 (by decide))⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xd7da8248)) (.fork (leaf 0x1762d4598a3) (leaf 0x150870))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x11161b268)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xf25dd3b8)) (leaf 0x1f23c4748c9)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x133e604be)) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x128820)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0xd219424829) (leaf 0x126645274)) (leaf 0x1021fc3085f))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x101dfc260)) (leaf 0x1fe3f47d8db)) (.fork (.fork (leaf 0x16a2644a885) (leaf 0x14d69328a)) (leaf 0x120810)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 11 3 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 27 6 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 18 7 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 37 5 (by decide))⟩,(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 33 6 (by decide))⟩,(cycle h [47, 48, 63, 64] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 23 3 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩,⟨⟨(up h 74 [76, 66, 90] (by decide)),(inc h 44 7 (by decide))⟩,(pinD h 7 0 (by decide))⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xca58d240)) (.fork (leaf 0x16e2644b893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1035ff260)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xe65c5250)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13b8c6)) (leaf 0x1d638c35863)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xd95ab248)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x113e2026a)) (leaf 0x1201c02803))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xf45e1258)) (leaf 0x1e23a4648a9)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x134e6227c)) (leaf 0xbbd702de)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 7 4 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 23 6 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 34 1 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 11 6 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 28 4 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 19 4 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 37 7 (by decide))⟩,(prev h 3 3 (by decide))⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xd259d338)) (.fork (leaf 0x1822844c821) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x133836)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xed5d3254)) (leaf 0x1fa3846e8cd)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x12de544a6)) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xdfdb824c)) (.fork (leaf 0x400608bc1702c050040) (leaf 0x15787e))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x11e635270)) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xfbdf025c)) (leaf 0x1fa3d45a875)) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x14267d284)) (leaf 0xc257d23c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 9 6 (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(pinD h 26 0 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 17 4 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 35 7 (by decide))⟩,(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(inc h 13 5 (by decide))⟩,⟨(low h 96 [94, 92, 88, 80, 128, 32] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 31 4 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 21 5 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(inc h 41 6 (by decide))⟩,(inc h 5 2 (by decide))⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xce595242)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x107607262)) (leaf 0x4007e8fa1e83b06e07c))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0xe95cb252)) (leaf 0x1c236464899)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x13c848)) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xdcdb224a)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x118e2a26c)) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xf75e725a)) (leaf 0x400788ec1d034058070)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x1408d0)) (leaf 0xbed7623a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 8 5 (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 24 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(inc h 16 3 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(pinD h 35 0 (by decide))⟩,(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 12 6 (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 29 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 20 3 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 39 1 (by decide))⟩,(inc h 4 2 (by decide))⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xd5da4246)) (.fork (leaf 0x1e2304588ad) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x10e615266)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf0dda3b2)) (leaf 0x1fe37c6d85f)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x13165b27a)) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xe25bd24e)) (.fork (leaf 0x3a06c0d019231044048) (leaf 0x2bb))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12363f272)) (leaf 0x19a32c2684b))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0xff5f725e)) (leaf 0x4007c8f41d03605c078)) (.fork (.fork (leaf 0x13a2344280d) (leaf 0x14968b288)) (leaf 0xc6585308)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 10 6 (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 26 7 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 18 4 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(inc h 36 7 (by decide))⟩,(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 14 3 (by decide))⟩,⟨(low h 100 [98, 104, 108, 116, 68, 36] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 32 7 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 22 5 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨⟨(up h 70 [66, 78, 6] (by decide)),(inc h 43 6 (by decide))⟩,(prev h 6 3 (by decide))⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x121812)) (.fork (leaf 0x1422644b895) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xda14426845) (leaf 0x105603262)) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0xe7dc8250)) (leaf 0x1ee35c69897)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x129e4c276)) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xdb5af24a)) (.fork (leaf 0x1f62ec598ab) (leaf 0x153876))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x13683c)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf5de4258)) (leaf 0x1fa3c4768ad)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x13766727e)) (leaf 0xbd5732e4)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 8 0 (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 24 3 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(inc h 15 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 34 6 (by decide))⟩,(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 12 3 (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 29 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 19 7 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(inc h 38 5 (by decide))⟩,(prev h 3 6 (by decide))⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x123896)) (.fork (leaf 0x1622a444829) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x10d613266)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x12b826)) (leaf 0x1fe3846f8db)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x13065927a)) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xe0dba24c)) (.fork (leaf 0x19a32462845) (leaf 0x2b3))) (.fork (.fork (leaf 0xda19431845) (leaf 0x139842)) (leaf 0x820e418829))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x12f82e)) (leaf 0x1f23dc5b877)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x145e84286)) (leaf 0xc3d802fe)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(pinD h 10 1 (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 26 5 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 36 5 (by decide))⟩,(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 13 7 (by decide))⟩,⟨(up h 98 [100, 102, 34] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 32 0 (by decide))⟩,(cycle h [20, 24, 28, 32] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(inc h 42 6 (by decide))⟩,(prev h 5 5 (by decide))⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0xd0d9a244)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xea15429845) (leaf 0x109e0c264)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xeb5cf252)) (leaf 0x1f63746d8d3)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x12ce524a2)) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x12681c)) (.fork (leaf 0x1822fc5b83f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x11b62f26e)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xf95eb3d4)) (leaf 0x1f23d4728b5)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x13ee764ea)) (leaf 0xc0d7a2f2)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(inc h 9 3 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 25 5 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 16 7 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(prev h 35 5 (by decide))⟩,(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 13 0 (by decide))⟩,⟨(up h 95 [96, 91, 31] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 30 5 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 20 7 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 40 6 (by decide))⟩,(prev h 4 6 (by decide))⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x124818)) (.fork (leaf 0x16e2d459833) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x110e1a268)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xf1ddc3b6)) (leaf 0x1ee39c718a7)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x133e6027c)) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xe45c124e)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x125e44274)) (leaf 0x1021e430859))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x1308b0)) (leaf 0x4007c8f61e83a06c0b8)) (.fork (.fork (leaf 0x13a2644a815) (leaf 0x14ce9228a)) (leaf 0xc8589310)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(pinD h 11 0 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 27 5 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 18 6 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 37 5 (by decide))⟩,(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 33 5 (by decide))⟩,(cycle h [44, 48, 60, 64] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨⟨(up h 74 [76, 78, 10] (by decide)),(inc h 44 6 (by decide))⟩,(prev h 6 7 (by decide))⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xcb58f240)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14785e))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x131832)) (leaf 0x1fa3ec5d87b))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xe75c7250)) (leaf 0x1be35c69897)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x12964b276)) (leaf 0x119882)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x12581a)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x114e2226a)) (leaf 0x5209404805))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xf55e3258)) (leaf 0x1fa3c4768e5)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x13f84e)) (leaf 0xbc5712e0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 7 6 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(inc h 15 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 34 5 (by decide))⟩,(pinD h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 12 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 28 6 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 19 6 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 38 0 (by decide))⟩,(prev h 3 4 (by decide))⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xd2d9e33a)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x10ce12266)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xee5d5254)) (leaf 0x1ba3344e85d)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x13d8ca)) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xe05b924c)) (.fork (leaf 0x400608be1782e050040) (leaf 0x158900))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x11f637270)) (leaf 0x720dc14827))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xfcdf225c)) (leaf 0x1fe3e47b877)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x143856)) (leaf 0xc357f2fc)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(prev h 9 7 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 26 4 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 17 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 36 1 (by decide))⟩,(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 13 6 (by decide))⟩,⟨(low h 96 [95, 94, 92, 80, 128, 32] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 31 6 (by decide))⟩,(cycle h [19, 20, 27, 28] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 21 7 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(pinD h 42 0 (by decide))⟩,(prev h 5 4 (by decide))⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xcf597242)) (.fork (leaf 0x1422744d895) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x108e0a264)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xea5cd252)) (leaf 0x1f236464899)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x12c651278)) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xdd5b324a)) (.fork (leaf 0x1822fc5d83f) (leaf 0x15587a))) (.fork (.fork (leaf 0x1c220430821) (leaf 0x1378be)) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xf85e925a)) (leaf 0x400788ee1d83a068070)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x13b66f280)) (leaf 0xbfd7823a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 8 7 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 25 3 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 16 5 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 35 4 (by decide))⟩,(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 12 7 (by decide))⟩,⟨(up h 95 [96, 93, 31] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 48 [64, 16, 112] (by decide)),(pinD h 30 1 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 20 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 39 6 (by decide))⟩,(inc h 4 4 (by decide))⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xd65a5246)) (.fork (leaf 0x1e230458831) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1348b8)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xf15db3b4)) (leaf 0x400708de1b8360680a0)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x13e84c)) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xe35bf24e)) (.fork (leaf 0x3a06c0c918c31044048) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x13a8c4)) (leaf 0x1ae34c2b853))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1005f925e)) (leaf 0x4007c8f61e83605c078)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x14585a)) (leaf 0xc758730c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 10 7 (by decide))⟩,⟨(up h 88 [96, 120, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 27 1 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 18 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 37 0 (by decide))⟩,(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 14 5 (by decide))⟩,⟨(low h 100 [99, 98, 108, 116, 68, 36] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 33 1 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 22 7 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 44 0 (by decide))⟩,(prev h 6 5 (by decide))⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xcd593242)) (.fork (leaf 0x1422644a889) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x106605262)) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x129822)) (leaf 0x1f23646b899)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12a64d276)) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xdc5b124a)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1c22043085d) (leaf 0x117e2826c)) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x12d82a)) (leaf 0x1fa3b4668ad)) (.fork (.fork (leaf 0x1021f43d86d) (leaf 0x13866927e)) (leaf 0x11d80a)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 8 3 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 24 5 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 34 7 (by decide))⟩,(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 12 5 (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(inc h 29 5 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩,⟨⟨(up h 62 [61, 64, 54] (by decide)),(inc h 38 7 (by decide))⟩,(pinD h 4 0 (by decide))⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xd4da2342)) (.fork (leaf 0x1762ac5182b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10de14266)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xf05d9256)) (leaf 0x1fe3846f8d7)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x130e5a27a)) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x12781e)) (.fork (leaf 0x19a31442845) (leaf 0x2b7))) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12263d272)) (leaf 0x1021e420839))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xfe5f525e)) (leaf 0x1fe3dc5b877)) (.fork (.fork (leaf 0x13222442809) (leaf 0x144858)) (leaf 0xc4581300)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 10 4 (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 26 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 18 3 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 36 6 (by decide))⟩,(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 14 0 (by decide))⟩,⟨(up h 98 [102, 66, 34] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 32 5 (by decide))⟩,(cycle h [28, 32, 60, 64] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 22 3 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩,⟨⟨(up h 68 [66, 76, 4] (by decide)),(pinD h 43 0 (by decide))⟩,(prev h 5 6 (by decide))⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0xd1d9c244)) (.fork (leaf 0x1422744c821) (leaf 0x14b866))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x10ae0e264)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x12a8a4)) (leaf 0x1c23746d8cd)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x12d6534a4)) (leaf 0xb4d622c2)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xdedb624c)) (.fork (leaf 0x1fe2fc5b83f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x11c63126e)) (leaf 0xc21741081d))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xfadee25c)) (leaf 0x1fa3d4728b5)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x142854)) (leaf 0x11e80c)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 9 5 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 25 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 35 6 (by decide))⟩,(prev h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 13 3 (by decide))⟩,⟨(up h 95 [91, 127, 31] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 30 7 (by decide))⟩,(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 21 3 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 41 0 (by decide))⟩,(pinD h 5 0 (by decide))⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xd85a9248)) (.fork (leaf 0x1762d459833) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x111e1c268)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x12c8a8)) (leaf 0x1f23c4748a9)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x13466127c)) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1288a0)) (leaf 0x1e2384688cd)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x126e46274)) (leaf 0x1ca38c32863))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x1025fd260)) (leaf 0x1fe3f47d8bb)) (.fork (.fork (leaf 0x13225442815) (leaf 0x14685c)) (leaf 0x120890)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 11 4 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 27 7 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 37 6 (by decide))⟩,(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 33 7 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 23 4 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩,⟨⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 45 0 (by decide))⟩,(pinD h 7 1 (by decide))⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x1e6e11982628f33032418f47958f2a17aa3cbc7950bd91bfe37f86228f2b179c37c85e88dff187c37f86208f27039c18f80e701c603ac190823904891e0e3c185fa8f231e0c2fe478f817a08d404b478d866a04740eb86ad0dbd1e2e12a82688f13093c190478785520a9c19a813906551e160eb83348f0717dc37d85f88f030884131477f85c60c723aec22f0eb91b0e0ec86c303b91df617b83328ef70ac4370477980f2020404b47778e2e07f40fc805b0eeb00a418b477385aa0cb23b8c06d043e0c6a364c6c90dc11dbe15586e08edb038407687248ed70bac173831f035e0cda3b4c33505b20c423b3c31106691d960e38309066d1d8e04f80a50dc51d861908305042a093a3afc1df066d1d7611880a30dca1bfc371475b824a048c36f4759863200740fe83168eaf077419b475586461c9c131475380d601bc3a8c26306451d3e17b83328e9b0b7418e474b8cd219e2378c6f10b9d1d2637885cc8e8f1bc42e5467d8cfa13da3a2c67d09e91d0e33e84f28e8319f4278473f8cfa13ba38fc71f09511bd637a84988e7b1bd424b473b8dea125239cc6f509251bb637684788e6f1bb423b47358dda11d2399c6ed08e51c7638e84688e631c7423347198e321142397c719089d1c5638a842e8e371c6c20d46f38de6103a375c6eb08011c4638883f28d8f1b1c1f146e98dd20f4a373c6e707591c36386839c8e5b1c341cd472b8cd60e22366c6cd053e1b82394c317001e0d0c008472784460c62392c26906451c8e00983168e43033418f470f86660b6417946f18b8e1bc42e4467d89d61bbc276471d8e32115438e867c8e331c5438c870e8e3b1c6438e84348e2b1c6c38a841c8e331c5438c84208e37106438bc717063607ec18c471780820c5c0ff83188e1f10c421d84408e2b1c5437984108e2b1c5437584028e2b1c4438a83f48e231b1c38883e48d8f0f7c1f08031063607cc01683168e3f1bd438f849a8deb123c37a84908e3f1c7c38e848b08fe10ec3638443086610ac10583188d8f1bb438f87110e2a1bac38c86f3091610ec24684790e26119c22986c707ca0fd4387840308221082389c47f08fa116c1b0845c8e1f1c4438a86eb0de611fc23e845308aa111c224844108621b1c1f283f50806104420e841900aa085c18d46c78892111c23f847d07be0f8402b821906351c7e376871f08f51bb623786ed08e11c7e38f87190e3a11ac236845b08ba1b1c20f84350cfa114c33fc44706ba112233ec43b08851b1e22e845b06b6106238ec7190e3a108a38cc7190de6104a38cc7190dd6101238cc7150e320fda38fc7110e3d1c56388871507cd1c4638886e907a91c4638886e70e1a0f041e183bb077a0eb41cd839706920e6238fc71f0e2a1c6438e86f30dd6116421d844308ae112422383e707ee10142098423086a107c21084190822100c1fa83e507be0f8402c821b06351c7638e86f308291c7638e86eb080d1c7638c871d07f11c6638a871907d51c5638a86e907ad1c563888715078d1c463738711075d1b9e1d486e707551c7e38f843b08891c7e38f87190e3a1bcc37586e90e2210dc21c842908561b1c1eb83eb07f2101c20a8423082610141fb83e707aa19f41d783c1077a083418c467d875219f41d546c78e2a1c441e283c7077a0ebc36383aa8e3f1c7c37986eb0e3a1c6437487150e221c3421284270832105420383f907d20fac1ef83d7078a0f1c1dd83b1001a0e5c1cd47198dd21c641ec46e9879e1ba41e8471f8de61c7c20b46f388161bcc206471f8dd61c7c20446eb87fa1bac1ff471f8e3a1c7c1fd471d8e3a1c641f683ef07be0f641e7867f07a11c7e38f871d07e11c7e38f870f07b91c7e38f871307991c7e38f871707711c7e38f871b074d1c7e33b867507291c76387871907b51c3e389870f07951c4e38b8713076d1c5e38d871707491c6e33a867307251c66387871507911c3e389870f07691c4e38b871307451c5e339867107211c56387871107651c3e389870f07411c4e338866f071d1c46387870d073d1c3e337866d07191c36336866b07151c2e321832f0c811c0e38185728e131c0c2b847078e0615ba382c56d0e070c942b5470180120e0c00546ff80120e0400546fd80120dfc00546fb800a0de400346f9800a0ddc00346f7800a0dd400346f580120d8c00546f3800a0d6400346f180020d5c00146ef80020d5400146ed80020d4c00146eb80020d4400146e980020d3c00146e780020d2c00146e586620c9c1a046e3865e0c9419f46e1864e0cc419e46df864a0cbc19d46dd858a002a36dc2bb00151b6615c800a8daf0a7400346d58536001a369c28b000d1b4614480068d9f0a1c00346cd850a001a365c22500151b260fa80068d8f07b400146c5830e0022361c18500111b060c180088d7f05d400446bd82e6002235dc17100111ae60b780088d6f05b400446b582d60022359c16900111ac60b380088d5f00240b2800a8d5b04ac00246ab82520012354c12100091a9e08f80048d4b046c00246a382220002350c0b500011a7e03b80088d3b01d4004469b80e6002234cc07100111a5e03280008d2b018c0004693807e0012348c03d00091a3e01d80048d1b00e4002468b806e0012344c03500091a1e01980048d0b009c0004683804a0002340c023000119fe01080008cfb005c000467b802a) (ReplayFast.packedGroup 6 0x1e4430987008d1b094c12c868c8e23026437146f38386072419b8255064120263e580cf012920c6049836d012d20ae00e83168f1f02f43c7834d012920ce00f8833062d20a60d4871c90271f44403c75b02bd20be28b882e8e7f1cfc28547198982134a38dc4a1095d1ce625084b28e671ccc39c46e78dce1c6a38ac6e70e29201637388048e2b1c5438c48058e2a113238dc71b08951fae3f586608fcf18ec3f347018e0218d240bc8171009206e40b860c8de316d437848038b6a200a40cc5b3100520462c885a08f2b163c2d0481d8b22168a381c7030afd208e411881c8dff1bfc40e47978a26147a376c5130a4119f626d867c8fb3136c3ec471f8e3e133239bc71f09951cbe39787368e331c64376471b8e3610f23c1c6630cc92016402860e8f232014305471b8e3610b238ac71b0e291fae32a87ea8fcf18fc3f347018c2a1c0240bc5d9102d1bc62e286f09007170c37847498b821d2240ac5bf0e911d1e2de87468dfb16ec3a347038ad21c0a384c5670e111c1e2b287068e0b158c382481d8a92207240fc547103d20862a28820905b150c41648238a6a208a37fc533104520962988824900314bc41248278a5a209a3f2c52b104d20be294882e8e17149c417467d89ce19f23ecc4e90cf91d1627287448e87138c3a1474189c21d0239fc4df0e7d1cf6242873c8e77120c39d473989021ce239bc4650e6d1bb623187368e6b118439a473388be1cca38ac7150dd91b9e37387d88e97199c3a547e78fce1c2c3f247018e02200437f86170df9205e40b8814900b20144014817902e1e42402c8050f05205e40b85f4900b20142f94817902e1e5a402c8050f29205e2ee8816900b176c402481d903a204240fc81f10312086410881a905b20b4403467d8cfa204a3a2c74510511d0e3a1882a8e831d04418473f8e7e202238dc71b0de61c4437547b58f6a1ffa395c1270e560ca23a6c74d06691a26344831e8f8f088c3e3486d8f760c8a393c06b0e4d1e063c083228d871b0c19b486b81be0c82434c0c7063d219e0ec833690cb0944190486384ce0c8a430c2d70659217e132832290bb0934190485b836a0cca42cc011062d215e17a833290ab092418f4853848e0c7a428c2430639213e1868334909b09dc194484b83b60cda424c2790651211e0df8332908b06e41994843837a0cca420c0f7064520fe02f831a907b043c19546f78dee047241dc05d063520e60078316906f09d4194483584e60ca23aec0a90eb920ce0f783188ecb1ed43b283208f630cd416c830c8ed71dac3d846ef8dde02da373c6e7077d202640484fc9063202427f482f8a6e14e2416c54b0a99201e40385589057202428048299012140a413c5370a75209629b853c904714dc29f48218a96153a40fc54b0aa120762a585529037201c2ad4819900e1572402c8050bc5205e40285e49007200c30148159006181237ec6fd0c39200640086288e031c04317481390121412408c8070abd1fae3f5865a8deb1bd425347e58fca19223f3c7e70c9d1c7e38f84bc901f05dc04180948ed706943b58332901b06540cb86e2901700a434c4731805e0644056471d83760cca3edc7db06591cb634283388e570a6418c470d85a60cb2389c1c90dc51ba6164832a8d1b0cdc0e283208d1f03a412f831e8d131a2418b868f0d1a0334043808900251b1e02986de8ddb10ec21f471f8e3e1bd637a86ed0e2a1c6c37986eb0e221b1c37486e7077e0ef43898317003e0eea389c6ed0e2a1c6c37986eb0e221b1c37486e7077e0ef418c81ef07751bb63768719087610fa376c6ed09121cdc243871308c51b9e373870d0e560e1c1c2872d072e0d141cc46ed8dda1c743978449088e1cc422d835d08b9202627c80bd09f5201e403832110120c8c2ab80e50aa9201e40383370aae09742aa48098aae1f242aa48078aae1f142aa48058bbe1bdc2f0480390060c6c30081350bfd200e30087870bfd1bf630c86fd0c352006313832d0fb61892380c62b0e0218b23f5c7eb0642200419a86590eca195a400c6570cb21fac3ffc30706411fae32c87b50cad1f9632287e5066a1dfc32347e78c9619343f387b18f620cda3f3c7e70fd60cca3fec133026a1f4a3fdc32d0ff30af416b47f780320ce23fac57504d615da3f9c7cb011d1fc6122831e8fdf03d419146fb8df61b823f6c23b01860c7a3f5c64b034a19323f4c04d00a61d6a3f3c64b0ed619323f2c6450e9a191a3f1c0dd06411eae08c87aa8fc312ac11484ac8fbf04b409786de8fbb0c4c19a47db8582060419947d98dd21b1a3ebc57504de15da3eac203040e1b823e9c30f06691f0e10983188f931f243e147d1827a04fc36f47cf8096013c36f47cd86660a543b582f68f97020c04086e28e4f0c8c39382668f9303b412b83208f8f0874099879e8f8b03ac07783230f87096c18f47c1805e016a3dfc28d05221b823dec299052e06da3ddc25504cd1ec63d882ef063d1ee618d802b00b91ede086832a8f6b1ed40e683368f6b0c04184833503960c823d9c2f906651ec63b581ab06651ebe030831a8f5b0bcc19947ab85020caa3d4c0cb063d1a1e0db83328d130c7c344868701951e9e06d83208f4b08cc11b807b01591d360ce874d06651e8e195811501f6043234cc0ad01661a6436086e28f430ccc15e82f28f3f016c18d479d8646)) (q (ReplayFast.packedGroup 6 0x208c3818795097e12dc26284d70e86143c28d8825103e1c242be858b0b3a200c44b84c309aa1d042868519104e2084383857b0b0e16642d88815102e175437e85ad0b2e16142bc8705105a20be385882f0a461cfc43f871b0e311f6637a87d911660c8439b879109b922ce37a888b0fb11bd638a86f5096a22cc43f831e91671c5437a84b511661f8425f47ed8fda0c723fac7f50652226c3eb832a8fb313643ec477990fa1de444a47bb8f760c8a43cc22b106621f23d3c1150f4e21e238ac715114f11fc3b8847c8faf1f5c4538316918b0cd418187d2918701ac0998776918301ac0988776911b07f418b820103f207dc38b80290eee22343d748bf80961f3c3ad81a1108d1b7e02787d10dbe06843ab488d809a1d8444887de8fd70c1417e87ea913f227c19b4747907a1b1405847498b5616a43a487471119228e2e987ab0ba11d3608186f68d330c8c431871304ae1c8235dc6bb015a1ac434c46b38b0a1bf42cd85aa915f22bc35980948eff1dfc3a6482b9056228a345c759063d1aa635586a90d151ece39080950ed61f6c3d948838ee202f4441485f817a02ec42f484b803a212a34bc77101e2218a397c18f03161f2c37187990d720252449c67d0fe11f9e15187d28e57058c39587c290e70af44034783866e1e0c43987e6900f228440347878f0e224c18d48af817a02ec3a848198ea221b405e83210ec602ca3f4c80f0f961a6c390489d8b2a22742c947a785860ca23c4c7cf0dbe0c8402682ff04aa1e22414c333024620a23b6c3230e4a1ff43b6825304b21ed43d38337034204fc3e246a78666210c42d86a70ed61fa43e7831906421e24432830b05fe206445747a7864204bc3fe87cf0f6a1e9a425c17f01191dc63b88318900f201c38648a191420cb2433c867109606b439748b9829622e237ac6f5099122ce37a84c68e2b1c544594893912604ec19a477184461dc4191488991120c7a34ac6950d2d1e3e11a878e8efb1df4199479b8f360c8a456c8ad063521e64508878917b22f4191477b855a1dea45ec2350ea11fd644d87f506551ace34c86b301591d9e3bf81d30f6a1d9a45dc32304421c4e191825310c5215618c814d02aa1ddc18e47c5866e1f143ab46c98646096443147998f320c7a429c8530d92215236ac7690daa213a39ec73d0fbe1c4c0ae813d0eb522e63fe81410f6a1d5a340c83f0e530c5c394883910b2006c34083388f531a4c3d4488d8baa205a363c04d0d8d22be18f871f049622ba38fc33505421c7a389c16106fa056235ec3350d7a0cac167831d043a1c4c18b822305b20c6c458871700521e7a3bec2e5051e1df2380c2fd0dc11c4e0fe831c8d7b088c10e831b02620c7438b81fd062e00ac3cf468b8d161b7a429c8530da6215235fc6bf0d7a1d7a435c3210dbe1f3c06087a710d61c4a353c85b0d4e210a45ac77f05b2210a39dc73b1169223e41a888f020e0c5a3c8c4d1045a133a40bc5d7102e1e44380489b9136223418b47018c261c023f6c5070a121fb411f832090a308f442848b78b0609c42c048078322201c19646fb840a1bea39cc12f11621f3c17087390fa921ee43d87ae8e7b048c09f815a8e730c8411c87608dcf04c43cf487b825e1f3a37dc2090df621ea3d5c7ab065919f61298255063e20660d183369157075c19a469b81661a6c05648a9915222ac40c47378e6e19f23ecc7370fb1220644086e6912f225c39c47158e2a1cf2402c8811009205e45588168e37225c38d470191521c023c8c8ab0f2122d644b84a29167225c25246f58dea12ea374c1310dd222c234dc6c10d361b8a458c1350266213a457c7d50fe120de16588a101591db63e2833704b2095418f876d0641213608a87ab10691d3e199828f05d21d3a3d1c7a306520cac161884d106e041c3d587b6915b00ac09b879e911f0ca40f8888e8e230274388472f83861b8a341c8590e521a0c19c467f86521c8c42c883304d620d238fc3050fa51cde37a8737097e1c7c255836909591c56440871508ba116c33f872e913316dc44c85b8915717bc39585f091530cb431988a10c611bd637a8897893a01f424f471f89721c7a397c8050e5d223644688970651229e2ba81010aed1ea634587a8914b0a5c42b48a3862e03ec41c48a183260b3419a468f8f8a1a3a3e0c1370f8122560bd8894913f20343af47e3864202fc3f1489d8b060dc42c0489b8aea041c2bb48998b4e0dcc2d248978aea09b42bb489582ee1b8a449c787054a0c6c098832a91231be4370468f8d1e0cda447c26d10691fae19b80e306411f8e04f87e28fcf1f9c3f5488d8aea03f42bb488b89a2029c267488981da035c39047778eee07e418d4887846208bc3724885817a220a3acc2bf0eb11fce1a3807f0fe5220e07987508eeb07e40fe8775063522061dd883307791fb628387ed0a111d663ed82bd10fa1d64194487f895a0214255487d811a0d9c049486b8642027c05f886a8edf0abc3b7487b808a010c36f48798f561c3243bc44900a2111a3ccc7cb0f311ffe30387ff0c111e8619982970f411ffe15a87fe90eb05f40bc86e290e718e4168863690e31b8c3e581790125201e13e832a8d2f1a5c023880690df1a4c34588688fff0acc370481b8b4e09ec2d248198b1a162440c881a8dd7033c18f481b8b3a16642d785ab102a1bf42eb85d51036) (ReplayFast.packedGroup 6 0x1c24410850d0afa1c1c28c857b0e161634416881d0e0a15e43ac86e11036228c3c2877f0f420ca400e88709147055c0f0861111461e0a3acc33305ca0a3c3ac885691630ccc0fe8317040207dc19a82c905b21b5445887a10dc20ca4147874f0e1e0c7c3ed82bf003a21f43bb46bd8d7a1e6a43ec88300f621f2427c701109e07f40fc87170d0a230c3ef8775066e04cc3e388bf10761e140cd81b10dbe1d5c19087d10d521c4c349886906ce0c7a3efc7750d0a1c0438b87c70dd51a1638080d10eea1c0419a82c903ee0804342884f03fa0c5c0fc8717117e1dc4105879f0f5e1ba4097824105be1b7c190871f0dc21be43ef804d110e1a4c3b680cf063d221e19080bd0466098443280cf00f60c7c3f880b305e2221a45fc33705920c5c3a880bd04661e94067807b06da0c7c05987130642027c04d88bf0f3e20ec03480670dbe049435286f70d6a03fc3b18329033e09f4423889f0ff11a960d886a50ebe1d5c3518682917f0d7c374812d025e1ebc3bf82d9117d1a1637587710eea22460fc820103ee1c5c3cf87af0ffa1ba4096812f04822242427c1e706de078c19b86eb0ee21dd40fc8717109e1e7a375c6c90dd5213e19a82c903f208040fb87170f0e1f4c427824103c60d7c096812f066e22443d747018e02230c3ba868506661f9c3808133108207f418b81f9040207dc38b87c70f3e20ec45e87510f36220c3d2807b031a02cc3d986b70ec6202c34d83210f1e025434c83290fb61dac45246b78d7e025435b86b90ebd1ece3cd80b3117a1df443686c910321e14190831f01061dfc06a87b28d0b1dd43f38701026621040fe831703f21c5c3e3879f107601a403387530e4e220c45e82330f4a06340c4807b01661a1445c83370d420c84027804b013e1d8c36f875b112a067c0cd81c0917322f43648819101e0c7a3f3c70110821f9c3ba81e1066e1dc44368321026607f418b81f90e2e20ec3a98883117a1e6c36487a5063e06340c4807b0f96206405980950d72035439047e782661dda3bec33305b21df437082a105fa1f9a380c841040207dc19a82c90e0201ac3ee88b90f0e1dda45cc33503fa0c5c0fc820103ee1c5c3e9884f0efe090416c802906661e7c3d7812d025e224436f833711720c843b581a3034219f418f87390fe11f763ee81eb03ca0a841998815066d1c064208335059207f418b81f9040207dc38b87010f121e1c15086e111261dc403480670ea61c9c441823300f600a441d868b005222f403d80b30d0a02b436086f910960ca43df87cf0d420c8404f87e3112a0b6415e808d05f620cc36987c28d431c4c33e831f0ebe1d5c3bc86a30d421fda3f1c0ad01661b0404f87e3112a22bc35f80948f9f02b405986c1117a1eec3648321063e013c02587cf013e203c3ad889510f62062449c7890f0e1dda3c4c33503fa0c5c0fc820103ee1c5c3e9884f0efe090416c802906661e243b8820b0f3e1ebc096812f11220cdc36f832111721dac0d188928dbf0cdc02586de8f130ccc3a88863017a08cc3d2807b01661b043c4835f10761f8c19082ff0cfa1d5c0a1871c8fc70ccc027804b013e1d6c44a885a8f130ccc3cf87af025a04bc44883370f120c8433e88b991721c723c4c333013e225445f489185fa22443c4470190820cd416487010c2208040fb87e30f0e0a8437088b70ee21dda45bc6f903fa0c5c0fc8717117a1d4405e8233005201ec3bb883b0f4a054c45b868b86660b64147874f0d161eb245bc751017a02cc36081e3066e1eec3648321063e1f3c04f880f112a1d8c43dc8af0d6a1bda3f1c3350e9619740fc845d03fa0c5c10081f70e2e1f4c427877f05b2145401483330ca6078c1bd83370c7a1ffc17e82ff0f061b8419086f910ee1f8c3b8887b0f3d1f8e45388050e6a1cec2a083210666158445e87510d9202f411987a5063e13743f1888b00f602cc42586c10652164c44a88b70dda211404a87330876031421488808e0321040fb87010f0e0a8c366833511861be419a822103f21c5c3ba879f1076055c0a488ab0efe1ec43e6877d0ead1ec60cd87cf064221b4431867d0ead1c0638088c30f611f9e16483148f630cd416487b1066607ac03580bb01f11c06420822104fe07f418b81f9040207dc38b87010eea1f9c099879f02921e741998295056e1dbc3ab87cd110b1dfc16c87848f3b1dd438b81f90f3e07f418b820103ee08843ce88bd0ea2218c44287a500f6063442580b306520a4c15b876f066e1d5c0cf867d0ec60c823f3c2210f3a09fc19a87e705921ec445e875110c60ccc05e87a500f6212c059832905260adc3bd876f0dae1d5c19b86e1033e19f436783210ec61ac404688330f851c060ab814f0eed1f9e19a82c90fcd210610081f70646210438081e903d6079419a8333066e0a8440ac2d90efa1b82380c323040207dc3eec1e903d6079419a8333066e0b2416c87dd0efa1c02420c32300d62102451c8a30b1a16242cf85af102a1bc440b88a90baa227435946ed8e2a1f6437a87ed0fea228c26c87450a22147437688230e0612fc25b84c509ae1d0c287851b104a207c384857d1022225c26184d50e82143428c882710421c1c2bd858d0b3a20bc41687050af216242cc85b10de21e542c288990b2e1d22417c7ed105d1e5638a86f50fb2228c3fa87ed0f2e13643a285110a3a))) (q (q (ReplayFast.packedGroup 6 0xac38e87710f361cc435e47718ee2230235ec6bd062e00ac38e82d900f620ac41b80ad06521b540c5818f057a0a5c09886e105f61e7c3b582e90ee20c7c45e80cf0fd11b9e03586e68e3b0c8c44188c182621e7a35ec6bd06451ee63dc889111820caa3dcc8910f7207f40fc87170e3a02f419587550f811c7619583170e3a1cc603d87308e3b0c5c195832d064608cc09b802b0eaa1e7a3dcc1fd112207e438b87b90e3a0c8c05e878b04a61c923c5c323017a1e2c19b831f0346033c18b832b005604c40f180b906ca220c3a88725107e088435587a90d2a1cf4409811302061a023c5c78b06451cf618f81a3107e1ea439e471d8e2e07f40fc88910f720c5c195802b02621c7443687710f3d1c76448832b02620c8c19a871703fa07e43dc832d062e00ac19b81e30e3a08d445e87810e4a1d54108820f0cfa094c41f831f10f21eac08a87a706521e8c161888f0ee61c3436c82c70dba1b9442888b500f6022c41c4879863e078c39e80cf0f511c7619b81e311220cac098871703fa1ee438e832d062e00ac03d882b065221e445d828305260c7c0d188550fb61b0c0a387468fb71f6c18f80cf10560c5c3bc8833112a022441a8721020e1a7c42c485583c6215434348798e3a07f418b807b06461c5c0fc88910f720cb419b81e3065604c401588790fb605dc0bd836d0f321eac089883104a61c4c3938211041e20fc4268695020e20e439480890e221bbc058819911422182418c113022e0c5c015807b10620cdc0f18131063e068c3e580b10e221cb441f8067028a0ce436180a10dc51cb634a872c8f970c7c18b807b0316042c37187cb0e0221623ccc71703fa0c5c448832b005601ec098832303f208043a3879904a61c9c3cf479986da05ec0f18131062e00ac18f81a30f321bec34487710e791d1e195818b0e8d1bee18f81a306da05ec0bb81e3062e1b8c3e587990ef21c8434488330d3e216408186fb0fa21caa43cc71703fa0c5c448832b00561c7403d882b065208040fc87b9026221e43b8879e90f301ec19b81e306460cac3a8871310c60c7c33e80cf10f21a1c04a87bd024a1f0c04086fb0e5e02c441e8151107e1aac3d48812907b0cac41e87b70d8a1fca38ec32303fa0c5c448832b005607e438b832d04661d54098879e8fe704143f947b9864607f418b8891065600ac0fc871702621e7c3b887b90eaa220c38e832d0dd61e943da818f015622e238ec71d06591ee60fe831711220cac015871703f204c43cf832311060c8418b81310f72013c025875b066e078c015879f00ce01a43b88809065a22f43aa87b500f6036404d87e30dbe1a943a64809862e04c4015879f0e3a0cb2448c89106591fce3f98808916b0b6419981a3019e22d2418c831062d1fce06787f290a3089c42846ab8d561ab43e246878346033c343469580921a52418c019106219ec39148919122230c448884f0fd60cdc071832101ce0c7c11c833505921a3c035820103ee1c7c37088530faa1be43c986db0eee0c8419a81f90e2e1e1c09786e9118a0b7c37287750d961ebc36388648fd70cd4164889100d61fac19082ff0ffa1dda3f5c891066a0b24035884f01c21ddc18f868f040207dc37487fd04821fac37087d50fe12246427889102660c8c3e486970eed224642783230f9207f418b81f9040207dc38b833505921a5c4318725041608cc01487770f5e22443d287b5025e1ba419b80d30efe090416c82df064222343b0833310ca1b840f1875d110e1ac435347b5817a01ec05947f185da1fc2427c84f0f6a1d9409987d3066607f418b81f9040207dc38b88c300521ddc191875510761dc438e8727110608d43d2868d0de622840e781d103aa063418f807b01660364190886d066e21c4194827d0f420a5c15e87fb04820b6c42b867f0eba1a4434e885d101a085443386e1027e1f4436888490212050c3c64871862e0074391869d10e11ed63e98333109e0cd43da82c90ed11f4e3ba884f03f21c5c3e981330f3e01ac1918873019e0c7c346872690e71c5c0fc87d302661e7c38e806b06461dc441d884f03fa0c5c100887310be01ec38987530e4e220c18f87a50cfa203c0c6869b10161a62439c71703f204cc3cf806b0ee222f238ec06b064608cc3a9485f80f60c8406c81c90d5a02bc05981d103aa063405e885f0d1a0c7c38e87cb10e6222419481b3003a024238ec18d0642012c3ad813303ce1c7442d8829034e1f6c435878d100e03fc19447d3909e07f418b81f90e2e0cd43e987b505921e1c3cf883b0ee201ac35683230ed21d9c3a98727110608cc03d80b301b20c843dd87130cfa0cdc18f81e3019e1c74421875b0d7621ba380c69f0e411f4e19a87b505921f4a427c84f06461c0410081f700d61f741b587ee8fbb07a43ee8334909f213c45888c3109e22c40fe81f9040207dc38b877502660ccc22e83170f8e1e7c3a8879b117a220c3d28189031a01ec0598715066e078443a8329110a1e8243ac317003a1c8c34e86e310ea1afc04947158e2a1bd43ec88a70fda1fd43a887a50f3618f40c885b7117a01ec0c68189097e1374441856102661d2c32887ff0efa2064364886d0cbe1abc18f85250642150443f8877111612d428a880509b213143cb87350e8a135c37f873b0a221d0c38184b10a3a143c26188010a36135440f87e50e82) (ReplayFast.packedGroup 2 0xca403d882a8f7307f418b8891065600ac0fc87170dce1ee419187c903fa0c5c448832b005607e438b877110c51ee60fe831711220cac01581f90e2e1b9c448832b0f720cd40fe8317005607e438b832d115a1dc4441c32311061e6c39847b98f7207f418b8891065600ac0fc820103ee1c5c19686e7062e)) (q (ReplayFast.packedGroup 1 0x2244195802b03f21c5c373477183fa0c5c448832b005607e438b87710f7222b4441832c8f731c5c448832b03fa0c5c01587b906660cd416c832d0f42) (ReplayFast.packedGroup 0 0x18e831903f20c6c3b881fd062e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10000000000000000110000000020000000010002000000001010220001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000000000000110000000020000000010002000000001010220001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10000000000000000110000000020000000010002000000001010220001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 41, 45, 52, 60, 97, 112, 149, 184, 188, 256] 0x10000000000000000110000000020000000010002000000001010220001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 74 ≠ false
    have hv : Q7.OrbitH7.ext p d 74 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 9) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
