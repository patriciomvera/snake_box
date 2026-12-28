import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021e434859) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc48831) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1c2344678c9)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1a626c49883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1be35c4f897)) (.fork (leaf 0x1f62f45d89b) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da374688cd)) (.fork (leaf 0xf21a432849) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2744688b) (leaf 0x105603262))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfa1d439835) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15426845) (leaf 0x110a1f)) (.fork (leaf 0x1622bc5588f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c718a7)) (.fork (leaf 0x1722644b889) (leaf 0x138840))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xb1d5c2b6)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d236464889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de39c5786f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f637c6d85b)) (.fork (leaf 0x14624c41803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62dc59893) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1e61dc39833) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16e2bc53827) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x115195) (leaf 0x115623444))) (.fork (.fork (leaf 0x10815f) (leaf 0x1ba354668c5)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x19e32c6388f)) (.fork (leaf 0xda1ac3284d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1822844e899) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x14224447889) (leaf 0x133836))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x20238440861)) (.fork (leaf 0x1822e45b899) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee35c63897)) (.fork (leaf 0xf21dc39837) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd212423809) (leaf 0x6b056)) (.fork (leaf 0x1de2bc5382f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1762744d88b) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0xb9d6c236)) (leaf 0x2023045c8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 2 6 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc658523e))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17a2844e81d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b235464859)) (.fork (leaf 0x1021fc3785f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762d459833) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ae35469893)) (.fork (leaf 0x1021c437831) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1d239471865)) (.fork (leaf 0x16a25449815) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1f62ec598ab) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xda1ac2582b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e638c698b3)) (.fork (leaf 0x1822844f899) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19e27c4888f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x20230440841)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21d42a835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x102145) (leaf 0x7)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ce38c53867)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1398c2))) (.fork (.fork (leaf 0xea19431845) (leaf 0xb5d64234)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21c434867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63d4798e3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1922a444809) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xba15429845) (leaf 0xea1941a825)) (.fork (leaf 0x1722d452835) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ba35469855)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d22a452889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea39462865)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1b235c6a8d3)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1da1b42682d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14e29451883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1a22c448889) (leaf 0x10de14426))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822e45a899) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xd613425843) (leaf 0x640a813024043084)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a4738a9)) (.fork (leaf 0x13e26c4581b) (leaf 0x128649276))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x11d88a)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1bc33863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23a472869)) (.fork (leaf 0x1422744a88d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c4c859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c2344668c9)) (.fork (leaf 0x10416f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x10f1a5) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3c43c8750e61c630851062)) (.fork (leaf 0x1aa2644a893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1da3446684d)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x123816))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63cc718b3)) (.fork (leaf 0x14227c4e891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23746689d)) (.fork (leaf 0x13e2444788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xea1cc1a833)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xea1cc2a835) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2023fc60881)) (.fork (leaf 0x1de2c4578a7) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de39c71867)) (.fork (leaf 0x1b22644a889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11a804)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19e3346588b)) (.fork (leaf 0xd219c32829) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x2023c4778d1)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x15224444809) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1422741081d)) (.fork (leaf 0x1ea2d459835) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x128820))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1722a453889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d239452865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1de39c678c7)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xda1ac2682d) (leaf 0x12589a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1c22844e891) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x16224446889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xee1cc33863)) (.fork (leaf 0x1f22e45b899) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xee1cc33837) (leaf 0x12c828))) (.fork (.fork (leaf 0xd216424809) (leaf 0x79072)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c728c9)) (.fork (leaf 0x17627c4d893) (leaf 0x126645274))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xbcd722e2)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d232463889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x17a2744a81d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6985b)) (.fork (leaf 0x20220430841) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb615429843) (leaf 0xea1541a815)) (.fork (leaf 0x1762dc59893) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635469893)) (.fork (leaf 0x1e61d439853) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x17a2ec5a8b3)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a233c6388f)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x124818))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c22844f891) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19e2bc4788b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722dc5a899) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3646b897)) (.fork (leaf 0xea1942a835) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x101147) (leaf 0x5b036)) (.fork (leaf 0x15e2ac4782f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1b627c4e89b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xb7d68236)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da374668cb)) (.fork (leaf 0x1d21a433849) (leaf 0x122814))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15623c45883) (leaf 0x103e00260))) (.fork (.fork (leaf 0xea15429815) (leaf 0x620bc1682b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b235462855)) (.fork (leaf 0xf21d439855) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1ea3cc728e3)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac3384f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c629c51883) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e639c728e3)) (.fork (leaf 0x16625449883) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1de33c5788f)) (.fork (leaf 0x1722d44c839) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x10c177) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12620c09803)) (.fork (leaf 0x1622bc54831) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1f23a473869)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xc0d7a2f2)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17a2744d81d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23646b899)) (.fork (leaf 0x102a03) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x19222424809)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c234467891)) (.fork (leaf 0xfe1bc3382f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e639c718c3)) (.fork (leaf 0x13a2644a893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2ec5989b) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d21a432849) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2744888d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x720dc1a833)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xea1cc32835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1422644a889) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19e334658c3)) (.fork (leaf 0xf21a433865) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1de33c5786f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b634c6585b)) (.fork (leaf 0x18628c41803) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62ec59893) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1b635c69853)) (.fork (leaf 0x1e61cc31833) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15229c52889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d2394628a5)) (.fork (leaf 0x1ae2644b893) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1ea3946a8c5)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de33c6588f)) (.fork (leaf 0x1da1b435865) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744c821) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1a224447889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xea1cc32863)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1dc39867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd212422809) (leaf 0x73066)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x125643484))) (.fork (.fork (leaf 0xea19422825) (leaf 0xbbd702de)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(prev h 3 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a232463889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xc758723e))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2744a88d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b23544c859)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12f82e))) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0xba1540e815)) (.fork (leaf 0x1e62d459893) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ea39471865)) (.fork (leaf 0x1aa2744c895) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x17e2ec578ab)) (leaf 0x1f62ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xde1ac2582b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e638c59873)) (.fork (leaf 0x14227c4c821) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fa3746689d)) (.fork (leaf 0x15e27c4788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfa1d432835) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x107145) (leaf 0x4e01c)) (.fork (leaf 0x15e2ac5382f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee39c63867)) (.fork (leaf 0x13e2744d88b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xb6d66234)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba334658c5)) (.fork (leaf 0xf21a433829) (leaf 0xced96242))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13623445883) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xde19c17827)) (.fork (leaf 0x17a2d452895) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ba3646a855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d22c454889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1378be))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xe21bc3582f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c629451883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2023846c8a1)) (.fork (leaf 0x12e25449883) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1722d454839) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23646b8d5)) (.fork (leaf 0x104177) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822c4578a9) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x17627c4d81b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbfd782ee)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 4 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xee1bc33827) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1d239454869)) (.fork (leaf 0x1ba2844e88d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23646a899)) (.fork (leaf 0x1021fc3b85f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xda1341680d)) (.fork (leaf 0x1762d459893) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021c43786d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1171a5) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da3a4728e3)) (.fork (leaf 0x1aa2744a893) (leaf 0x13583a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xde1b43584b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c22844f89d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba3546689d)) (.fork (leaf 0x19e2444788b) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xee1cc1b833)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c698c7)) (.fork (leaf 0xf21d432855) (leaf 0x12a824))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x5)) (.fork (leaf 0x1de2fc588af) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b22844c889) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xb4d62234)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21a433849) (leaf 0x121892))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14227c4d897) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b632c4d85b)) (.fork (leaf 0x15226444809) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x108153) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2e45a835) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e636c698c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622a452889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1da39452865)) (.fork (leaf 0x16e27c4b893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1a233c668cb)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfa1b43282d) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844e821) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1be35c6785f)) (.fork (leaf 0x16228448889) (leaf 0x10d613424))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x2023e440879)) (.fork (leaf 0x1f22e45b839) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x610a212422843084)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c72869)) (.fork (leaf 0x17627c4d88b) (leaf 0x13b846))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbdd742e6)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x120810))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1de39c678af)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x14622c41803) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x13e25c0f817)) (.fork (leaf 0x1762dc59833) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e635469893)) (.fork (leaf 0x1e61dc39863) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3a472865)) (.fork (leaf 0x1aa2d44a815) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x17e2ec5b8b3)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1be3446788f)) (.fork (leaf 0xe21b43582d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822844f821) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c237c6789f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xba16c2a853)) (.fork (leaf 0x1722dc5a839) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be35c69897)) (.fork (leaf 0x1ea1d432835) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x6604c)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1762744d893) (leaf 0x13a844))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xb8d6a236)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 2 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da344668c5)) (.fork (leaf 0xe21a432849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x131832))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xda1ac1682b)) (.fork (leaf 0x1722dc4b837) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1b23544a855)) (.fork (leaf 0xfa1d439865) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1762bc5588b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13225c4a889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb0d5a2b2)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1a233c66891)) (.fork (leaf 0x1de1bc35867) (leaf 0x12681c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce394718a3)) (.fork (leaf 0x16625c49883) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2ec5589b) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23646b899)) (.fork (leaf 0x1021e43b839) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x18620c21803)) (.fork (leaf 0x1822c457831) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239c54869)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x11e80c)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x19e324638c3)) (.fork (leaf 0xee1a433827) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23a472869)) (.fork (leaf 0x13a26c4681d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235c64859)) (.fork (leaf 0x1021e42c839) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x15222414809)) (.fork (leaf 0x1e22c457831) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1a233c64851)) (.fork (leaf 0xde1ac2782f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e6394718a3)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21a432829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3cc69873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2344580d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e29c4b837) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xea1cc32855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1de2c4578ab) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c71867)) (.fork (leaf 0x1b22644b889) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xb255d2b8)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21a433865) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fe3bc678af)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x18624c41803) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xe615429813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61cc31853) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3a472865)) (.fork (leaf 0x16e2644b893) (leaf 0x13683c))) (.fork (.fork (leaf 0x10c15f) (leaf 0x1da394668c5)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1be33c6588f)) (.fork (leaf 0xda1ac3282d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1c22844e899) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16224447889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xd219c32863)) (.fork (leaf 0x1822e45b839) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xf21dc33837) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb212422809) (leaf 0x72064)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b62744d88b) (leaf 0x125643274))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xba56d236)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 2 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ae33c63847)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1da3946686d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1f23646a899)) (.fork (leaf 0x1021fc3783f) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ae35469853)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1da39471865)) (.fork (leaf 0x16a2744c895) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ee39c5b8a7)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xde1ac3184b) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x1c22844f899) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1d432855) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x103145) (leaf 0x87)) (.fork (leaf 0x1de2bc558a7) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de39c53867)) (.fork (leaf 0x13e2744d893) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xb6565234)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21a433849) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63d479873)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x11e23445883) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1722d44a835) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea35469855)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1722c454889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13783e))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe21bc35867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16629451883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x116a2b)) (.fork (leaf 0x340580a012223846010) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23a473869)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xbf57723a)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 4 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae33c638c3)) (.fork (leaf 0xee1bc33847) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1d239464869)) (.fork (leaf 0x1422744a81d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762d4598a3) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x108a0f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3545a875)) (.fork (leaf 0x1161a5) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1181e3)) (.fork (leaf 0x16a2744a893) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1f636c5d89b)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x102169) (leaf 0x123896))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63cc71873)) (.fork (leaf 0x1822844f89d) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15e2444788b) (leaf 0x107607262))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1ea1d439835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x2023f460881)) (.fork (leaf 0x17e2c45788f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee39c71867)) (.fork (leaf 0x1722844c889) (leaf 0x11f637270))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xb4561234)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(bitC h 48 1 5 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x19e3346584b)) (.fork (leaf 0x1d21a433865) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c4748d1)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f636c6585b)) (.fork (leaf 0x19224444809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2e45a895) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e635c69853)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d22a453889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1ee39c6b8c7)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1da1b43584d) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227448821) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1a224446889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x2023c440871)) (.fork (leaf 0x1722dc4c839) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ee1dc39867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b627c4d893) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbd5732e4)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b232462889)) (.fork (leaf 0x398370680ce18823026) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1f63746d85b)) (.fork (leaf 0x12622c41803) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e6354698c3)) (.fork (leaf 0xee1cc31853) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1aa2744a815) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1f62ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de37c688cf)) (.fork (leaf 0xe21b435865) (leaf 0x124898))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x14227c48821) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1a233c2884f)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ea1d432855) (leaf 0x12b826))) (.fork (.fork (leaf 0x107147) (leaf 0x5d03a)) (.fork (leaf 0x1de2bc5582f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x13e2744d81b) (leaf 0x12363f272))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xb8569236)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 2 3 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba344668c5)) (.fork (leaf 0x1d21a433829) (leaf 0x122894))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63dc798e3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x15626c45883) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1722dc598a7) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ea3646a895)) (.fork (leaf 0xf21d439835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x110197) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1ee3cc738e3)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1e2344678cd)) (.fork (leaf 0xde1ac3382f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1662ac51883) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ce394718c3)) (.fork (leaf 0x13625c49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2f45d8b3) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021e43b859) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x14620c11803)) (.fork (leaf 0x1822c457891) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239c64869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13c848))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xc157b2f4)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [94, 95, 89] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1a433827) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646b859)) (.fork (leaf 0x104a07) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2d459893) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1a233c48851)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e639c718a3)) (.fork (leaf 0x16a2644a893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21a432829) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f63cc718d3)) (.fork (leaf 0x14227c4e899) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2744680d) (leaf 0x106605262))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ea1d439865) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622bc5388f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de39c718a7)) (.fork (leaf 0x1722644a889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xb355f2bc)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b633c668cb)) (.fork (leaf 0xd219c32849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023c4778e9)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f636c6985b)) (.fork (leaf 0x13224444809) (leaf 0x130830))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2cc4a835) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622a453889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1d239462865)) (.fork (leaf 0x16e27c4c897) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1be35c678c7)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1de37c6788f)) (.fork (leaf 0xfa1b43582d) (leaf 0x12581a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1822844e891) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be36c6789f)) (.fork (leaf 0x14224446889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xde1ac33863)) (.fork (leaf 0x1722dc54839) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfe1dc39837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xd214424809) (leaf 0x7506a)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1762744d81b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xbc5712e0)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b232463889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc758730c))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23bc678af)) (.fork (leaf 0x13a2544681d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be3746d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x107151) (leaf 0x13a2540e815)) (.fork (leaf 0x1762dc598a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1e61d439863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ca38c62865)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1722dc5a8b3)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de344678c7)) (.fork (leaf 0xd618c2582b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1e634c59873)) (.fork (leaf 0x1822844f891) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x19e27c4788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xbe16c2784b)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1d42a835) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x4f01e)) (.fork (leaf 0x1de2fc578ab) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x17627c4e89b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x11b806)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19a32c6288d)) (.fork (leaf 0x1d21e434867) (leaf 0xcf597242))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1be27c4b81f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xee19c1b827)) (.fork (leaf 0x17a2d44a835) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1b235462895)) (.fork (leaf 0xf21d439865) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1d22e454889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1d239c728e3)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c668c9)) (.fork (leaf 0xfe1bc35867) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc72875)) (.fork (leaf 0x15629c51883) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13625449883) (leaf 0x134838))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f22e45a899) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b235c6a899)) (.fork (leaf 0x106a0b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x11620c05803)) (.fork (leaf 0x1e22c4578a9) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b627c4d81b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xc05792f0)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422744681d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021fc3b83f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1021c437869) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15e2a4538a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1358ba))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762cc5589b) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda1ac3184b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1f63cc59873)) (.fork (leaf 0x14227c4e821) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ba3546685d)) (.fork (leaf 0x15e27c4888f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235c69897)) (.fork (leaf 0xf21d432835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x85)) (.fork (leaf 0x1de2c45782f) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b22e44c889) (leaf 0x139842))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xb5563234)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a433829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3d479873)) (.fork (leaf 0x1be2844f81f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19226444809) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb215429815) (leaf 0xda19416825)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e636c69893)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1722a452889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea394628a5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1be36c678cb)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda1942682d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1c22844e821) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1a228448889) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x2023f44087d)) (.fork (leaf 0x1822e45a8a9) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfe1dc33837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x11d80a)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d234464889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x120890))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1de39c6786f)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be36c6985b)) (.fork (leaf 0x18622c41803) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1f63cc5d8b3)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1b435865) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c22844f821) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x12223c46889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45b8a9) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21dc39867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb212423809) (leaf 0x6a054)) (.fork (leaf 0x15e29c4782f) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1b62744d893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xb956b236)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 2 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a23346288d)) (.fork (leaf 0x1d21c434865) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63dc79873)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19a2444688b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xba15422815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfa1d439855) (leaf 0x129822))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762bc5582b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c718c7)) (.fork (leaf 0x1422644b889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb155b2b4)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12689c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ce39471863)) (.fork (leaf 0x16626c49883) (leaf 0x110619430))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2ec5583b) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23646b859)) (.fork (leaf 0x1021e43a869) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12222408809)) (.fork (leaf 0x1e22c457891) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1422744d895) (leaf 0x12be50278))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x11e88c)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 85, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdae392872303950d56454835486c31e9c5cf87ac86b718e45c2863a86af2b5c3e585d70c710d5645381ca86a721e443d8af486a32a345498af4868b202c434434395c223ac5da88e4868335dc11f8d78867f053c23d81b8867b21ac5d6886884af095c56d41ad835a2b7a19ccae506060a52129c25315b50cde38d8ae8866b07c4180880510e10cce0a7841486632b6c13481df04b10c8634d86e686231dbc180430b90da2ea4438430995aa01a413480d6860726144c381ca860321f443b81f085fb2a5c57442fb8c4a2b5217cc3c105eb13a425442eb91e60baa177c93912662bd2176c325064e071a0d6c1ad118a0bae47b81f085d318a456a42e780ee089a172c6f117221baa171c10902160782170c7f913d226da16fc88d1122072a118c231166e08b20d6cadf118206b446242dd863a0c640e342db8d3613a457242d786460c840e342d59f023e42125c24b1bb50b4e1258dd885a3092c6eb42cf84963752166c24b1ba5087e10f8cf48597087c67942c9843e33c2163c21f19dd0b1610f8cec8443088467342c18442339215fc22119c50af61108ce08577088466f42238446332a15cc22319910ade1118cc6856b088c66242b38446330a158c00b19750ab61388c62855709c463042a984e2317a153c27118b90a961238c4084bb097461842a384ba30ba130c261184509fe1308c208467304c13f823318090a8613f8c00853f2b4416b429790022b8a14acae5152e20444eb42938de22de437742738cae196457a426d8fee27a4411424b9b9e00046e8424980be0152122cc39187601be2cd806f15bd08962da8ae0844732fc0fb8cc08443336c66e81518d460544572421f99d2081c67540b78bce02dc56d40f1995632a463e8b2918fd038664980e11929002e0058ca51926325408b800b04de09c465280f118a6318c63a800b04e2091c65280f1194e322c6468c7d18fe31c4630829318a1045e6338b2718d103c664a8c9318922c74625400b852a03c41388c6504de315c1368c4704ba30dc08b822104460894122821f00163e3c7c68bc68017002c5ea421f843e2f8a122c24917d908961228bfa8447089460542218442306a08bc24b185103c6138826f048e09741308c7918f6319c6348c6318a631546248c4b188630c461180f10466088c6018c0517fe2fcc08b8bf081e3304c6068c0f01e209ca14ac27104de091c6478c9118fa31fc1428c7518c63154149cc4118722c5c61d428598fe31f46338b2318d109fe13f8bef03e62fc213fc22317e509ce3188ad684e331640fc8c5a84df091c1368c44848f09bc13882470466088c60a8c17181e300c6028bff17e604545f8427184c23092137c25d186509b613682610496309a136c25d1869098660e8003183d097661581f51859092e110824718310886112822118110896122822517f10916124824517d50926124824b1f1a3e2c5e2424b80162f4a124c21f17c1091e1108233180d0886112822117ed0896122822517d1091612282471f163e245e1424780162f42122c21f17bd08ce110822317e90886112822117cd089611282331f123e1c5e0423380162f3a112c21f17b9088e1108be5044608947c28f83177908960058bca8447087c5ec42218442088c7c38f85177d088e0058bcc84432f6c10fcad117ad002e5668bc8801300245b8800a843700245b7800a843300245b6800a842300245b5800a841b00245b0800a800f00245a8800a800b00145828006840f0014581800683f3001458080068007001457f80068003000457e800283ef000457d800283eb000457c800283e7000457b800283e32b4c5678af083c32b445668aee83972b3c5698aec838f2b345688aea836f002c5658008836b2b1400541b39452002a0d8ca27001506be40e8006835b206c00341ab902a001a0d4c7e90005069e3ee800a83371adc003418b8d6a001a0c3c6b3000d0606358800682eb1aac003416d8d52001a0b3c6a7000d0596352800682c7173c00341618b9a001a0afc5cb000d05762e4800682b7171400341598b86001a0abc5bf000d05562de800682a7160400141478afa000a0a2c57b0005050e2b88006827f15bc003413d8ada001a09dc56b000d04de2b48006826b159c00341318aca001a095c563000d04a62b08006824f157c003411b8a72000a08cc5370005045e29a8002822b14cc00140f7800e14c400240f5800e14bc00240e5800e14b400240e3800e14ac00240cf800e14a400240cd800e149c00240cb8006149400040c98006148c00040c78006148400040c38006147c00040c18006147400040b18006146c00040ad8012146400540938a2a0022048c50f0011023e2818008811b1404004408b89fe0022044c4910011021e1d38008810b0ba4002408385ce0012040c2e5000901fe171800480fb0b84002407b85be0012036c2dd0009014e154800880a3057c002404f82b60012025c127000101260498004808f02440024045811e0012021c08d000901060448004807f021c002403d810a0012018c083000900ae0288000804f012c0024025808a0012011c043000900860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x14860fa805481b7036c56a40d381a62b5206ac0d515a9036606c8ad4882f105c572441f883e2b9220ec41d15c9106e20d8ae4809b000c026445988b22b9a28fc1f70cf90abe00382ae8a3b26e4571451b93762b8a28cc9bd15c5145e4268adc8a2b086c561451390a22b72288c8e915c1143e4718ae08a1b2974574450b94c22ba2283ca5915d1140e3d58ada8a0326cc57144ff94c62ba227eca5f15d113ee52d8ae881ff03fc56b40fd81fa2b5a255c4ab15d113e612c8ada84b7096c56d44f78c7e2b5a27ac1f50b0513ce3218ad689d718e456b44cf8c822b5a219c63b15ad10b63d68ada856f18f456b42a98f4e2b6a004c0090a2d0986216843315e5027e15b809f196632d46558ca901e20aa404f8cb301e232a46558cb50c9e2b5c64a8c991906098463380b718d10aa656a8111192632646418261022f319c0558c68813f133c1548c951926045c1548c9309d6133c04f8261190a31ac153848d048a0a8c13f849b05422ff45858bfe89d70aa464984cf15aa31fc641809f04c1045e63e8c83022e098204fcc67013e31a2273c1d109c30a2c12f44dd9d26100c74a433f95b61e945ca87a8816702cc05781c6804f2b543da859905f5008e0138023067d040e0818ad689b707cc41485590a791366486891315e9135622c8ae68937126c60842a985523272249c4931ea9134e2498f52899f0aa464f4245848a30f2246c48d1899133656f87fb129e2302265c84f15b9131e05c81dd090d131656f838507162b74261c7fb11910c3671f830d1c81121e0fa831d090d12f66bb875d1af112de74988f91d2912be38081cd03e200140f044ad9b6a0a146d944a79b0a361c6bb8d791ad62d3c6b144a59c7e21fc72040d195aa034c58f80d089471f2c3d144a18be61e8a23eca1f08fa2b9224fc14f08390bd623d82f4890b0c0424281f0877b02d412f435994e229ac57a42f596aa1162158c8f511e22bd2155c88f11260a9617a8ae8853f2b5406d8b0901ad0a3e56d817704ce096a142c7cf15b60a3a138cadb04d60952137c5b30c71091e1de8ae884471a7c373422182ee095210fc35911f22b7a070c1f30a79037e5708ae5083a105403e8813053d02fe44c88950395002e24f84a1043e088412e8cd904460aac152800b048e09bc1388cbb195232f4633828501be31a46338cab195230e461d80bf0bfe2b5206fcc4118aa03846348c67195632a46248c4b01be18b456b40e198c631446308c771916038465042a5854a31c415880f1190d0aae15880f10556322c651800b197912860bd8d02893f341468942b982f6340212ec2b9093e0aa4651825d0556323224fccb9055232746498c95196e32ac5958ca8855309746448c87050a09861198c6c84bb08cc1528c7284670aa424f84a104ba098424d82328943091461f449f891a313a24dcc0d0aba303a24ccdc1000e370a24bcdfb000a37f224ac49505ee382224acadd105638221dfc3bf15ae3b0c1ce8ec4877f3b0c1df8ec488e311c45718f2714263c92238cadd1e4a11c4793449395c63d4422d8f4e89233dc410d8f72855b3de40048f7a85570a9463b82ad091a09bc62942a58556124412282a48923123462842459872091456a806b187505ee67b8cf902f62b9a247cae11bda204c6f7448d989201e46254489995232ac335866503e1121e0308054890b1fd442a44839296251457a4481913a16342c1447f95ae115c2e985d5039510c678484311e1511d63758167028607c2239cad702b2058431d446f86261dc41a9446d917e2b7a232c1cf15e5059e37381670dd50c4e3b9877706010c3e189830f03c1118e22d8ae288c312bc574445f8f9618e222dca7709962ba222bcad70c7a055c22ac64903e1114e0e981d5038d114640888ec889b189c56a444782de04e40dd81a2888b08d409c8208888700cc06e423989a208e41024441829a089a21fc1d500a910f604e8ad6814b028405281c688570f3c1e681c6885311742338af2884f0efc56b442595be1fec49b889714e6108a0abcad70c7a055c31c442391822b7a20cc9b515c5013e113822d009e104e11b81e0882301a4069440f8cce19a457a440d93d6279c4f289e903e219843318af488173c244f68f0a88132b9c5ac8458848735dc1218d78880f20b40e5440595b61f1c38d87a88807242448181f088030d5452c43ff91ce2b821fecd2d1a850fee6bb823b1af10fde4b58ae087eb259c49843f396ee190a1f8c8ed1702239a082c10515ad0fbe4648ade87db204450e833c87d723b45c188ea84ab095456d43e993b62ea44ef43e391120f8a1f3cf3904223cea1f2cb4b04a90f8e326897687632b844088a970761041e56b8299020d0f860838ad687bf07c43fa88c882032b5c58d8100844b29745cf8a6280f301e41128ad687bb398c73c43db9d9e083476843d19eb60f421ecc7fb15c50f5e4b58ae087ab0f0425443d396be12c21bfc37f1ec90f461bf8f628793279c4f28af4877f25bc57043bd89662d2425443bb93ba2b921dcc63f16ea19021dbc7ff15c50ed657289d9177627721d1ca9707450ece2e9858287630d5447143af8992075c25743ad900a23aa1d4c70b0cf90e9e26484ae874b21cc5bc88708747204447143a195ba21345d6884a873f241457a437f9ebe08647b0436d8d3e275a1adc35b15ad0d5e56b855b06ad) (ReplayFast.packedGroup 6 0xa2412f41ab90d221b40d584748ce700a42084671838e114c336466f8266052c291466d826605a4291466b95be163c54485b68cd32b8c54487fb0ad116de56f87fb0b6d199e0f88301100e21ca331cae30a32146c3fb868503e119864bd897d039519663f8856a890b121456e400192f60002319c0a90c65195e0f3812c8c8709a405481d104bd19064f489eb03e118fe1e383c115c629d427d463d83ba076c314406f80de2b5222dc4c908b613ea000c7f30001104656a8277082118ee57484c903ca11821d7c3af15d118e6254863783de07b40e34635837606fc0f04633851209ac0b5825e8c630174207445b88b62b8a317c27702660672316c5e909e90e561ca894f15bd18a61828307038d189e4c08983039518964c085bb901615aa2dbcadf126e108a2d3cad501b62c5406a45a39dd63bf2167cedf1d760b3a2d0ce971d510a8e1518e888b3f39b4744459d9cda3a0a2cdce451cb5164670d8e2e8933386c71a4495893212522c4cd7d1b25160e6be8d988a0b0f8c6b344ad9aa2359a24bcd511ad90b161628d4282f705ec68f448f9a12347a166c17b1a310af66848d1885470a8c2d18e6e85470a8c2d08e5c85470a8c2568e4685470a8c24b8e308547123c15182bd059a3792247c48f1c390a8e25782a30b3e36aa257c4af0b3a3652257c4910b3635fa248c3e30b2235a21f1c3e30b12354a1f1c2c50b063512162c2bb058a34ba15dc17b0576346a124c1f500220b5c124417b856605ec68540a1929208341f1405583ea028402f81e900a9122e37c81c5095d11c656d86bd0f9617b43d143a98d7625f40fb869b0d060ea21d9c8a90b1607d438a85af07650c5e2458316889714142254233846616ea13fc233193209fc2488cb0856708cc15984711935124e2d3849287cf0f9c2db46238b4e16da310cf071e2d187e7828f168c2b3c1c78a460d9e0a3c52304cee51ded17fe7728ef48bfb3acc16945f79d223a922f7ce8f1d49179e7488ea28ba73a3c75145d19cc639ea2e7ce3b1ca1173671e8e508b9738f472945c98592389a125cd9f0495171e6d0824a8b8b35d46c445c39ae636222e0cd751b1516fe6a58d5c8017002c69d45bd801634e22ddcc99056508ce2dd823318dd16ee6358c84855b3da415642cb9ece0ab2160cf691ed90ae67b38f6c813f027c69142a1813e3482005c09f0016349212ec2a11a19027e2dd82b905960b0404f825d19ad16ee1508d108b730a8468742ad9ed60ab21bfcf5d06fd124e7a684928b6f3d2c24944d39e92134a2dacf4709a50f9e79183e68b4f3c841f3449b9e3e126a246cf1d09350f6e78d848c85a73b0416942d19d7e0b421dfcebd07b60efc76443db87b63b522d1ce590b43390c256ce2d092f123c70c42c99bd60b22163cde9058d0afe6f382be892b378c15e448f859a125424b8de1091e37c224bc4971bfd125624a8e0a849736c412542b59b5e0ad2153cdad054d12666d482a2859b167c16684991b4e12b46db4499893237122cfcd910b3b35ec2cdcd650b23353c2c4cd410b0734ac162cd17057705ec68342b3995e09fa0bdc49102f60b1415d8cd1195a0aca0bdc17b19f5124664b847198d63202122cbff04890b565fe8244855b0b5415684911eed0ab61568f7e85ab0b5423884911ee911c61568f7c87cf0f9c79b84711e590f9e1f38f408937126c79a84711e55126e1f38f3e891b123479984711e5112361f38f3c85a70b4c1df8ecc85a70f6c76c42d185a20efc76542d187b63b5a167c2cf077e3b1a167c3db1da50b2616482cf091e37e2167c4971c0d0b2624a8e12858f0b1c164848f1bed0b2624b8e04858f125470842bf857e0b1c2478df4858f125c70142bf892a383a15ec2bd057e123c6f942bf892e380215ec4951c19092e12582bd095a36fa15ec4991b990ad616982b5095a36f215ac4991b950a9e16882a7095a36ea153c4991b910a8e16782a3095a36e2151c4991b8d0a8615082c9013e335415f42a182f633fa13fc27f058e0af415a8cd284ff05ec67e4245854e123412282a304fe0a8424d43c7878e2b944bf8ae28b033cbc23e8f308aff260c34187130a3d15f675c83871d6d11464b68ae0887f13a4276845115c905f60fa8077087d04b60fb817d029204b2000c001106220343f5457b95b605dc13844c5870613122bcc38315be29cc26244a183ea017402a442795b61f2c250439d8af20e742134579922e0de22bbc1f5012e01dc02a448183ea12022bac0b503ce0a2c0c1825e881f07d421f440d93ca279c207840c8ae72a5c5728a9d066509b6002826c85f30be457445718df207146558ca90caa193c257811f15a9096656d8255167e09622b7c19f165a0682258c4b115d10406080810486c30d8456d409583f202522b6c4b115d112a62548ae8896712cc5744415882a2b921a3c34715bd15ae00087ea842308445164569936e2b8a2b3c9d915c915964f08ae48ac7276c572421984322ac22b0c0051045157e4eb8ae48a13277c572421b8436142206bc0d715a915363108ad48a7b188c56a453b8f522b6a29cc1f90ba114de4638ade8a6b23ac570453391ca2b82298c8ed15c114be4618ade8a5b231456f452b800615ca294c20d12ed149e42a8adc8a4b214c56e452383ee04b21a4c34915bd0d2e1a58ade869f0d3c56f43ab841a0eaa1a6c34d15bd))) (q (ReplayFast.packedGroup 6 0x3c447578f0105a221564018ef090a705cc0ce48518f6e284428a442580d21092427c59503e12136572847b0829212e572847b083910e621c89ed15c921262fd85f9039503fe07e8b1f01fd21160a085008ac7257c28743b78e362a6c5324297852e0edc56e434995be0d3c58a83488a9b2b942b28b910ac501be3da85990a9901ae035806e833b11a40ce483d8f5a000c0f0419d80660672017c02f0e7520de01c81e082db05b4376480f901e15aa41ac95f07d9208e0998277040120864168658852b287414a481f92f22a5c532481d9c56392472584a51c2e16420d7c383063e1b1209dc527027606bc0f845eb8bd61a4240dcae90e6a2b8445084fc8f0b034c02080d4839b2b6c0548784838b349c69481c5039a078222ac64708a901461008051040920662ad82b6902f04340878af28c772ba440b83cf0c7610aa40bcae9099215b425981e305ad18ee16b863a902b03c415987ab19251e2e50e83210f160cf23e4c4c9068d1e8e31386588d9f25244aa8af48bfb285c43d874a8b932b7c3d1852e848b2b8c1228f030c421f2436745b98bae10b22bec2450d9d124e12284928a8f15f42fe42cf8a8e15f416743db848a0f6a1dfc57d077d0b5616a85b8892b1c7424a42bf8e3a0afa163c71d058d097638e85c882f70b5412e4037806e0b540bd409f85aa027a282c2d5006e1412248c2d5006e1242166c03705aa0b32257c2d5006e12ba162c2d5006e0b1215dc2d5006e0aea159c2d5006e0aca078c2d5006e03c21f1c2d5006e0f8c6b645bf801616fa151c2d50e3a00dc1514623848a188a1f3c24507cd126e122849a891b091424646098a8e18222ffc5470bfd0b462be82d085a715f475a82d29013151c77048038a8e3b8a23bc5dd0bc2072a14dc4ef08ee0e6c14d800890032b54085802d01b51ffe0a685228947128c56d47358e6a2b823fec17715cd06160c18185038d1fb61fd8d8488af2b5c071854f08ad036606c8b0701ad1d5640687548a5b14bc5d0852c8fd7226c44e81ca8fd32a643a0ca730e811f9e56b809d02051f9603f81e08fc7156c50e88688fc32ba438d8a9b0a0d1f7e2d583fe84b32b6c13482588fbb32ac3278ca8822f319c63481170bb62b521f4c64112f20fa23edc7cb0de11f5e4bc86410a351f5656d817f0f9f0a2412d47c99e223c4c2058efb1dfd1ef678487ad1e151ee613b80d28f5f20cc3b7c95f12611d8e034806b08451cee56a80d516260362399c76315c116f6031823704110c361868e331c2a387a1cec39d014618a22c0c8251052072a150c9ed08762b92005c2d50b7a002c0e18d1480170a84005454795ce3b6c1e38edc85ab33340a08cce848b16045734037806e09143b78ad50a8e0b5201bcadd05aa00dc122471d8e3a1cec56e457d9d723adc1c8857d0e662b721c8c39115a91a8e3518ade8e8f2b6c04d82910e8d1eb65068a0b03e11a1e3438ae28f5732ac0888ca8825704ac09e84328f532b541c6812501ad1e9e27b812909d51a9656a86490a8a1a9429ecb7b0a791e96325864d15e91a963528ad48f472df41f7479995ae07c42a884568f2b20444f1479194262b8a1c8c79112ae0e4456e479192a62b7a3c7cad70b660d6a3c5c80d03951e26329865115e91e1656d826b02ee095a369cadd06021b4c0f8478395ba0c040f887f70a4d1d064bc850c8af72b6c0548ae70e8215ea3bfc47d10d91df627484b48ef701dc02a405780e6015a3bbc4630942017410782048eeb0bcc56e46db8a1e1b6c298815903e109fe5708a9b0b66143a119c15b02aa10ca078c23301e209fa3b7c2d5006a09123b6ce1f1c651dae7848a0d1e151da606b802501a5070e69381c31a511d9e2d781ca87e30fc457047658ab62b844b581ab0ec723dc2d485108ec33bb477f472f84461a7c397475f9a4e1c04694475d9a9a35523adc3ef02ba108a3aac7ef0ad51d460f381e9038d1d3e0ed81dd038d1d3603a80948e9721b45d3886e8e931544436474795b609ac0b582568e832b9c56d81db03ba18a239fce691ce11cf669386f91a511cee6ee83b71bbd1cd654b84f115c91cce75b83951d711cc629881590a1d1cbe09586ee8e5b156c56b41218d0a27ac280411f995632a408f812103c11cae28f81ca8e5307c4175880511dd1c867458e9e80af015c290471f9d3e3aba38ecddd052e377a38bc135024e10ca36dcae1100a14c40d788728dab0c040f8880510e51b4e3fb85128da33c04788421f843e0782367c623091a0dfc2da82b907a20b2a365c75903e11b1e1458ad68d8b2d5c1bc46c19aaa35aa35cc4cb1742144a35bc58f09e91ad62ad83ec8d67165c46546b195ae25ac56b85b30ab613aa357c58b09e91ab6054838306f1060620c81810a3113e656d8253167613e2355c53f01c11aa62798b81056d1a9e3fd813b8a2e04ec29343df95be06b4175859707bd1a962a2864908991a8e17581f10fea14da350cad70c8e16a427b469d899212aa34bcadf0ff62a2421146918b5e13d2331cae30c82198a266cadf15121332161c0a3014e071a14bc29705862b7a346c22b166608b2345c1cb0cee0382344c1ef03da18a2343c685141a140233fc1eb0c6503a603c80e909d5048e092812315e519f65398ae908c6075c230467b83ca078c31446798a82038233bc6bd0d76072a33ac173038d0fa61f48ae488eb) (q (ReplayFast.packedGroup 6 0x26c62d08e2a935f2b844d78ae51eae2a9c7ac49af9eae13c47ac49ad9caa26b472a8ae11126395a4d6cadf063e395a253cd71094d0bee17d8b7305d126ae69e81d91a7d1fb66b18d6f0fd90e561ca8adc93173bfc74d898a935321547804675906220cc0e542ef85de0fba0bcc1790ce9269e2c48494934b156443744f995b60a2c05a84f893470a2c0bb826b0136097a4cfc2770b7915ae0558ad7192a1eac15d4341839621742b542b381562b5c64987dd0575045e05582b3068102ae6338c69022e02ac56b499d9aae35ac4a9499b91b638da4cccadf129a16642364997870602741bc470b8e161c340e542b3856603c43ee8c94932b2b7c49b83ee932701ac034852e8a130eec5d5850890bf2ba41e0885e93232b6c1338adb03be088233cc5590bc619e24c7cadb0e1e0cfa187ce3f061e39024c6c2a71b02365a4c5c3bf1dd926260c586e892ff074412d49778df21ba23bfcadf0b321dfa153c71d054d125638e8494856b1c7415a45c78e3a171a125c71d04951dfe56f8a79084511e623c877e92eb02a456a46219df22b941648f01048a1884776857d1dd2102c7884973815202d456a85db0d6112fe25f821a92e31a642bf4421829e10824b7cae914f2223c286496d95d22afc450850692cb12dc73f475d9b0a129c25e875c92c3118c53a820092bb10e415081e0878f0f1c57349578aaa24ca2b3c4ed09d2159a377c6950dea1bba1f5cae1100a23cc1f549558ab61f2c0b348879c7e221c720495387f636024a8cee71dd920f6150883c8d631ac43e98ad68983130410d494990661564434446b88d61e4456e494795ca157c5db856692871f4c34f8752927b29cc40f46a381c603d435141ad835a2b7a41ec439107924ee03180dc922b16bc275484f84f60a1412d41ad909e06b2209c0630825213656f88f312291c56572814f10991c4e389871503951b1e36384f892732ba445585068e3b369413d8da2813f1c7404f89351a39027e04f8d34926b349c6948b431a2924ce2f08678925f189c395492d84ce02d40bb84e69257118c539834a9253195432d81f08e23074c1e287fe83ff01a413b8201168a07fa03dc03504ee0692036c06d00f60d32040c08501020d321eac70f0e222ba4274831b07a90cce57284e906650b5e57482d70d390e3e56a838f006603422b4c0970491146e57185691746146a493c5e90bda072a0dec1c1037a2bca492c58d09e90256570850f176214ca020c1e1046a019c018c041008600c404a49239d163c0474f88c710a92486682848f1a6234cc0e1891f9a2a0af248dcadb015209ac1f2cadb07ca095a1c3c38715b923f62ad891a88eb074423a42559d363a7425b8e7f0b39029656d8269014a09521cfc8fd073d204e4098ae0923b204457048ab91562b8248ac7f90b9117c656d8269015209522eacadb0baa17c448a8ad492371f4c111491987860f14461478f95ae25ac3c7434f95be0d3458c834e922f135c10d491584d209522e2ca7f043117062e285c11aee35e46b78d63169d244621584a890072b8c53a84188c1324dc44b89308bff118c539885e85a70b4c30442bf85a617fa153c2a7057d1c7604f8d368c13200c30442c990063bca163c2c70e3a0b247144905858e389246dc2c71c450b4675882d0918702e446145db8156176c56b45f5815617d456b463d84d218f410048b9819e22e23d1c0c90f450fa61f48ae48faf1f5c57148a384d202a40bf84749037253446d47b989d2206a2dccadb0f9616e222bc0cf08ad150e2a08ad50a861ee23aac8250ea91d063a08ae88fd31fa4574466f8bae1f0432582b68c4b229c312462d8e1a163c316416982d219ba44ac2f315cd127e57284e9093d0b861708ae286132b541c183088493003412445eb914617aa42ccf091e1610c442c485b90b62b6a296c52d15bd1ae635c8adc80032254000448f85aa123a481cad700ea040a27fca9709fd23b64b58ad691d729e427e48e9953613f2473c3c3078a071a472cae9085612aa46dc59911b5238e2a2852491bb29cc57448db8ff62a2446548d78c4e14321f5c3eb15c1234e3fd8adc91932ba44478a970e81231e75782d08dcf156c37348b991722b8a462cae1111e2a6c28848c38176071a460c88f15d122fe05480dc91772b5405480d6917319043428568916f04f409486f0916b0a1427c48b384d2081205bc0b90a4102ae05580b715a922c656b8103161e04122a3c5470bfd22be70b8e1e915b0aec16283fd038634521afc35f15c212dc56f4031806200fc10248099d360efe4048eab077d01265018f0a8087010c0248204808301040228204914b11ec5724413803e007400b823508250d7e749835f1d29044e00f801d195632a408f811315aa1f7456b488988aa1912442ce8b0e3f1c7c1684881894a2b722d0ce3f16b63902167c5a1059d101e417840690cf259c2ad886c90cb2b5c4b384ea90c7069458681a290c316a4570482b8e0e16c435740d981b22b5217bc2f710562b7240acd6b1b011d3605c862886832b5463f88148487090c1a08af288270b8c3a64235846a104a339c31b099212d203ec41500fa1072053cad507062b54053867290bf2ba427481d70961217644f88a303950436086810f04c20b8a42dc25b1642094a1dcc3b915ad216621b8af2813309ac0cf4097812e02640e348579d3e) (ReplayFast.packedGroup 6 0x2b360f682f8959725240e54ac983de0be2111c5590f8a088a3f9c7f3101d2b1e1798adc89571c14365873888df118c53984aa85972b9454b846e85730ae41654a8f95ca1a7c5474ac58b1a108a561c7c109d525464a881f0958332ac4948ca88def1bd437b8af480df2b544a6854100dd1c665d38718957b1a745b483a695632da425545b98f6a16e2557c0f105792ab671b8aab9c9a274a554ce7d0b392a8e17682a49113349c694873d038a325424580050ab625ac2d485d70f9622221d3c31b074d1f3e56d816b0f9d2a86019838501a52a7626480690409048e655812319512a562ff84228f1f2b5c2ad87d30f1d0a460b5829094f7385453d44cd81b603542d3806b09992a3e5728aa51022251a522cd4d1aaa125c5224a8b902e0362543ce8d1d3d2a063a581270d71072669381c91a5129ee24c84a5145129b62fc8a6c94ef0c444564537926e26545bf85368a6b23dc29a4a7180f20d5a1dec5dd077928ae5158d269317262c786417182e2282a4e5cf09107a3c2a0c3cd27030e34a22b4c011002615a22e3cadb03be17c2163c5c7058d092e12582c684bb171c12e437f84960972160c37f05810ae61bf82b88ba3272c2e84a2d939639da4e9c9cb1ce9027e04f89d2856b367415a49cd9a662732242c48515b90aa61548ada91db24dc228894f129a0de456a809d11d924464888ae8888709ec2214a0b83a628b24fbca0b15bd22364fb8ade8b7722342dd49a383d6268a4dcc9b915d119e6417867892af1af44ab43d988d22b7423583d9074122e607288b88bab17b42ea47a381861e8a451c1d1114527264e48ade85f70bec56a45098a122b92337c66f15ad1626016810b037e00e402644958b121252537c31b132d29b649b876e8fcf2b5c40b87e68ddf1efc3774a6b899207fa2a5c54b0d55295602e8576823f32ac6548a55023d1b1618d83830d891ece56a894d00de150438546b79d3e39f4745406180c205f2038c5b10d6d016603880588c433d14310422f8f761ecc1e4403f844e00fc117499d9b02160a38fce8d0e3d090e121899c8c433a3474f88c705a618841df8e9b14d339f47434a6786d624f222bcad701c6115a037c06f15a927c6320856492ff2b6c133897e84b72b6c13381df04b51a8e4f886a294c7174c74585471d3e231c530cef915ca2b8c773840b13f51b4630686d094bf0bac40d4a5787fa125a2c4c50507f616220d1cadb03d613e20d0c1a3160e0682490c9211399275e72589d68487295c6c04125824a090a52ec1c70ea21ffa52dc30110cd18b62d6862c94b329e45744a57897a358a40ec81d092929560028928834b06940a0841894a72b944f488070ac9293e14c80fc910f0b24780426384c6097a40ec4d30b111c7671f8e41110e1c722d0c9d70b422072138cadb015209c2524ce331451049665581251951291e3a7825e948b0fec6c04a43805a069251ec809048928e66cd82b494673c244ae8f0a946334c44e64a2d82661ffa515c48b1a5128a672489d6813300cc04c4a2784e61902512c1e303ca071a510c0350066145a242c94d090908a65a2822890af39342e989cb0a8e39d43068e8b10ad080e1018b2d0409287e1fe8d568dcf1f2c37344d387fa12b21e8c4d307a1286e7108e32942739244eb8e70941729cc4ec43bb8c820eea502cd271a5207140fc818690af215c2be49ff9d0e2022153cd97054d27f61fe8d571ad5016602c8520898309e426044af895e12524fdc60d10aa1b46368857c8523099c0ef8290890b0c0424249f98a8a132a4fbc7fb14e61d6a189cf09137a3c2a070c9270396155c070431186260c4204dc09b04d2139a154c927055127d60e589f38b5e18b2154c7cb09462e6415449f196fe0f7a1c4c38915e5166e2c8859a93df23dc29640ff81fe2b5a120cd77048235e2129c28b016a094a28fc6990a3d1f7e3fd846c8e332b8447b87de877b1c641de49e3951e2bd2492c2f915c90ef62d8892485230a441de49e18506097a2ddc7f30b7527262cc89c893bf25343fd851693bb2b6c0e887d4927b223c49e49db9a0a02aa4ecc7fb084526be57180cf01ca1a143eb46f9909a06b20c3c6f90e0207c20b6c18702d91c460998710935b1fcc31244f395ae1f2c3cc445788aa115c2a78b8109e526ae099852292a304a409e86ea8d3b2ba418d869c890b1ae42a2848489ef13dc0f848ad90de2ddc43948839ce63a1a38ec88303e116d62da83d08c4326bc3104245935e0b241228950815726ac05588ac8afb26bc2be459b935a166a2e8c9ad0ba10f764d683dc806f02ac01b4505815626ac2824491815626ac24842cd81560b32257c0ab135612ba162c0ab13560b1215dc0ab057503c605580f087fb26ac1fe43e3935602ac1f145bf935616fa005c9ab0016352c6af42a3935a26ac055871d05450dfe4d7837e87a326bc1e849d7935a397a4e9c9ab1a9127364d58d46939726b473049c9929a1a5a27bc8070cce2ddc43743f387e613da415c477105511be4088564862311bc188835289672ba42598b4d0955271e55380949383175c22a862a937f2b9434a89eb0a111b2e3ab86ca8f332b5c2eb896b0d421e62319c7510c6526f64ae81f90f5926ee539806915bd200e34188028a93152435545838b060a9a4dcc4fd177224e24dbcad712ce20624dac7fb132926ce574889711d5)))) (q (q (ReplayFast.packedGroup 6 0x2b5a0b0c16102b223a22aac1cb0aaa1a2a59ec09f1a0a05ea18acadd10fe0c52195cadf15c2224c1954b2f870a2cba177c2ef15bd01460288ae88d1b004c34641ad95be25340d64acf959e2b8a536c89114d924761cc8451123a0cf2162c3c11679090e1628242897f033c25f44ab81ee12aa57ccaf915ad2d5e574831b095110f64af843c948b25ec522480f92f6203a471c8e315b9035606a8ad4960b2c1456b49338d7a24ca2dcc5b915b50a061c9828095432a8456a4071912201c2564cac915d12af655e8ae89237246c571412182422b8a566cacd15d127be4f78ade85830b0456d477f8efe2b7a57ecafd15bd2cde1828ae696470bcc57349b5936a2b7a3ffc3cb03da1ffa1e9cae907a612a2285cae90a162ed427d4225844a2ba2191c32316ad2c5e58b8ade91d323a456b49859136261252ac1d514a90ef644883bc93e722444f9421f843e3a4a200c0c301962ba454b840094f7006c00b81c494cb008400e81c48c5f00cc3174911806a034a347c46314ea26ec411466b8cf2072c347857e8a6f14dc56f45858b0a19aa340c6810a35198e571897914ea198a276cae5143a2d241da84ed1221256e53d8adc89ff25e427f48fb89da13a45918a648e6b081c26e403180622b7a028c7350f722ee428340318992075c56f8069068e0d2c028807f00611cae03c835a814323ec4ad80a0883f1a3c340872a88372b9420f8b370835245e233891696c704e45b14b6b90fa14aa21ec45112d610f41bc4b3d89d22bfa10fce9506be087a267cad708aa07c42d484ce88bf2b5c2aa85ed08bd26860608b3d0d3626843ca4b69828207fa5b3c75109c103b656a80a9061209a43a780ed04bd2d9649488e8831b063c0c680d296c7011c3f24b61810201b420d4b5f96e6144a38dc71b15d12d760ec870f08891f8627581110c89026623480988e371c6c5dc87e096b7189c5744b598e1e29d4286489794e6225a5abc05f03dd2d56570895f152e2044450873080cf019c1014b539e223c0442a88c716a329a47504b4f88c613242854b4d82ee1afc56d4a5b904e296a483c1df0992014247fc8ff120e2bd2407c7f1101d1b1605486c4969725e45714b4995ca28744a3424384860a9a578caf103c12d1e2ae886880cb019406c4b4588d606925a1c05f01b12cfe53a8b3e96831c3c0e586270d061caa59fc8a1103d109e56d8677084d034656a8277005a0342177c2b105dd2cf634d872a9677209c304475d9aaa1fb46b8875c951f2b9450e8a8e929f16644a688ca870f253c1c34243822e0b5468e8a311aae0f8c12183fc912f2ba455f889709f52ce60598060966b1c3427a4595929a1652599c7110c511f063e08360834b06fc01681a4966305540ac852c965f253c1c1813a965b2b9c23d83c109a92cae2c085ba8d1b114c11a868c91c721f447148ef92d616a44774a4f95ae01dc5274b2995ae32543d582cc8b3738542cd489987ce16d415c466b8b4a13d21c8cadf113219aa1c5c38b07212916406865892db2ba454b896c84b32b6c0ee8258938f2b8440889c686b30c6c49c421986b208622c1c88f15c10e3e56a806904ee0e3a1fec11705aa347451882bd07fa29146a6849107f6160a593c8130829025e5748a730c4e13ea02cc1c7144a025c02c4b2580f2041a591c97915c92c8603b8226963f2b5413b8aa0853b0f742e94009853a0022346c0730d192c762718816963705bc58cc63503712c5e4458a7d11ea26d23f9c97b0fe52c5653c83de8d4f1a9c56e4b1382a2251a588c5d718fd2c0e574870f14f22c0a018c23500620782474c4cf171210ca38dcae90e3623a2425cae5029e212a173c29905cd23ae574870f11d52c3e44586b28433086457a49f585be27d2583c299160d05a60f18168961b070c5184b0b821e0eaa584cf19091901260248f0883cb079425040db80c6036a018c0630061289e03f823493cb27944f38a26960f13a40a78226902b355440a82a6960b1f1c137450f9026143a4c2c9850ea92c0e27e8bbb09f50ad66c082b4955b236c55644ab819e1a14255406f95aa178403740d580660e1406a49b395d22afc4d9447d88fa2b9a580cad518fe15aa4cccbb11331234e72685d090c7129470b41bb8376218a28bc8d30a2d166e71584a50b350df61be839706f1219656e894d0a820e823fac2f315cd06b63fa81ac8dff0bac37f82b08feb1fd42e440a58e9e0292396c72d10c91dfe4a6877e85832ad43db8502855b0b0415645118a222e9c1ff48c383b21c3c25444bf860212fa1e6c3cf079a230a2d6c5ad09d52bfe0eb86728d6b25ac35a4afd951227ba3f1c81112d61f8a57dc81709992be63e586bb0cee249c48a49338ab224ca461cadb118626424f7c59713dd1d6e23982330a5904ee3ad813b07dd115e067845687eb17cc1fa42d19d360b4248dca0f13ca1462144cadb051225fa10acadb02ee246a105c21504152bde4828e3695e300b42b74aef9d3a0b42576c1d7079e10ac1768a5483df07bc2bb44bf8aa621ba140c281097d1ace47b86b295d70c0436a85530e952b6656d81770b8d2b4e1d481ca8e5719dc39548218cc220840e543a7952e13b41d34ad1925a324a2cac59511ee232a388c1730e21298e1ee89d314c52b3e0e586610d06106212dcadb02ee2644592825a959720444af83a91595088e33b82230395) (q (ReplayFast.packedGroup 6 0x258452a482f860a2b9a2f5c5eb157e2b9c4fc8ada8bd7248408b8c7d0c322b9c4fc893110622b6c563882f12ea0dac2f58ae0926318144f2861d1262258c57049f9924203c44968c9293cb2284570493b821224ea4edc2f315b925d656d836b084d254e0bb83e491df1d7451c408988522bcc22c8089034103fe47b88ee80772b5c01d8b4701fd252631b82a48083005c00f8040923f276c256449d878e13c424e82249007200c57147358e6a087a2e6c811143a25222b1cb751d250f2e57088110ac505a61e581688b97172c2e689b11c6d206640c8ad691c7238c57348fd943a23f215ec117057919164b5864489571ed42cc8a8909551e0e3c18adc91c70c141838a24807700ec1cc80fe8f070c044fc878290af236c2e78e3707ba215a3fbcae30fee27a406342a792a60a9a265c8e310fa151426545ad81e2247a20fcd1d1461032e56b89270b5a072a063cb7d15c5030606080c701961c8c20f496194e6258456f813305b925b64bc896c8f5f2b7c1f783870f5d25ce02f85208f7329d43dc8ae5167e2b82419cad7021a22c23ebcad50fc2035a212c06b08490a0e141828d15e51f3e2968ac687130de41be8388868b25ac1a289f489231f3c68a84908eef35bc6c2472d9402281c57a46519c561294524426f95ae1f4c137462b81762b8228ecd271a521bf43818af48283050457144af9a9a0fec257440195ba385446d840089db1664315424f88aa093a200cee71c56129471b85cf14c50ed623189bb068d06de0db865113c905060a08845177214721b8c55112e9094656b89630f961f8c396855b106620c42d78af90642072a05dc25115ba02a456a80bb0bea02d456b87cb08ae089c279896b0ab603d417b833484a30bcc573424f8f6a2dca126c13110e5089e17f8ae682cb07c436585ab0ea502ee05d80a915a902ee05d816515c6089c12682f315cd093656e80b9016a2b5c4b583570b5e09320b2cae316ee118c572881113d61a5450e8aa3076a1dda05dc0bb044e02e405a8ad712d60d5c2d78165049a2b8a0b2cadd05e62b9a05dcb7715c609441278ae513d620440b28ae9017602e4573869506e213b2126cae705ee18a44ab81f70396189c1aa8400844f2ba42748b77049e093405d80b5080e25cc56b814d12d629c4113416595c62b944f580e5019e2a5c4bc83e90596059457384090fad2a8e572869516911cfe25b873e8cdb2ba427483d2880f2a8c5744149829219b20a9c1cb080e054a284c6e50dbe14224efc9df15b92df628c8b8d0a392dee2158917878e2ba44b68abf1142245a354c6a915ad2dde5738919016a2b945738ad705ee0bfc3f14a639c9a298a5bac8ff1d292dce2c982fa96c711f422c4b538b2607c221ac8a90d2110be4088a9f14321592086c10d085e10d440b495192aa2542558cad70f9617cc396463989e22a5c31c8ae89553072c2c089328ef334a46938d771af209043bc848a89972e8c26542b782ae0adc09f81f0922f18fc57241b390d206cc43843938726245a369c6550cb61b4a4d0cad712d62c12492ca1d124a2b9a49ec74f0be124e62cb85388eef2ba4278856d03d51dd656b855b12d61f4c2d984328683072c40583408a23144457046c589ba000c10f4257850a1f1412b440988d611f422c40ed82ee17d407685ed15ae178456a826b09c215d40f4862881db102457087970f421b14076877515aa09ac0fa85e915ae15d431447758c7a2b8a076c6c515aa09ac2048ae901da2b9457087970bea1e840bb809b014e190c38881d115ae0b7457185e90c52189c3bb850a8d8b175c4968ad68c7b2ac4574440981da2b940f584e90ce51006405865886b311ac20440ed95c22d4c0768ae906b203b45748b530be62b5c4d143598d8a0bdc3f18ad71345054e42e880e81db2b8c200815316a62b843cb87a101da054c5a985f315ae268a076c77512f22a5c0bb86c506b20c1418386b50d5a03b456b440182a62d4c2eb8ad71345054e5708a9716a61e5c2fa87a115c624f44bc89390802142c28382f302a60e0c56e863d143a26845544b5395aa175c56b892c920f01a4483489b95d2226c04b4b2d95d2223c04b4aa98bba17842c0847706aa2aa2558c62714ea142a554c80b0f452a0e1c1806494fb1e44596463d84d6118c53a89bb125618f445d876916c60d1a339c3c10ce5291e5d18524809b099c5234023837e00e4085802d004601321bdc39706f60de24bac87d06150d261e782ec8117022c1a4474990fa1d2228bcadd126e145a462c2ff15cd21d64b583a48f5f14bc2e4806b01a50c264ba8308845701e42d9822a85170a2c56e82f315cd15f67388e8d0bee151c3068b530af908a611482268cf32aa474e428b9066257c5738a1d0cf223143d7828a8cf32b5c2ab887485172b6c573828b039a19e456a48c5943a257c57388331022046c17f886890eb204417f8868908715641f647af8bf6231426d8abf114217ec3d788331022257c4218115143a21d2462c0c3016219da38ccae10b5623dc54d888f0e3223124f3cae9156211823ddca7d13ce146a28ac94d150628443dd851496e32b9c23d83c108b10c862ad8a1d06412cee4b38b3a80a313a4028406595aa0b8c03281e096bf2b745af8526954f074413485bc89e313c45728aa715c12dbe56f80cd01ca0bac447852e96db03d407287ab1582) (ReplayFast.packedGroup 6 0x25c64d88e32926b05dc133825e913b2b7c44e8ac48adf341424744178d7625c2208c62915cd0a863148ae6810b2b541c18410804b18d40f080250add020e0428082822f045c51889cd126a0af2040c2a10d8901b6040806d082d034e56b80d301ba175c32783f295030bcc573452f93d6190417585970a5d263e039898e8d8b0efc3628e9a8fcb0d2c3b487e48513070c518416b82d60a2229acae10b5214d2297cadf151214ba37fc637160d1bde47a86f70dfd07360f681cc850f1284314426192a21fb2041c26101062c2a116c287047a01d41164a7b89d2075c25a4a7195c225ac04a440795ce0c1c182897915d20f1c5128711080d1d664af875894db11ec58d4a639ac60fec6b582b494c313c427484be949b2cac0e540f181e228c44e68935155d292636d8d1d139a291e6828aae948b266456f4a2d9a0a123a4ccc7fb151226644e4477d8b7e1df2125c49712a217043f6824a82ab055456f49d39c9e274a50ace4f1459174672785d0920b393451645cb920a172a500c9051c71236e46d85ca93f3236c71c496d967a35624a9cb3d1ab5002e59e800a813f027c6ac4951813e356a24bc09f001502ae0558496895b02ac256448f8156355a08bc117091d0b5608b82d481e303c4247494985e62b9a2ddc0130b7519d64a48ae8868319d41a04555924e1552346c0170d1923ae4138a6c8d37261c34d47df8fbe2b7a13cc97d04f105ce0b988ea89ff13fc5744041803a010244dc96d15d1225e44b8ae8876b29cc1da4851950a21421c9c0c9113509f613e839292870bcc5734295852a2b923ddc7bb15c512fe5ac8ae8815f033425f4061815e01821f9c3f315ad14e62d58538889b113456a40c193060302217c42f15c905260e98148926720945224707905224ca038c70700e10f2e03c83ca905b153c35443f582ae254205fc827126e02fc1fa43e395ae32543d583e2901f20b444f880e8edf209c3b74873962232521d1c3a315c1208e1d981ca8efb17043be47a384d6254a125ca3904951df6477824a8eef358c1fd85c28db703c416a45e19ac60fec3bb459b8b662a944a1403795ae32543d5803687b3223c57043218d761f2c19043ad84d62a821cac59b15b90a7e1d68ae080c30c74030403b95ae0a6401d40b795aa0a7c1ca80d680e72b9c570881100e62b542ee85e10bae2b5c17b82f3060e2b741ec8a4d016e1b6c3be81cb0f462b8a3bec1f707011b6e0398ad515ce0bcc56e83d90bba178418380b7149a175c56b85f515be26144a681cb0db51a6e34d82948db70c1418381f7038e0bcc56e817d15c601ac4fb40b786360bb456f81f7016d0f66570807315aa17845718ae70bba175c56b82f707b22b7c18d86db06aa07dc1c046db85ee0f6456f82f315ba203c0e581f7070115de1a98af5142a21ca1ffc6890ef9093612686da80e72b8c570881115ce15dc0398629079e28740b981330d121ffc589852282ab2b8444781f105d62dbc0aa83fe8fe701a426481e3104515de1938ae100260034573805d144a15dc4188ad687b3223c3f98a66834301a4411407b80f60f640d047838602291c3c142558b3e0952111ca1d044527965398ae2816f26140e54073952e2b8202dc05b00e60c740f480b68b732b6c33b85b8836f06dc1e447df95121f7a4ecc7fb158d275e574888f153608923aac5f3157e2cea220c44115d1140e2818b8b085919e6734859f0cf1198e5718a7512f2198c0f88ba3117116ee56a82c3168506a64bd85bb03521d52126c24d10d11d664138aea8a73165c3ac88f70a71194e6938d2914f61c0418941a79e123c2c504804915ae23a427581a704e62bd432987bc8b43168451449ab830204ea4bacadd10fa2a024b0c2df0b291b464558ae8896b13241e084b48b2328a44eb89b10b21091677d8e8b0bee3a842a388c7048a21541df86d11d361dac26e439d871625341ce8ad492632a5c5ac466785ee0bfc179866715b9248618e832711ba2b7a201c40315c1199e180830b143a154c333468195ce05bc5b84381860a2ce4314427993d61a0210dc4d704f20e0410d48eb879e26aa42fc277088914f61818ae8847301a411c444d8a7a1132418c2f705fe1f8a334cae30d0619a2417c4f1152e0f4a3a3c2f315cd1966574888f11d5184678c8ae715d2075c7a282f914c117ae57481d70cda0f045734441878219b20e6c4e9088103be6828921022e31f4077861d0c3207342f582f315cd17ae56e8ae715c22ba435a8ae503ae2af442f82f915c62b7c231832913b1110e034827b821600b406e41cd85fe2b9a077c0ef1242045c63e827b15c2223c56f8383115617ac0788c93013a2b9c1bc80fb039903be13d8ae1111e2b7c45488a7115617ac490811718fa03c46498ae700d20e0c04e837901de110c56e8aa903ee295431446058e9e128213dc921022e31f40bd882f15ce196468a8d1d1462085469380f11926045c63e809d0c0a184430e861904f61ed43e58ae115c61a441c180690c8a16a45158109046e0374014818f08a60822322c55b0c891a464fb8ac68cb303c4649829901e2324c08b8c7d060e181430e861904f6114c17b82f315ba1a4457189810cb2202c570469195c60bdc3a382f315ba255c1b582ff060e27dc034883115c21a4435a8aa90c4e2b940fb814f058a18a411284f115362c82418c68f038e))) (q (ReplayFast.packedGroup 6 0x46e56b8c95160239f450f84a714720b1c08d8ad50f5631fc08b8e6715ca204425b84a51d4e1fec54480e501ea05547a282f31c2a0efa08dc4b715ca19042008f4512f2287416541198ee224e2073cad514de0c8c0738b430c5100ee5708115026224dc5448ad5111600ec0988ae5022a2a243fd893711161acc32080010cd22c4c08c8ad680770f7c5728a890ff624dc44586b30c820004183816f12be222c40888270cd2048445c8b130f220f1c5b1830506e60dbc31c83cb007504565708ad5060e045456f831b02622b94408855b15ae265c0738a1d105e1b7c4a340e795aa02741c183cf085616ec073824882332b5419182ff15ca0bd43868a1d15950456570842f0236045408c84da885f156c56b8adf15aa0c8c0988ae5113e1c2c17acae510220c1c5bd882f143a1b7c4a3414b8f222dc2098cae105ea1fec4a186810f220bdc098814b1512126c17a87fb15ce11ec4a186810f220f0417b813102962a2420384e905560ccc4258afd085d126e20c81810d060bac0948a4d0236045408c84da885f204c3d6868705d607c41808560826304c44d242f5885e2b7a0a5c14b05e910be0a582f58ce62b9a0a5cae707821a04233845d02de2b541c184df09ca156c56b809d102e036402f86290296148c0cb81990b4d04a62c788910a59049e24a8394807f00fc58c410795c2009c094812715ba041c4cc8ae282532b8456f8107804e0c6c083807315ce2b345648410820f009c0a7831b0dc61574573812708f60f040b78add07fe135418283070d12118c3c8867515c626bc20387f70f320a6408381b903221ffa093cae702de0bd2013c895085e009c2ee8ae515c62b840d48ad282232ba454b896e80df38cc59d4027804e2b84574870f085e2b944648ae2804f156c5708ae7085e2254572855d15ae2b8c4cc81a906360c1c01387b30e1602741c18323022a10f421584ed1186044459289c6804f1ed444a8ae715c62b5c2178ae5060e266418d81a91022253409386e3004e10bc44a8ae3111e04a452f4027804e0c8c2158a1d0935009e5718a89129a049c2cc87b500de009c44c86690d061b9432048999332072c0fa842b099212ca372c15f0e7119a6571897d0cd11996574897906aa24c2290ca57162114263da8b53138111562c88e70885f2b84572842f15c6115428444019e320bfc59184008a132b7c570842f15c61774371870d15ca2b9c40881f50f6a0c1c2158a1d09372b9436f86d9128e10b40f5882e85133474144445595d229d454b88a912f20892217cae115c610bc5748ae512f22a5c53a8225114e2b4a1f4c79b125d04a65728a97019e039434a83e8820f02cc18d87b50aba18a419180770a4201ac09482fb03e2199422a8106885f2b8c572842f12f62b4a217c89515c634140bd8ae515ce2b7c5708933093614247158ee71e3212942058ea71cfa39a477c842f0bae2c5407682f3192a363470a80f116ea2a3c42b442f95ca2b8c44a88991422283c24d8ae110221b8c2178ae716720f3c5b98ade885f2b5c3cc89e910ee09b421789010f4a0fcc46c86e514a52dd62a984dc96e70c6c1c04b3995c62264573816f15be2b8418d8409060a0c1c36f8b3891332b8c56f849b0dc62b8457288950fee1e6418d8ae711320f3c1c0489986362264572867915a5226626484b28a130bfc573449b95c62b9457089eb0a110efe77c8ae5081639f436d849712a217041bf85cf07ba174c2a3860d15c20aec24784a71472266c5558e8b1d3e231c42a8f011e22226424d8f0d1dfe3bb41df8e9b1d0e39c45148e331c3e2a3c4f84b6f9d2a215a127c0f5049d24ce44a8ae315c22b94569889f913e24ca5accd8d10ad2d1e3878ae8912b225456e49f19ac627c25a1c1330259215e130824b1472215a569c55915a52cfe05d825e93c71c3c55f8b3e836b06d44f146cf9e123c2c0248a090d9d2cf67348aaa967728a450a45e58bca2cea583cadf111e2c1a59dcabf13a50e6e03c89c6801313941cd8008861b2bdc1864b2b9c3e2caa589c55713e927c650f8b128e63287c52b42e995ca1cc44f8412982520ba259ccae51022251c31c4b2b940228c2276c94d09d915f6734857c85eb2b9c1e082f4824f04a409384ec96433d143f68a3908010f6e342851a85d3049c17443d187a23c641ed4b1b819e039407b86628f071e0c56e4b159e8a01cc7a143e195ae01d408483e09197209431244818902163446c88ca93a722844fb48198f9620622b7cd1519262b5463e87dd059a15ba1ddc3c107762b8a40ecd6307f620724c7c98f15b51b163628eec861b2aac18689d2902b0fec40a4b139ad62c461fd898c84ab09541df4b0b89ca137c57940db95aa042406d47c980d21f22583cb1515bd289670f89f889db1ed4276461b95d2289455e40b780d6186c05b48ed95c2253c29883f115aa11444af88ed15ae265c1f74ac5801e18dc096424f849e2b524fbc9410edd05565708a9702a912667108498934b049c289436d95320db233ccae115ce229c571893305e62b7212ac2550cf10eb61d68ad4822712b4269811314551fc650e89a4884311ec21046258fe218921facad70ab60fd440c4571929a27da2b7ca1f1a52349c56b8c930ae215ba440cf0914123c2a187c30f11012a8e46989710ba12a86682811680cf08dc0334a499a2a2922518caab13a6) (q (ReplayFast.packedGroup 6 0x19742dd407795761f4429d403f95ca2b7c2748afe805725ac19e402395ae165c2d4873902be23a200acb2315b900264b58870800f002400a8ae115d21c3c4648ae5029e223c1838a890532001c1e388e7093a275c03b8228800f0c1c182863305ee002400a8ae115d21c3c4648ae505e611ec0b78523000e00dc3da89df0c061b8c36c8360800f2b84004801515d21c3c4648007007e2b941838305029e0274228896b116201dc3384007800e204c570801500122ba438788c9007e2b941798add060a053c183809d00460d8c015831d0ce100ae52280d9005619c2011c2ff001200545708ae90e1e232457282f315ba0bdc438887d036611ec0b7852309aa0a6c44789d91512027425c8afd066a1a1c42584f109c626cc32c88ed06fa2aec55a80c50561001e570801500122ba438788c9007e05bc572847b09aa119c22e82f315ba148c17f830505ee008c14d888f13b22a2414c809d08361c542b9868709c629844d98659165e260c55d8ab5000e02b41cb837d0106040c06c806b067600ac296832b11f20cb41d583170629001e233888f037a10a42fe800704ea0abc158823f047a206c4ae84cd01e60862081cadd10ca258424240f3928a2882062c007085100fe0b78ae508f61354233845d05362c74086401595c2027414c8ac7002a0c1c1a483c1004e10ac03b81ef07822b9417f803f07d9005656383070532027457082ff002a00ec0f6862905da01dc0f783ed007f11444b5843d018a040a00ac2ff060a1a2417b8b23158e00244ec830702de2a2404e8ae115ca11ec0a784e914fa0aac199849f00fa204c01f828107c22bf401b801505320b8441e8871021211444b58902802b1a1c422813b06021ffc43882ed0739002604e8ae115be0024572802701e60054574849b13c622ac0d7899708a20fb2079c2f315b900561c1831b05fe10f41f6400995be0c1c004806111cd002657080091dce3c647a18ae905e6385456e8023060e05bc56f83d5053611ec2be8e7d1cd20a6404e822708b238ac17b830508ba119c25286250c66005418f82dd06e60da424d81f71d4e3bec0c88aa908ee0ecc35780790fce20cc07941919b1a0e0c04e8c7f003a0b54519857710ae3a4c74a832f06ba2a2a079c4e31095005656f816f0971002656f83c106460bcc56e814f0afa0a6434084110012005456281cd14de064407980e68a1f13c4287841a8afb2b845478adf029e0c1c182857d063a239c338457d95be15f41e283808afb2b7c0b784b8804705bc14c80228aef34140788117192a31fc29cc3b30b7112e6505838085032b84547831b14f50026140847b00120f0418d8323013a2b84340841107fe0c1422e8ac5159a12e40cb81991142179457d44ed95ba20a419a830109d912fe53f8a850aed04fe09f87170d71091631384be820f39a473881071d0e033412243e187c2277c3078538820f3a2c2fb85471cd23bec738857d16a23a1c4e588c706be28f201dc107007515861398789066914fe70f86511ce104b6309860f0f0500fe14c84e9029e05bc23d86ff0c6e01d403b803f025a20da0f6c1ed168514ce34d8aa887b72b8c32083db0601148e235845889ef03c42478aa918fd13b629f8512807300e45364125824a27c2086c29b02de11ec42584d508ce0432013c027006d09b6403887704d913960058776824f049c2ce44a38cee128a0aac4df11090126024888104e6055226fce1515ba38ac2528aac885f387c32844019e123c2c3b5843b023d0f862558484818f20ec42080c685c321fc43e858913790aee55b82e08503119c1404125931a049415d412f888e0092096c1c7085604bc096424f95aa175c072824e877f24144b88a14803b007c00e801715aa0274541430f9c562bdc20041159ad6123c08a8a1e8477388471985a0838335e411d8d768327008400f830e82530334067871c8033005c00c830e806f00dc0b78ae682032b7c1758128806f00ec5708ae9006e229c45483be806f156c01d8ae115ce126c17f8ad515ae02742ae829907c231fc16a8037161a38ac01d8ae115ce0c1c0808ea71e3239f47a18ae915ca3bec0a7847b14da039c4a18ee70dbe1b642ac8553003600844ed81c11c2a15fc5198735061e064c1e383c3097e137c5728a61149a10bc03e44df8c662a6c7348b5883272b5457389db15ca0a6c04e807d09aa138c233819503262bea24dcae912f224c2217c1f511cd04065738ae90e1e2afc44d89170f722b94425836f06ee11ec26a8ae70aba119c2ad8ad702020a6c08644019556218c59543cb8c4e275a1dfc6df0ab22d0201dc03b0cf62b9a17ac62713550b8649f8850837316942c38b3482ab3c2478580490f7a28243c44131918e3d144fd403b80762b741798ae6823316a4538411594ca047a073c47b02de06e201dcae70aa62b840988ad5022a00ec17f867f1b1a046401d830702622b9408a82ff01ce2b5c18d8ad5070610f40d488110ff62a242ab89f31626198456781f70d0609e43348a1105c20bac32085a902aa10ac2dd82f7125229c449c8a9f138a29da0aac82f0a65046e45c8301143a0bdc27b41199cce070c7158ea715ca31fc16a84971dce341408b89510b82046c0d488110ff62a242ab89f316261984567868304f219a448d8a110f760bac32085970b5211b441c8841115a28643c481190905) (ReplayFast.packedGroup 6 0x18cc6c683c115d22b841798add05ee18941e28629094a385471583c715be0f5453a850b156a2aec48b8ea71e323b9c77d83831cd2001c56b803f00a21a0c2bb892701150146570880503ea2ba456e86251c2a2b5c4b58e2b14ea3b9c77d851b083201440ba86e110da1d2436a883f107616a428488e90da616ea028cd8d094a2ba453a850b156a2aec78c8ad70aee022c2f683e8807f005457283c115d22b841798add05ee18941e28629000e2b5c4b58adf0706002443e8877007e1a0c34289270602133c2d48b650b7500fe5708adf15ca0f5400a83c115d20bcc56e82f70c4a0f0c1838633000e2b5c1e383c5122e18a4012800914ea142c2bb896b0366363402f82dd089e38540b78ea71e323d0c0a7847b0706146c20c8051052e29841a6806d007e175c2dd804704ee04ba012c00715ae156c5708adf15ca0f5400a83c115d20bcc56e82f70c4a0f0c18386330aee36342528e15000e2b5c71583c714ea142c55a8abb122e3a9c78c8ee71df639a40468ae115be2b941ea801507822ba41798add05ee18941e183070c6615dc5078d8d078a18a402f81f505ba113c70a816f000e2b5c4b583c714ea142c48b8ea71e323d0c0a7847b070621dc42380770a360144530822500da00fc54d85d70b7609dc2238024811b00243a5808b124e1e6c370857e81172b5c4b58f4319261b6c4d0808d19261b6c46688df0115023611288d511c2022e73e810280ef2b5c3418685124e03843c382b680a32aec55a831110fa2b843128ad712d638ac53a8ee7078e146c0288b89124e1e043cd87390afe08cc0ba833480a312945708ad712d62ad455d8efb15ca39a464986db134200fc1fc8e7d1e12215c74a8563119e2b0a01fcae113422aec55a887915be0b7456b896b15ca053c036803f040e1cb433780250b7500fe43b8ad712d61f2c15b40258d1a009200ac00715ae005401f805105fe1fec5708a8912d6204403b888f152e25e407f811b05ee0dc203bcae1102206a44b587fb13e62a240b78ae903da00ec0158b23081204845678307060a13b417686390231014617f803f15c20144447800715ae25ac57282f31c2a05bc00a847b0a461fec4f98a8905ee0c1c18289ad0c6601dc17b816f15ca11ec29182f3011901de04589f30aae01dc589408b8116204c20d87150ae61ccc3438a6109da189a045cad715c227cc3fd816f15ca11ec29189ad01163b9c78c8f431b1a1d54753888f0e1e25ac2528e2b1df612dc5448c930db603cc4d081b30d0a1dac34385011096066c2788e7d0aee1964298885715762ad41588e670f6222f439c408d8666204c24f8ae1111e1fec544868701e600dc2ca8484811717b449380778c4e200a028c00715ae0054572847b007e2ba4199849f102605bc57482f715c225ac23d85230ff62a2434482ab0cda1a1c29a8a45060200dc004403f85fe001c01f801515ae1ad4570403f95be00540038ad715c22b941ea803f15d229d417f82f7060e0c144b586250c6601dc3da8577006e01443418685124e041c0798abb0fa22a4c27e88df09d5014603b87b5006e2b8456f8ae507aa00fc57482f7002a0bfc3128307060a18cc2bb8ee702de11ec22c8f1914ea3d0c17981c3000e022c409841b0e2a39f427784e300a23a9c062850b0a362aec3c08a0d020d022e03b87b5006e2b8456f8ae507aa00fc57482f7002a0bfc3128307060a18cc2bb87b70f6229d40038ad7001221e40588ae515c200fc17b82ff00ee1ed401b800715ae25ac0d98ae90f6e1ec400a800910f20d4456f83d50c4a0c1c18286330aee36342528ee71c563c647a182f31c2a3bec7348c930db6260c49389a101e61dac045831f06e626e473e8ea7157602b2045c0770f6a00dc5728ae1007e0c1c182863302de11ec22c845d1dce0bdc17f8f1915d229d47a180150a462b7c1ea82f30386001c73e808b09de138c0288ea70189022e1038ae5029e11ec425807d01be283434382d9052e112c224808d011502c6285851b15761e043968106815b158c42b407795ca0c1c0b78adf015a2b94570803f060e0c143198ae905ee00543128adf07aa001c56b86830d0a15dc4938077020e00dc2ab8822815b02b450582dc815b2b94570803f060e0c14319800715ae0bfc4b58ee705ee05bc23d84591e322ba453a8f43002a148c56f83d505e6070c05680b11026106c38a8e7d09de138c0288ea7018a142c28d8a6115762ad45018a0d1412237c2b088e881632b8456b896b060a0c1c17b8ae515d229d456f83d5029e0e0c0b781b300120434570862515ae2b7c572814f070605bc4c18927024602c450580690586150c34541238c4e07d4338410d8a16106455d8ab5052e282c338806906220d3c161840f0e7201e447483430c16020c47f410795ca2b8401f8307060a18cc6c6800715ae0bfc4b58015094a3b9c17b8e2b02de11ec22c8f1915d229d47a182f31c2a2b7c1ea8efb1cd2070c64986db134203cc40987151cfa13bc27180511d4e03142858a61156a233446f8103834e2dba079cad712d6002418085a902c20d0a062c45d08ce048c3128ad712d6324c4c18927134203142d787cb09d503166b189831b1a18942528e2b1c2a39a436d86271a0a15dc27b8261049635ac51c85cf09be0f7408386511c3e04944ab8c7e80a3228455f8050815b001c2ad8ad68107))))) (q (q (q (ReplayFast.packedGroup 6 0xe544a686b51ce63bec74382d105a608f475388271e322b8c53987fb023216543de82da847b12dc77d8ae31e3208f216dcee704a502d656d80b5044207740ed862883672b9c1798ad503662ba419e8adf15ba0c6c38384c915c62b841748941104e257c08c81d7075e29ec49284b309e22b941e382da85d339a463e82d51a9a027c55082e91b1a1df473e8ae103662ba456f8add06362b8c75383151022075c53d83a7151e2d2434a833b09ba3c64590431583662ba456f8ae50cf62af216dc81105b6157a174c1b315be24b41748ad715d2077c264831b13ce2b9435a8ae085d30bcc56e42db85d20b6c42e41b383662b9a165c5d70f960c52124cc7d15aa092426941b385e60cf40d98ad515ba179457041b3867a2b8c56a81b315c208bc1798adc845f2b9450e8979137e0b2c4f484f3102202b438388cb06aa0dac29984770b0a07c418085530a8a21ac496896912b208bc19f8ab5081a0f2437d852a862b16a4323864486170fec6b18d4d18fa2b5440e89a704931cf4256811301ea122211fcd05095907be40481ee83672b7c16282f31cd231f416a8d4d013e2a841b48d8d0efa1d7451c82af07ba39f45708ea7067a2b8c6aa8d1515aa2b7426f8707119606dc78c83fb03661c4456f80610c5106ce56b8c930f1e156c3ee85d70f9625ac35a8d63059a1a8422b8d0506b63bec1a781130b5e00544d381cb1ce20e540608e870b3a06cc57782d3047d058e0b1875283671c840d984dd1d0e1d7c18a41ef83de3b9a11fc4dd0f7a09220f7ceed03de0d34185823e86d32b8419e8adf15aa24b456b855b0f9625ac1ad8079098e1c44314433d95ce0cf456f8adb15d2077c1e6869c847b231c1698809110e187c0cd8ee7057208f4185cf1108160c2a1aecb0b09690cf619e82f315cd0d3e5888d0501550cf619e8ae6869b07b430f840b1df50cf67738c7d05aa353404f8aa10eba363c51c8e6909be2b743be82af07ba2b6c5718d551a2a2b541a68941104e04641fd81d1069e2b5c649855b0fba17644b382cd051e088414289b702ae192c3de8f19067a1e3c570433d9ac635ac4c680151ce22b8456e89670bb2156c4138e6915be35344e9833d066a1ad42fe8ab315721cf477d8563103a179c5438395057e167c1688252869f2b6c496434d9dce31f416a8d4d013e2a843ae8d8f147239a426f8add0efa0abc1ee8adb15c62b7c6aa8ad51d4e0fec0e8834d02ee25fc1108285069e2b541a6878f15c10d3e6b18d6b131a00547388ae10bb62b5c35a896b067a115c77d86a10f7a3c64199434d95b6074427c43038c8e0bea079cae5101a03ca110cadb04ce0882079cae506062b9450e80f2867b02d456b86b515ca0b1219dc811143a0bdc05743339cfa06dc74381bd04e90cb65748a9b06590cbe4a987ec865b223c27e403f92d600fa195c1730571015603c8054849320244438248862f02ac4c6427384e607c218ac52105550c36482830d077d0c464698aa3061b129445742b782d6202444382b686173bec5728f111e263c24785876b1dfe10ec36242e182be0ab2098c5d30e42151c09842b79e220adc15c42d992d61d9c1d842498c3e0922164c4090d7108fe0cd823e856f12340af41cd9dda0732157ce2b0b9e218c46d4007800e2b8a13fc80b04fd0aae56e8e150a7d0a060bd895119261fb425380510f1e31fa13cc157066909d62a388c704a718344d4824983363c4411fc2b9047b12340b942299a3a273210dc5a31e1d081e164861483df0b2478141ed90aa18520e6c8551e0506f67468ea0836f3a2c2f741b39d163a820d8c5bf0b8506be24b85c08017002c2e041a78b7e17020cdcf430c4506467a183e682e73d0c2da416b9e8a188a0b0cf4507cd057e7a285b4827701ac27a408981122b9a097c3c7077504962978ade8247128c56d412191e21bda08dc3c107fd04662658adc821b206456b41078f922b7a081c57115bd03fe1298ada81e70db457240e1802216ea06fc00d0d19031e2818ada818b15bc56b40b182d62b6a055c051015502b634d8ae4811b119c10d408b84f22b8a041c1e302e501de061839280bf0c341874051822e123a01dc50f0839009e18e877a800f001c57340258e8a1d0c288402387ba179a00acadd1c2a10ba003c2ff000e2b5c2ad8015004a009c5708ae90e1e232457283c507860f1c544850b156a25bc5498a8d111e001c56b82f7060e0bcc3148add0ff618cc0288ae115ae27cc4d686770e1e25ac54487b1007617b449380c116821a0c3708023007d01461a980510e96283c0d8851880a31fec54482b1098a25ac158848315ea0d4c4a783ef0a52197c2dd403f8e921b5201dc7b10f81009e5708007004a00541e08ae5004e0f1c54489d91172204456b896b05ee0bcc01f886906162b7450c887d10f20c0417585970b521f7c474894b036e031a01bc87d07b5009617f8ae1000e2b5c4b5802515be00541798add007e00dc01d85570dc6175c57486650d4229d413c8666807f2b5c4b582f705e62b741b88811078e00ac18581b3143221e443b803f05e62b7417b830b10f22b5c1b88305060e0e0c1e383cf0d1210ac161824900f223a40288ad70cde020a028c4bf07b6195432385ba807f2ba43878a75152e198c28585a902c22ad44748311036e17143c4402585fe001c56b855b004a005457283c3060e) (q (ReplayFast.packedGroup 6 0x2b543da81bd15ba2b8405c835715c502e6572898f15ce1ad40bb80b915ad0d5e57382f5063629ea1a3c8cb0e0e105c1aa882b1551068e0de834715ca2b740d18ad70d6a2b821a3c4e904c62b740598ae707822bfc56a82f515c509d656b855b12d60b6c57188cb007e0cd407185450c9209d436186cd0d9215fc23f42db819a03d416d433d95be253458342f595be166415b4263837a2b845718add15aa02cc522826315ce1ad456b869d00c20f3c3144291943a20444df8695078e20bc5a4426395aa2b740598ae315c2291455e8ae484930a0c1318af2837b0bfc573416994d206f2098ce7d036d02d6101834b144e0d1a059c0b315ba2b8c56a8ae7118a0f04015816908f605bc17b83070822148c17681f514f613a417c8adf0cfa1fec4a6886515ba2b7c3fd83d905e902ce0598ae515ba02d435a8ae0816b0bfc57340b39e322b9c5718ae508163be470a8add18fa0b546a68249013e2b5456b80b515be399c18382ff060a38ac0158d05094a0a4408b8d8d0eba0dfc51c85cf09be0f7419e83cf08560d240598ee702fa01ac15b8ae11cfa12dc0988ea706de293c2ae8834867b0c141838adf129a1fec0a4862905da02cc0be846f00d6108c2368bb115c10ade56f83d9020502d656b8ae7063602d434e83cf070102d657380b515ba2b8c56a8ae1045e0bfc57340b984ce02ec27040b598fa0b546a682491c2a363c1bf8adb04ce2b8c04f8ad515ce096c4c88ad719261f7468281170eba28e446d83571c3e280455180b515be399c59580b9067a0d641b481c106b6269c4ad8e71056e0ddc753436995b62b9c1e6899101720cf41ac8ef915ca363c63e82d51a9a027c68281170eba28e470a825b19262b5456b87dd06ae02d47338b2b15ba09241bf88db1c3e2804551828f050a3c645718ee715c2102c56f85db096e115c175836915be0dd4445846f13690da67538e7d02610cf6113833d00550d665728adb04ce2b8c05a8ad515ba2b7c1ec8a73129a1fec4468ae7079a096c4c885db02ee0a3c1b48979050a2b9c1ac85190c82115c57043698056277215bc2b7096e2b8205acae715b6099c1e6869d016a0bfc57340b5816a27721adc73d09210d5e6a6834e867f2b5c4b186a0867b05a420842b795ca102c77c8f19150e0adc73e8e86856f231c2f382d30c1a0ada0d6c1ad15bd0c56228839904990c2e4fc8a308073005c01c427f95c225ac453827e84eb15445b54249813e06ba0d9c5a9077102860db827506661cfc390402b95c600ac57080a115ce2a3c57481d705f21c441938628814300ac57481d701422b9c17c8711064e18a2050c0a115ba129463e82d51a9a027c550875d035e385412e8e2b0b9e3554531899b11a6358c6b5802b03662b8425b8d151a0a0af45728ae70d6a03fc56b8c95002a24b41868d8d0bce0c2c1ca8e73150e39f474382d105a6092475383730c21092625b8f190c4103fe1fd8d4d131a26746c68ad1049102861798ae6805706cc56a80ff15ce00ac3e280a115ba1c1c570888f077a0cfc1ab8ae314e6232c313867715520edc060869915760a4c1628add067a29cc447894d0df21bec18a435795aa03fc01580a115ba2b840d983bd0e0e025c5714351856a0fea19fc70715ca03cc299433d956a1452050c2f315cd025e53983ca80572b9c56a81b301fe028456b85d70f9600ac1ec809715ba1c1c4a68ae108ae25ac35a835715ca16bc1628ae314e6232c37c80c10395025e1798ae6805703fc0508ad70f962b542eb855b03660cfc56e870715c2223c354896b0c9619341ab85af15c629cc19e80970c4e2ad4286835111c2285c015433f85e62b9a050c0ff01422b54571833f15ba0cf4570433f85e62b9a19ec7230e4a0ba64658aa881432b540d980ff01420f1c17483d9149628d45718983130223ec57f833d05e62b9a19ecadd129a1fec44e8aa885d302845738ad5036603fc4968d8d15c6260c4c0847705d20bcc57342e995ba2aa42c68ae10bca10d464a8e7d05d1028656a81b301fe02845718ae114e62b9c1ec833f058a0cf456e8707129a1fec44e8a4d01821be417b8118867f2b5407f8ae715c62b8411782f315b90cf61798ae6814331f416a8d4d013e2a843ae81af1aaa298c16382af1ac635ac1fd8f1915ce2b540d980ff1c5634545718a73112e3a9c57084b7111e142c2868ab501420bcc57340a195ba385425287fb133634144698595125a0af46c6898d002a0c342f38e7d05d21c8464a88c705a607bc7438e73072a20746938d29030e1c0c37e80a106a10c565398add0e0e25343fd85c9113a0ac45268a0f01820e842a286f885d306cc25b8e2b1a9a31f45508d5505aa027c3ae8a631ac635ac1fd898d15ee06bc16382af0622174c7538f191a2a0ba41798ae685d30054682830d057a1c8418588c7072a0b4c44181ee847708ec73840ff81fe2b9a16dcad703e2133c2d485db116a0d6a11fc74715ba253417b811881ff2b6c0bb826707ca03fc388874c81ff2b6c0bb81d101fe0bcc56e8ad715ca1ad4570423d8d2a25da0d6c2eb035902d657080b515ae0b6c1628ad503662b8473e80b515ae1e3c6c78c7d1a9a324c6b187dd047e0fec4d384b71c560b5404f8aa10eba28e46aa8d6b133a2bdc3be82af0622174c7108e330b420c3439082f304790b6e57282f70fc508f644784b715ba) (ReplayFast.packedGroup 6 0x212122cad712d61f2c2ad84eb0b5e2ba4465867702ae0c0419a88750a92237c470824487c72b5c327810c87c31d1c56e43dd82ee2b9a1edcae701521e8a128cad70be609421e6c73d04b109ce3c48272879723dc3d741b395ae01240d987bc877f01ac30b822e8777399c5558adf0502284c5708191096e1c7a1dbc5b315361ca21d9cad7192a1eac28243af82be0eae17a82fb08163bec3b043a7822a0a9a062cc951a0a0312089cd15155e247c5b68112822b045439e89fc87432ba426481df13cd0e7607b80e5019e1f4c18641b990ba06e40a94399951224dc3fd8b0e84b31d7c35181868323151c0c8417f95ce05fc00380a904b217c40ed8628822b324c078811515ad06464d481ed03210a867158af705410cae4638a130731064617a819106550e66743880905a6221c30f819b057205cc1cbc2fb1dce1d821c9c92305e90e06463837d93520bd2005c36d00150dd64b6800a86e3254c005436d9542254a1b4c28912a50d6e3988b1086231c840b484b706210d6656b896b07e90d5e4af85cc854338ac15082b310c61db2131ce2b1436098a16ccad70c8e06ca140c28112ca0b621a7c51d1226061a11dce2b04750b865448ae2810326a430f816b055a057c17a82fb1e161dac040876082c30bd40b082e086670bac37d812084c72cec4318262862f284c4318454862339a4509430d8d9607c43498752861702ac1a843039a9a0d3a079c0c3019203ca144ca490db60a2217dcf1316110646788819082c33c440b042f59e222c22174ce21140105ae78c816a83373c640cd42db9e32124a0dbc8d3036d0b662e881b685970f740db42b391a6174a150c5d10ba50a4646985e6850317442f3405180a2129a13aca1f094d098e2c88a1484b728a4739422f92222b520d1c22f0345094e1488ae4812f025c574424f85b22b8211fc3e315ae32543d5805081bf007c06f422f954228b2113c2c7055d088651c877d055d07be426818683d3349c69481c908c9079e57488a7130208920cbc747002902e65748a790e120cb2037ce1f00dd005657380b9002904c60f381e9054102e60ea81d30c5102ce574894d111e29cc3fd8b2d00561774240402b95d202e4283401595ce2b54015801501662ba456e85e515c1005600a8ae28073006c01c401595c200545478ad5016600ac570801515ba1c1c0de8adf0262065a0decae9077a025a0cbc71100c218a2098c01515aa1e3c57040a195d229cc4eb401595c200ac0598add15aa00540508ae507521c1c33240ff87521992050c0a115c2005456e8ad5148a1c44030862881432b84059802b002a2ba456a8add15ae175c3e583b3049e115c17f855b12d60ba406082f70669005656e80b300562b8400a8ad515d20bfc11740159c2a31f416a8d05022e25440d7826104ba35346aa8a6311b6358c6b583fb1cfa2b8475380b3014224b46c6898d1c3e280455182ff002a0c3478c8ee7036e151c07f80a10e22018431440ff95be399c25b8e710e423a1c46381ee8143385463e82d51a0a045c4a881af04c209746a68d5514c6236c6b18d6b1cfa2b84753802b01662b7456a8ad70566175c3e580ff08ae387c5008aa305fe1ad400a82cb1df60c3478c87bd1dce028208ccae9152e25e4539888f044902e65dc84fc81632b7c53984c2805702e4113802b016103160288d6a81732b5456e8ae315b602cc574822115ce05dc4bc8efb1e32031457089411dce363c70a8c7d05aa06f41138e2b094a209c4af819702322acc55c8a3b09f22b5c3c787dd0766156c31380b90bfa15043de8335089a341439e864d0c961e9408b82810566158c39687730b8a092c51c89f111ea173c4cd8e1f002a39a4469830b1ce204c40b482bf04a60b4473e8e86844302cc57480c515c22b5456e8ae3128229d456d8ae702ee06f4113882712be232c0cb811915662ae427c8ad70766156c05c85fd066a1a14335851b140e1e944db87c30dae0d4c43340b98172213c0ab41bd95b6176c2ec86c6832f2ba446588a113ee178c2ef87130c79031656e84f915ae2b840628ae50d6a0bfc57340c595ce088456a8add01662b8c27c8ae1044e3c643c78d6315ae1ad477d84a51c561f7464981bd1d4e3b9c6c78e1518fa0b542ed81971a2a2a84062832f049635ac51c85cf054e266c70f8015062238cc186823f0ed61cf41998e7304ea0e5211fcf1915d22b8c56a8ad70ab625ac75382db04b639a4447823f14bd096e5718ad515ae3b9c38e8a291ce20ccc3de84570d4a1f643e186ce832f2b9c56d81770faa11ec3a684d5032e195a0decadb15ba2b9c27c8ad7037a2b8435a8ae5123208820dec2ff15cd02e61318ad481672b9c56a80b304b61ed405c8add15c62b8417a8abb149628fc55a88cb05f606f456a8add01662b9c5708ae3148a0c6c53d41bd95ca14cc408858b037a153217dca45063601cc53d8ae485eb2b745718ad501662b84522869d15c22b8c17a8ae715ba2b540598a4506360be417d83cf15ba2b541c08a4485f72b9435a8ad685eb0bfc57342759a0a125212dc0b315ba096c13a8ae715aa2b8c58d82f515ca0c6c53d427595c22b5456e80b304b613e417d82f704e90bee17f8ae684c7164c181425b95ce096c56b8ae701662b7456a8ae315c22914220883115c906f620682fa834714843bc8d05062d02e613180b30346))) (q (ReplayFast.packedGroup 6 0x2c6c4bc85650382049417b80ae838329bc17b8314836b291463f865313e2341415e41939dce2b8c715830f0e42231c3b68a131d0e20240e6834d02d60ebc15c415383d6002c56f83230c520f3c0fb8a6f08a21a2417b8ae115c604bc5728253049a1a72097c31b14f5002e57382ff0015031e56d8abf1196109a005c1eb004e2b6c0058ad7018e001c570825115ca13a41e08adb0eaa0dcc12340c795be002c0138adb000e2b841288ae507aa07ac0138adb000e002c56b8ae104a22b941e084e915be2ac42d78ae3018e2afc2f540c7884e232c3448b5680172b845718e7d118a009c56d8007025e07ac56f888b15fa1fec29b88f3030e34545228c7f00160db455089370d2e01ac1c884b71cce06d43d58d8d1c561294413895f013a054c5728efb018e13a41e086bf0cee0bcc0e08d05119638543b582bd06fe09d40c98a39053a137c3908ee702fe3a1c509876d11c6090c4f884b105f232542d981fb06ca17cc0fe40c7804e07ac0978adf111624dc34b81b50e4e2b7c44589370d2e1cdc06341fd8ab61f5a0a9c35702a506e61e9827700d213240fe412f85fe257c0f58827004e2b6c12b835706762874408824515c60ea40dc86d50c821a542b3812f15fd095e18d8a7b15c909162fc8ae302a70ea40a9421191962b8a0dac2ff0369082e02f89b1155505fe15f817e83fb0b5c099820b010506d6570802715b607ac3df8211143a204441a86dd104e257c1d2887910f607f457182bb036a251a0fec02715b607ac10887bf0f9a287441a86dd104e257c40883a510f221ec571840705760f240fe421195c223145718ae5004e2b6c3e687bf03d60aec1228a89073208441e084e915fd08463fd888b104e257c58b899506a60bbc4788121142e283c108872d15d509165728adf078213a457f41ef9a2a2a8420f81ef18fd06063908180832738ac15785cf1472064c5028274843b0bcc573417f8c1a0b440bf401988aa00620fec1b50f29006654388c705a6006477341eb95ba0bcc573419d918e0666306817f935205ac0bf419185b60f4415c4181918e26a40bfc2f502be0ae2040c02715b6001c68a8d0519262abc5248d8d02fd006639088c71352020430f8e8702d6284c15680190252057c18982f482ff358c1d3416186ae19841a04081810226a4784834d02c102de56f82eb03e214b400282e3016d059e56f819d04b1059656b855b15c225ac0d585a908e6144209fc937114221243b7411584ca278201fc9ef007d03961798adc81732a6c38485b30739009e57382ff15ce05dc59b802715ae09ac054830716cd009e08a80b90eae009c573817702fe23f4072859b15c102e608a8ae301722a3c57040e583b21e4c13840b9804e2b9c3a38add01ca02e457040e595d2039435a8ae081cb2b5c4d140b9822a009c54c87090e8e2b745718407143a1a7c5738177015209ac12b88110f2a27a40b282f7015d009e573802713462b8456b818102fe156c0cc811515c602e456f813f09560394572874715ba1fec5448ae7004e0f040bb80a904d6095c0ef86b104be13a417c879d060a0c1c10e832706c6059c0c88a5c830305fc5738177022a02a4135825715ca1d1c56e8027078202e456f8ae315121fec09f86930d0a156c0c081990e0a29041ce85b315c106060c0851b0812262209fcae115ce009c05c8adf15c62a2409f89a282eb2b7c54485530ab204043138a4c827f02e456f8ae515ce009c1e081990e8e2b7408a8177015209ac12b8ad70eea156c4b585b305ee0c1418381750cea0ca44f78aeb066a102409f41c195ba1fec1cc893706022bac20485268173009c5738115033203b44d186b115c1009e13580a9004e2b9c0bb84e6804f066408a802715be02e4570402795c20454573819901da1ac413580270aea18a20cec9450a39066657380a90f4505363b68add094a0a7426f8721065504c656f8a79111e27bc4b583b681731ac43d080b8822b2b9c17f813115ce04544d18ad7033204541358ae7015205dc4d18ad707b60e14019819d07ae07f41d6814d01b9066656e86b515c105362eb83e2826304540f583db15ce02a40bf8ae5078213a41358177118a268c3a3825f15ae2b74142855b029a04540f58ae702ee02a4135825f050a2b943a389a3118a0f041ed813115be0b8417b817515c1053622082f90ada2b7c5708893064e0c9423189ef12d60bdc18383630c5229740fb814d15c627244ec819103561af41a2419195c62b9c23e840909aa107442281990f0a20f20bacadf07b22b744f78ad712d605fc2ad8add02ee2b8c4ec88cb15f206ac20483e50d0a14040aac18b02ea1f6a098c11515ce2b94162411595ce0bfc5708ae7015204543fa8add0d6a2b5c13581770262138208acae307ba2b7c574888f14f20f844f784a51cfa3bec57284b71cce38ac1ed817f1a2a13946b18ae70152232c4e48c7f15420cbc3a38e1504ba173c14e82f7060a0c1c3a88d0504d605dc15e84e104be2b5c08a82850ab625ac3aa8af903563a9c773824503821dac15a81550321091656b87fb15d2232c447870f07ca091420487a10c7d0f962ad896b13e613b4313880303950f863a38adc87bb2b841ee424d90222a5c50e884306aa09321eec3dd01362b8c1f08ad715ce0f6c076896b0f96156c27585af15d202a446582f7048a0304554868b006a) (q (ReplayFast.packedGroup 6 0x38545958a2515c239f40db896b19260ff46a686db013e2a843ae82cd0e620d4459584b70d7a1aec56b826f15f2358c2578499118a1ad410880bf1df63a9c00c40cd8132065c3fe85c70f3a060c56b854f03221aa45704099918a065c56c81770332060c56b854f019a06440ef81a1026e1c040a1813d025602640868add0baa03b40a28adf0f162b941e082f7033906860cb8ad902ee06640c18ad70a9e0334067819101521bc417286eb02a22b943a3808307822b74314840905ee0c0419381e500f21e9c38b80ed0d722b7a0cec2c9035506660c18ad712d62b820c8c1970152060c0c88ad683272b8c0c981970152060c01387f306362b5c0c8862903ca156c1fb872a8327064c0c18ad703322b840c18ad7032e2b642eb81df0fea2b744b5810d0c160adc17c419995ca20c45704193832e2b7c4ec818315ae2b642eb832915c2064c1e087f515ba25344b5810d0c162a520c9cae103062b5c4188ae483230a143e5833083072b9c496418195d21a3c27f41759466047442c4155804e353404d8c930db6027c2f083fb1ac609a451c82b51b1e1b0431584751491054e0a9871115c9054e134857515ae20c457040778f2e01dc49341318306076c09885f0829b1d74110413182622b94008800f11ce060c505413595d229cc3f588d682632b7c08c8ae0825f11a43174007800e00a2093cb4b169d049654d8ae0823724f456d40fb804e076c0d040af9c5602ba06dc09d1275032e085802d04ee200439d838b0ec502be70a85cf029901d64738179081101c6485890d030d016604e838301ad014656f8383020d001e013800715b5005600a82f315cd013e0a482ec80532b9c17980148013009c56d80071a2a00a46498a4906e22b840f58ad70d6a3bec1b48e7d094a38ac0058ea71b1a013c004873d017201646828adf1cce087455784b71c2a09d41bf8ee71472173c26f807080132b84014802715b607ac56b86b515ca013c03a805115be156c4d085e90eea25ac5718a89015e0ca419389ef07d60c040f882f70c52002409a81f710161552038c29d0e42151c4638070815f1a2417c4075804e2b6c56b855b134217b44b587cb03d60844065841715c501c65718ee70ed6066202cc1eb004e2b6c0038ad70d6a2b942ad896b063601441088af90236118c571868501820aa452581550a35013e0f5802915c22b5c35a8ae5009e009c56d800715c200a456b870f03d6002c108853918fe12947158c9314921b6c6c6824b0b9e34541978a391ac61ad457283c11df639f47538ae31dce0bcc70a899b00b22b8456b81eb0d6a2b942748afe80b32b7c73384b709be0acc3908547118e341404089a90eda187c5098e8710121d8417d81911e1a086c2008653024e0b3a027c0511cfa399c0f584a51c56009c56d80070052324c52486db1b1a092c2e78ae115be12dc14e8d15065e28e456b86b51df6002c7538ae31dce151c1798e1509be064c39081b5033900a65718ae1009e00a454783c111c60a9438883270c5101463448440809f01d40f58ae1042200a40138adb000e2b8c20b804f1df6088c0398070809f009c56d800703d600a45708ae3068e31fc68a80751a0a002c7538ee7096e129410880371b1a0bcc06d8e670f56014415e8e7d1c560dc470a837f0b9e0a742a3895315c21cf405c876b04ea32543068a390486137c0274051804e2b6c00381eb00522b84571834718fe345403a8d05057a002c7538ee71cfa12dc2528e2b042200dc1b88d8d05e638541bf85cf01b6399c14e8547082e29e41ec871912a612f404e87ab00a228e426f8721118e26a41a680fb15c201d4057802915c61c644e58305060e1c44176805881f70bd40c88f0d0ec220247438a130eda263407d81eb004e2b6c0038d15047e29943af80b704b1013e3b687211426231c02740fb826218b449389f50cee16042a540b784ee02da028c27500a21d7c0988c9481b72b8403a80af058901d656f8ae100522b8c54782c4809f26a417a8e871316064201bcadb0e1e15da014cae102a612dc6b187ab1cfa07ac2528e2b00163a9c0138adb000e36345718ee7024a054c5718ee715c212dc6b187ab1cfa07ac2528e2b00163a9c0138adb000e34546c6812f1cce291463f82d515420cbc1258a390b9e0a742a3818115c22b8c0f58153151204bc5228e671dce12dc3d58e7d004e2b6c10883d915fa0bcc0148ae303d60f6457e802715b6001c5228c7f15421fec6b18d151b1a341415e89f1054e1cf43af8187018a2c1c180880507ca20e443a402980523bec1d48a1d080e2c6c0ba803705ee1d2a014ce1500163a9c0f584a51c5631fc16a80271b1a2b6c0038aa10496173c14e85471a2a0cbc51c829b09d2358c04e830f0e42231c4d4834d0eda284c74388090ec20bec16d82b907a23c3410d8f091e1610c432987bd13960b3c21c84370006090403a859d072a269c68283b304ee075c388804f01b608b407d802905da0e220c0c2f31c2a064c26f8721118e06d40f6816b0572057c17a89a91df61ad406282a6824b2b9477c86b50816341464a817b14920cbc1258a390b9e02bc0928e67148a0a7463f8547018a1834153816b061e0602092cae51022009c56d8a1d0752002c0f5832314de18a417b868908a20f3c417825310860b7c18a40af95ca204450e8ae303d61fec00583d9152e) (ReplayFast.packedGroup 6 0x43c026805b00022b5c5708abf11420c141b98307032e114c52a8ae30c521a3c40f404d95d2079433d804d085605e431488e5095204cc25d80910111016e572800115ae0dcc0cb8018809f07641bb8373032e1284314871080332954599400185fe0bcc56e80010d6a2b82000cae515c6013c0008adf00f20bcc56e8377060a0dcc183819700b601e41bb830506e60c1c0cb86050031016e30d8ae1018e07644b98018809f16bc57040198c521c42000c0010f9601e417f82f315ba0ddc1828373032e1d54574867b03ca05e4314886100322b9417c400180022b82026c4670981012e31a827702de2d140214047813a09ea021c27702de111c578403195be0e0c01840018002074c0ea86288003001c0cb88a31b1a09dc6a6816f03860bdc179830706e60d9c1bb82ff15ba39f42528ae30086011c56e80070bca109411787690062000428b814b15c9011e17c803d15ca3be477384630992203c2058adf1cce222c25b89d9126e01c42db83bf1a0a1494180808b009a31fc2c68aa880872b8c1798add06ee0d9c1b9804b000e065c5748abf008e2b9423d814f008501367158e1502f6027c0d7837f0b9e0a7456e81170eba28e426f872102fe3a1c509876d06b61ad42b5404395d2228413b84250bca11143b481e100860134036849d16c1013657488cb104e257c304813f11d617ec3918b2c808f2044574889b11420a2c391872510422b1a000c001157e0a2c533404595be011c47c84c50089012e025819701460dcc02b404b800e065c13b85bd026618a201ec00704ee2ba401e88e50856013a01ecae900ba0c9c05181e5040a085c230400f96be01ea006cae1001e0014574800d030e00a451580630152009c693803d0ebe003c56f873d05d60014574888f005215e4571403d954e2b7c447818d00962b8a007c02915ce0034515815300b618a2006cae7001a00145748029015234a469386fd039e1c0c01e8177009a09c449a8ab5157624b41468ad700ce134426b8249041a14740078ae1073e2a342d488ab0a21003e006806709a200f40bb804d1a52349c0e78029001e02a449a828d09ae09241c18069125a09c43d082690d5a11440438ae105b222ea033c92d007a00145748177005201341388abb156a1e843c6800d08c634a469386fd0e0601dc56e8adf09b2019c56f888f15c1019e2968b3102b60fca026c1db03ba18a2006cae315ce01dc56e808f15be1fec03f80f5000a00a4098803d005202a40bb8adf000a2ba413480271a4e18a4183830503ba0174006804d0402080c55a8abb031e019c3d788ab0942083a047cae702ee00a407d8069004e07443218203041e131c314407f83f207140028ae9005229cc4dd8adf01f60e0c02189210c522b9a038c463099216dc0ae89b4801f00f40078abf000a2ba2009c07100ce243c28e400f95ce05dc03f800f060a2b9a007c62915ce00a4007801280ff00a4008800c80ef0bcc573404b95be29cc426403d832e2b9c0028ae903a20bfc0bb873d0ebe00f404d8ad70096156c2f887970e461c944ed858115c22b5c4b58278807b01dc01e8ae280ef1d1c56e403d80fe2ba40e882ff02ee00f439e875f14e613ec4c1809b15ae012c2f8807702ee026c56b855b15c225ac0ab82f7066901fe574803d111e2b82033c071069d00f601e8ae115ce24b44188ad6808724ac03f83b4807b2b845738adf007a2b94388831d0c5100f656f819700d2009c5728267039234a469381cf007a077c2648ae704fa0d741c68042807b2b7c0cb802704ce34a469381cf03a208e401e8ae715c6024c38d819703a205dc2f8403d811e019c11b8aa709ae063c0c4803d014a2b9a047c19715c60744013826715be08e46948d27039e122c5738099011d010e083834b00fe010c0e240a580d2099c052838d117d02961338d291a4e073c1418b3f051d00f60cb8ae5023a00f41418230813309f40bb806904ce02a42f8892d0c8603b456b828505060cfc4b185a90f520ee2049cae315be0c7c5728ae7011e22841d0408f832e2b7c13e817700d2009c133873d01520e0c17b830705e60c14356804d02361d3c228809301da023c0f4837b010e2b5c08683090c8e04b2047cadf09a20814047834a80f708bc289401395b605dc49e400d801a004c052404b850a1f2c42d40458b92035a00cca1d0ab600a4097813315ba296c49b823d00f500165738197004e077c13480a90326001456f831b09920e0c54e8069120e0c2402880450fc900165708ae30132065c0c181df0322001456b896b0ab602a417b8307060a20c457283c105f215ec4d680c1124e13ac03c81e5030a071c0998a5c800b060c56b896b0032064c0cb802703be09a405482eb017e01e42d481e503e200143fc804b0032060c56b80bf0b5207c417581df07b20be417980cd15c9012e21f867d098a264c3b48235045608240258628819b09b456e40bf83062b5c0ef80bf07b20be44188ae4817f060c56b855b12d60644219801905d6064c21f867d053e07c44948233061214b4072409983060c9c04c8ad70c5220c40b88ae481330c9c1e786288033065c4518197004e35340c18c930db6027c0c98c7f15ae033c0718ac115421d7409481af04d202a468a854f0ebe0b343988351058e02643fe85c71a0a2b8c3ce879f07fa172c06689290612035456f8e6715ba)))) (q (q (ReplayFast.packedGroup 6 0xac406a405381c203fc0c3802715b62b7c52c818303d62d1c02980e101fe009c56d8adf160603a457040538f9e163c570811100a614f42c087f081d3009c56d807700e628745a3811105d60ccc4e8855301d1061e56f8a5903d60c0409e8ae0830b001c68a841f1a0a05ea0c1c9d5139e08920a5ce7d015d03fe0138adb15ca038456f8b4701fe2b9403f8ae281ff044457040c5818a0a9c05740e9804e2b6c00386e90f0e1bb2070cae301fe01840148183070603fc051831d06f211440a580e1004e2b6c56b855b0f9603a40c2855b05ee00240138adb03d6195432d8187001207ac0858ae0830f249c060833515c1061621980790c6103a60138adb15ae1f2c2ad802901d218c207fc0ff15ce18a438840ff95ca07ac07f8ad70d6a2b8207fc1830012009c56d8029013a2b840f58383143a1ad424d80ff15ae1b442ac891d06f101c60388ad68297002457181eb15c2009c56d870701fe2b94573814b063a1c44314414b80122b8c0f58ae10216009c56d8b4702962b5c38380ff15ca2b9c00c8028827f2cec09f418380022b9a0bfc2b3036e12dc59e40678c1a019a0bec0011d4d05e621e884282eb39a473e82ca82e7358c40a4171857a21cc557416b8d8205864c6899d1b1a0034269415f95c223d45488510826709dc099885282bb34140bd415b8d2a20444f58b49080e1e52033c3930005014613b81bf148500f601e806700a218a201ecd0505e60004753800719260c1c33d815b02ba0054264803c82bb00146c68d4d02f6027c078875d14720bfc73384df15be3b9c70a81a706fe236c73e82cb0a8e2b8425b8721118e041a05fc547017d02f630680bc817f183405f40bd86fa000a008c015002202f44cb86290cf611441cd856880af005456f801100ad056e1a482ed029102fe1c080028023004418d84c903c602fa026c069009a2ba2065cad5013a032a08dc3cd15bd00de013803680132b9c00480288007000c08d819a807f00fc0f5415783460c0a0a8c175032d052e013853915d1051e1ef81ea805f00bc56a41278992049c574405980b22b5208ac1d1022905160f5833d15d1040608081ea8283009c2dc406780ce0052040c081005104fe1888ae0827b27bc0f54137804e0b04574413183d61dfc574412f804e22ca096c401032d000e00182b882570764092874115be0c64229412586521b42013c0270051000e0b9800302bd00f6001803c823b04945744037806e2ba205cc0b915d1046e001816a816302c4574410f84fe2ba2079c0f315d10436001861a8207040c574410b91962ba2056c0ad15d1041e0018610820b050457440c181822ba207ec49d15d103ee3aa8ae881eb000c4f340e58e322ba2071c68f15d1035e2c18ae881ab086457440cd8b062ba2063c98515d102fe00188e4817b000c31d40b58fd62ba2054c57915d10296001824681371014574409987622ba204ac35515d1024e1a18ae881230d84574408f951a2ba2045c98115d102265498ae8810f294457440838e4a2ba203fc97915d101ee4c18ae880ef2ad4574407395762ba2036cb9f15d1014e4c38ae880a30f3c0a4404b942600c60188ae0808317d405e8ada8007000c57340319cfa12dc4ff400380060104570400380962b5c001801500a62b9418280310c520b0c5708a97102229c403c863080970054018804b00822b82025ca550c510106571805315ca25e40418151052900c6183805315ca2b8c4bc82ed15c2020c0a882948007005456f831b0706014c5728ae312f201b4003816f006229ac0eb84c900d2014413b8ad7016a0d2c02082970006006c0df802d0096067c51b8a2f08d605044f5840300e501b617f805315ca001456d867900da2b7c18d8015001200c2036cad7064201b435e824e80e72b8440883f080db001456d805315ca2b8c0398ae115ae1f2c5728a1d12f22a5c529835880cf0c9c52a4057864618a2005c00b0051014e462802900a6028c388862880a7014c1798adc80a701b403b805700ce2b5c2ad800515b62b844b5821115f21ad438887cb058a2b7c1ec81d7005213a41e089e515c61d6c060830105ee18a423c8871066a12844098079082a014c219407780ce2b5c2ad800515b62b844b587110f96075c014807703e6117c1768079050d01de56b800515b625ac1088071924e24540e5406d860e1c44176406780521c4402d83270c51016e52a862880af0c141628adf002a0bcc56e80570782052202bc2c315c627645398411002a001c13b82c515be0f6457081d7029e11ec27483c100ba0c9c0be84a100ae016c2228ad700f2204c4b583a314e201f4520804b03c1016e57184e907821c5421089ed15c6101c539851902de052a029c151116d013e1b58ae8805f042c0174001832e000456d81770be2076c0ee8628809b09dc09c8b5d08b607fa018c09d04ee2b7c0188383088500060cb830706e60c141b3800115620134574867b05f22bb40dc8ae115ca2b7c21e88110c720252026c00115c222841b3819706e610f41d18ae515620062000c2ff05e62b7403c805b143a00040a3804d15c22d541ab804f0eb21a5419c404d8002051c0ec805b00f20bfc1bb8373032e2ba400584a10c5207dc3f98ae315be27640b08ae08003016c0008ad700f20bfc1798add06ee0d9c182837306de0c1c0cb8ae1106a157407e810500a6) (q (ReplayFast.packedGroup 6 0x46618b82e9041605a205bcb3b016d001600282fc819b00140664111800a04aa026c0050099043e0028134821b00140c0410b800a0472057c005015d042600283ba820f00140f3402b800a00aa059c0050165028600280a0820b00140de4103800a0462080c005021d03ce00280f281ff001408140fd800a042a07dc00513ad02b600280ac81ef00143488ae881eb001408240c1800a0302074c00501f9039600280e481c7001407140e1800a089206bc00501ad036600288c881ab001436840b5800a02d2067c0050e81032600287e8818f00145ad40a9800a02a204dc005013502660028098812b001404a4093800a024a027c005009d02460028090811700140454087800a021a062c005066d020e002808281870014460407f800a01fa03dc00500f502ee00288dc817300142864077800a01da039c00500e501b6002806c806f00dc56f40b7850205d2058cd8f01763632052cad7036601244164097872a095203ac8870c3e0e5c001405b9c562b7470a84a50eda04fa021c6350085015e0e6834d0756000a002c00515cd00fe03a8ae0807b2b5c49389a0802b1ccc01f853480232b5c49386b0800b00145728711000a2b941e084e9014a0c9c31440058022001457082ff079e00545408add0d6a016c56b4011800a0f3c1938628800b2b840088adf096e399c73e80051b1a0bfc7158007007a35344b682f315ba385435a8c9514921d7451c84df0e4205f45708adf096e399c73e80051b1a353401e837506fe12942e7829d192a292400a8ad70f562b6c46382d3020e049402b803114261db4181817318fe2b8c56f83bd154a1f1450e81a9151e056c33b85ff0e5e06b202bcae30816081c00182f5039a3b9a029cd0502f63454550841f1492222463f400f95ba1fec43e86a7070e003a008c00106360c1c0298305021a2b94008805680a72b5c18d84c900a620c4570405395ca19ec07a4013883e2a840098052811f3a9c13182910a8e183400182f51352231c73e872081132b94278814f083901be0b9806e810317d42eb8b1e80eb12dc35b406b95c239f40bf40538b9231fa011c2cb12ca008a025c3fb134d00fe2788b26806f399c0254027827206ea005c11701de31fa004cee7118e0afc77c8ae515c63b9c20580bc800f2b9c0708adf004e2b6c0f5803715ae001c00580fa800f0bdc0038ae1001207ac0858ae2800f002401b8ea705e6009c6c68007192629240708adf15ae156c0f58ae10bfa2b6c3e58b4712d62be409b8a59118204f40d58a23007e2b844608ad712d60fac3ba85b30172057c139403f865e28e44f9814118fe1ad477d84b71cfa0dc473384a51c2a0dfc04080ae806f00240708adf006e2304570403785e62b8402980ff01c22b7c52c80290f56009c56d81eb027a025c180803f012e07ac0708adf14b204f4014802715b6027425b80531df638540be87ab1cce363425280071a2a030c41487070ab200dc63f837112a60dfc03581eb094a009c6c68e15000e34541b8837f12a62b6c3838c7f0ab21af4414802901c205f43d58e670ebe1aac2f68c95165209d451c8d05048639f4057406b85d6051c19a87cf071625ac0358c95165203640848a2b04ea28e473e80af1a0a090a01fc03f03ea032408089f3006e154c04480e115be296409e8307000e009c6c68e151a2a0dc41bf8953192a038456f875f03d612dc77d817d1cce129401482f7060a01d42428c7f1652341413a8243147239f4057408985ee1d2a01fc0e1007e3414088403f83d600fc412803712a6025c01480e115be009c04e8a59027a36340448a3904ea29943af80b702350226013803f012e038456f8adb00a62d1c0be808912de2d6c571408981c2399c0f584a5004e363470a8825006e0dc41bf8adf096e296409e8efb023a022404780b113e239f405740b195be07ac0b3894b023500fe04b80e115be12dc0f5802700a63bec70a8a5902fa00a43d58e671b1a1294003803f16f2031c08e8d6309ca0dfc058896b11a2325473e87cf0db629242cc826118fe28e406240c781c22b7c0138adb168e25bc5ad8ae2816307ac25280271b1a385408e84e506fe038456f8a59027a12dc77d8e67066a1d7c0c28e7d065e28e405789f11a0a044201fc09703d6038456f8a59027a0c04014802715b602740298efb168e05f46c680071a2a00fc3a58c950aa629241b482eb028e05143e7838b18fe01ac59480d9021228ac13a8a39016225bc5ad8ae28163009c6c68e1506e20dfc0708adf096e399c0f584a5023a27c40a5409781c22b7c0138adb168e296404b832d00a63bec0748d050221025e070802715b6014c77d807300ee04c417b80e103d6009c0038adf15b603dc0678a59027a04743e286cb0d26031c57180970d7a156414985fd03161bd409080b101a904c60748d050223009c56d8b4715be001c68a81eb155e0af464a8c7f13e604c43f7814081d3038473381eb094a009c6c68e150e7a06141b8837f15be12dc0748a3902fa27c473e80ae8163251405840e9800e345439e818512a609d419780b9192a291a063c0f7019e009c56d8b47023a1f142d8830c80a703fc0298ae105ee009c56d8b4701c22b7c08889c314b2060c581807700e6031c0fa87110c51031e0138adb168e038456f811105fa07ac0638007143a19dc29e86ef0ab21fc42fe816d10f2) (ReplayFast.packedGroup 6 0x18a408880e280570344031812b143608ec08c88c7012e015a011c029013a2b5c57080630052028c573802300522b9c099802915ce0bc4161402395ba1ad457287110c51004e07d810b018a00aa001c2f300062b82002c3fb005203cc36d809f01e21d7451c82b51b1a003445185ad0e61000e06880fb0256018c1fd80f300522b74252800519261b6c04f81af1a0a03c43ae8e1504ba173c02080131dce2b8c02487cb0ab639a4039807712d61ad40528b051df6358c02186c109be05d42a3860d00060bd44d488c702d20aac4c6802302c1010600380fb005203cc031800519261b6c04f8d0501e21d740098adf15c609dc02487cb0ab601a41c18e6900821e842f685d701020c141fb8d8d18fe029c3b48add08a61df451c844515c21ad407e821f1df601c4060811f015639f404c404995ae001607d802900c6004c56f8ae1070601b40568ae303ee1c440e980e315ca01fc00289db0172006606a81790129004e07d8ae300da2b8406c8ae50026006438880ac803303ec09580d101e60fec0148c9300da2b8c57080d91df60bcc56e84a50032358c0d88e150192027c2f0825d0b9e010c4cd8ee7012203ec014806d15c62b8406c8ae50e22004c054896b0f96156c039807700920294474804100f20c1418381c708a60b744b9409182361db468280f102e605ac011cd8d155e228c68a401387f6018c09580fb01e601b45718ae101b23bec1798add01fa02a44b584b7018639f425280191ac606c470a80c9013e178412e87cb0ab6399c0218013015e2be404883fb01a203cc07d806315c60bcc56e8ae1015225ac0098e670032032404f85e10086137c03680d91df612946b181b11c2a09742e787cb00e601dc3d080a500463b9a048cd8d012205cc63f8aa080270fec07d80d100c604ac0798e6700da2b8c57080d91df62b9425b80c31cfa0bcc0648add0ff6129470a80bb0032358c0d8807300ee24b46c6837f0b9e011402184df015e05cc0098d15029e0a647738039005a008a064cd0502f501160798044815303ec1fd80f300c604ac1798add094a385457180191ac606c40368ad7192a1b6c04f85e104ba24b40218d8d15c239f425b80d915ca3bec38880a902e602b473380ae815b018431440a9992a341407840458bc2057404f4043805228e46c6817702a9006657180fb00321af435d80b5021601b4064810f15ca07d4388862880330064570402581f61f14085803d0d3e05640b14019805209dc07d802901e6018c068810b004a28745728efb008625b45718ee701760284083807b0022011447b88f90826272c029892d0e221d746c682f3060e00640a68a3915ba385416e84a51336399c5558022808b3b9c5718043004a287477d8ae5005203ec06880f300c6030c05480bb0216041c050807b00221eac1ba896d1a0a24b438889d902f636344c982f30c520394288804715ba38540fa80610b6612941bf8aa91cce00b40f78c950b9e31fc011875d0616137a021c025143a2b9477d80fb01a200a40798063114636340618d0512922b8c0b7871102f62b7470a80bb13b2010c773809f035e1294056837f019631fc2e78629022e01843ae8e67005a03da012c0d1005203ec07980630f8a00944518d8d1a0a25240b7817b15ba385404f81af094a0dfc2e780ad01ca00f45728efb0e2211ec5718ee70142276402183c718fe148c17b8629022e25d4030875d0f7a0412012c0fb004a36343d0892d0d61009608680fb0f8a0094022410d951e2b8a082ce6701ef28e4067c4df004502b607d8ad70ab600fc571404580c604ac07987111a2a0dd44b684b70186042c17b82f30c52059456e8e151cfa03943b28061094a0dfc01e8c951cce3bec1448130804b001c07d802901861f14036804501f6030c3e2807300ee1b9c2ad89550dd60ccc012404595ae32543d58303125a31fc0678105077a0114388862900c203dc571404581f602b402240ff942605a207dc029042a2b9a079cd4d000f018c00340d19c56018e17f8ae6808b2b940798222807f02ec08580c5134203ec03d8120806f04ac6a68e6715be3b9c571805f007e008c46386530626015c40e8129143600da016c029005a018c519402d80522b7c05d80c304ee0274016802915be02ec0618277013a23e402280a90b920344519402d882628cc4e5802d0795024606780fe801705ec005841f001a024205fc0bf0051033e01486190c02024205fc711021a2b92059c707009e02ca011c12b004600fc05f403d807a0bfc573403d95c6049c56f803d15ce2b8403086290e222a3a01ec0cf15b604bc01e413191de02ba097c0cf15b61aec0978ae2807b2b8401e8ad6825f2b8450e869f00fe042c3ca88110c82154c379814305ee21ba093c0cf15b62b8c0818ae0819f00a40e8810b15ce04c45a685f10c8603143cf86bb0d7a084c09380c5021602d40678ae2824f2b7c0348127025d04c60148ae70262228c47e4131925a2b5a095c0011d4d0496773811a820b00a4303861d0859010e56e8ae7020a028443287910249005e01480170036010a092c3c700fe229426a404b8052353463f8ad70f56325448f804a82030334015409995ba12940008ea71b1a02bc1fd898c807b25ac2d981010132155c01e41218bda17a4087400180022b9a08ec0290216147c5a78b68823739f4035813f017d))) (q (ReplayFast.packedGroup 6 0x340078027125a00cc6c68019127600a200cc0190111007e0028d15010601dc2f0800d125a000c00f807f1b1a00f46b18ee715c239f401f805500f200940118efb18fe2a8415e802100fa00dc03182a0806f385402f838f01a2001c01b400d801a2b82015c02b15c5004e0098ae2805b00b4571404b800e012a02bc05715c500060008063011d022607981728063002409580308047008c065408381e60dd2040c06301e6053203fc063044d01f6068876c80f703cc0ab407981f600240818ae280ef03cc4b6407581a22bda039c0d1133501c600489d915c501be06b800880db03cc3ae406b8e0e03ea034c31315c5019e5198ae280c3249c07d405f8256151a02ec12b118d016e3d5802880ab12dc004404f809e03ea029c08b15c501463e580fa809301a40144033806600a2022c0c501f5010e04180fa807f030c004403d80121fec571403b80fe2b8a01cc07b15c5009e13b8028802f0e140144015870600a2007c09d0051003607d80090052018c0958ae307f603cc06880051a2a0dd44b68c9314921d743a38e1504ba2b7425285cf15ae156c0018ee7096e040c01f802515ca3bec6b18c7f0d82341415a81130042266c3b68b3b016e151c007800901f60fec07980d102562b8c0038ee70e8e38540028d1512da324c524875d15ae156c01f8d630d820ad44cd8add094a0dd412e85cf1a0a00843b680b70a8e000c0128c7f02063bec5728d8d001a00541fd80f301a203ec014800902562b8c6c680b103a21d1c56e800515ae156c49a828d02ee045470a8c931492345401f8d631a0a00843b6896d0eba1b0415a899b04ee040c77d8ae5000600941ba825d094a173c773838300d20c2408d808d0ed2054200ace67021200ac09684ae801f269c1ca825b02d2231c02b80bd1012194c09682a2800b2b8c00480fb000a040c5704005800a250c56e400580c60fec00480fb004600a40958ae301e60344252800515c2030c0748ae5078a0f0c0a78efb001e358c0d888a31b1a011451c82271dce341413b82f3060e18a42278e1508a6037c223801713360b9c0f0806b1926151c078806f0035003e57180fb001200141e380a115c1001600282f315b900161798009005203cc0688ae30ff612944518d8d1dce3854064809f035e0dfc2e78d050292003c56b8c95053200140138ae51df6053c01c80ad00232b8c031800915c2399c01680ce801f002400780c315c1003e0048ae302de1fec0138ae508f61354235804301e600a457180090ff6009c01e816f15ca11ec26a846b029e3bec0a482771a0a032404f88a31b1a3b9c570801505ee0c14183862912d60b0c22981f500ba003c06387ad0f7a219401d8c7f00f20042021cf0b01ea00a40048ae302de01443fd8027007a2b9423d84d508d6053c0a48d05114636340798ae3000e00a40048efb04ee032404f8ee7060a0c1c31482c308a607d402e899f0412031c42f81e110ca01f463f82170023045c2438e670021005600483f7002900f607d8ae30052008c0b78ae508f61354235814904ee03840d2851909e2042c044895d01be18a2013c0fb15c600240818ae0804b002457180fb01fa02ca011cae301760022010c0f307f61b044c6816b1b1a2abc4968c92803f363451c80f301f634540bd809f0bc21d745508289045231fc64a817101de026a00cc05301f50046079800900c61d740a680f680132b8c07d802900322b5c2ad87cb15c225ac5738adf0012054c18280ed060e13ac16e8055038d0026068806307f603cc0958ae10012006456b855b12d6007c56e83ed1df600446b181b11a2a25b42f08c9305121b0415a82271cd2137c0ba8e151336129473e8d8d02e6016c155876d118e3a1c169807510123a4c74a835f1212272c092401f805203ec570801915ae25ac0118adf00d20e0c13b8033004e2c7a00cc01903a62b9c0568ade80332b7c57380ad0052018c0fb8ae700062b8456f838315c604cc38880bf15ba0064572400987f603cc09580630052004457388a31b1a00240b98d630362011451c822715c2008c56f8069070639a413b8ae31dce007c56e84df02ea151c0108299007a1ad4021802900c600045738021060e0a6456f8061003e2b740b78ae100460e0c35a8ae508f61c4447382dd09aa0de40ca80f90049010e5728efb01b603740a7801b01d629b201ecc951a0a03c2010c0f300522b9c45180111b1a00240b98c931a0a03c200fc2f315cd002657382f301a200a407983fb00c604ac0048efb0022358c0d88ae7114636340228a39044e39a402f817515ee39f4570805b0556231c5718e8705a601d44048e931d2a0d7c48489cb017a3b9a00dc12b1cfa2b8400d8021003e087c5198066804f02041f180dc8013034403180f307f604ac014803d15ae2b7c03080111ac606c457388a31b1a011451c82271cd2017c0ba802300d20e0c13b816f04f6009c00487110c5101061798adc807b00f457382f315b900f603186b515c1009e06880631cd2017c57b8e7d15c2016c3908027043d00960a780e680232b84571802901f6001c0128ae5018a008c56f806907062b9c13b801115ce1c4456f80610c51004656b87c70b66034c0198add01fa000c00886bb00f60472012c0fb018a204402087c5004a00f42d58092808303ec014807f02162b7c1c18ae7087a035418e80e1060e) (q (ReplayFast.packedGroup 4 0x22401b84a5004a00bc1c7804b005a0002004c00315ba00240128ae080132b847738add094a001468a8077000e3254524806d001a24b46c68a391c2a01cc0408d05155e016c63f807b00fa02dc02f8071000600fc02a80790026008c77d8d63009600ac7338001003a019a003c0071a0a001468a808300ee00cc2f0800d125a363451c807f00e2007c6b18051001e3b9c01d803900a63bec03080090086021c027800b0cee03ea005c00b004201d401b84a5105201ac26d8b3b016e152c0118011006a00a2008c05f00d2021405e8e6701fe0172004c04100ee00cc2f0800d125a363451c8003007211c400880b5001100460298061024600ec77d808300fe01c401380510ab6003c7738ae112d600942d78023027600443f0802880232c7c02c8010800f00cc00c81eb094a020c03b80330bc200344968d8d147201fc013801f001e000c7738b3b016e017c0188a131cce00540248007019a0022003c007008e00a2003cae1003603ec01480070099006e03c802500ca3bec00d8ae280633b9c019801f094a020c03b85e1001a24b46c68a3900fe02dc02f8b3b02d201740188056803301dc2f0800d125a363451c807300ea006470a403785e62b72019c00302160114004810115c5007e0198d05003d00ce56e8e1700fa00660028ae1002e) (ReplayFast.packedGroup 1 0x2b9c7738005000601dc006800f000e32545248071125a36340408009002e2b84037805500f2004c77d8d630032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400000080000000900000000000040000100840080000a0200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400000080000000900000000000040000100840080000a0200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400000080000000900000000000040000100840080000a0200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 55, 75, 86, 91, 100, 122, 172, 175, 207, 234] 0x400000080000000900000000000040000100840080000a0200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
