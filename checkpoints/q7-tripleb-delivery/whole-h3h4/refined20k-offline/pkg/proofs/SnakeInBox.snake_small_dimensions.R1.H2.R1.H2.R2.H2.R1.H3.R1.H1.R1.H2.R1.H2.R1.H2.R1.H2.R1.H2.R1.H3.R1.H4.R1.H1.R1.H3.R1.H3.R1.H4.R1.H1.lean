import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x13065927a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1b617c2e85b) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x17def42a6)) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x19a2b44888d) (leaf 0xf75e725a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x14685c)) (leaf 0x1ba3646a895)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xda1ac1682b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x134838))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x13f677282)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xd619c31823) (leaf 0xce595242))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1626bd578)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xea1942a835) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ba354668c5)) (.fork (leaf 0x1d22a452889) (leaf 0x1388c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 36 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 58 6 (by decide))⟩,(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 40 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 50 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x137e6827e)) (leaf 0x1ca354648c5)) (.fork (leaf 0xfa1742a81d) (leaf 0xc6d8623e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x18c7112ae)) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1a224446889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1498e2)) (leaf 0x1c23646a899)) (.fork (leaf 0xde19c2782f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xde1ac33863)) (.fork (leaf 0x15629451883) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x146685286)) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21a433865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x14620c11803)) (.fork (leaf 0x1b627c4e89b) (leaf 0x109e0c416)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x14f8ee)) (leaf 0x3bc3f8700df1b43586705e)) (.fork (leaf 0x18628c41803) (leaf 0x12b826))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xb6565234)) (.fork (leaf 0x1822c457831) (leaf 0x126e46274))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 38 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 62 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 42 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(pinD h 54 1 (by decide))⟩,(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 1 6 (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1346614c0)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc357f23c))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1857032aa)) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19e2bc4788b) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x153ea028e)) (leaf 0x1ee3646b857)) (.fork (leaf 0xda1ac2682d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x20230440841)) (.fork (leaf 0x1c22844f899) (leaf 0x111e1c268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x142e7e284)) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x2102202402803004)) (.fork (leaf 0x1422644a889) (leaf 0x106605262)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x168eca29a)) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021e43a839) (leaf 0x12a824))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb255d2b8)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x12263d272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 37 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 60 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 46 6 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 41 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 52 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 0 5 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x13b66f4dc)) (leaf 0x1d236464889)) (.fork (leaf 0x1021842c821) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2bf)) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1aa2744a893) (leaf 0x130830)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x15e6b5568)) (leaf 0x1f63746d85b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1de33c5788f)) (.fork (leaf 0x1161a5) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x149e8c288)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1d21a433849) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xc611421803) (leaf 0xea1541a815)) (.fork (leaf 0x13a2544681d) (leaf 0x10ce12266)))) (.fork (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x176ee62a2)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xba56d236)) (.fork (leaf 0x1ee2e45b897) (leaf 0x13c8c8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 39 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(start h 7 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 49 6 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 43 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(inc h 56 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 2 7 (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x13365f27c)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1816fb2a8)) (leaf 0x1f63cc718d3)) (.fork (leaf 0x11518d) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x150e9a28c)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1b435865) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1822844f89d) (leaf 0x110e1a268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x141e7c284)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ca1b432845) (leaf 0x122894))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x6a054)) (.fork (leaf 0x13225c4a889) (leaf 0x1318b2)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1656c3584)) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1dc39867) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1ea3cc728e3)) (.fork (leaf 0x15e2b4558a3) (leaf 0x11fe38270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 37 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 59 6 (by decide))⟩,(up h 121 [125, 113, 105] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 45 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 41 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 51 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x13a66d280)) (leaf 0x1ae33c648c7)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x2b7)) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x12e25449883) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x14a864)) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x148e8a288)) (leaf 0x1a233c48851)) (.fork (leaf 0xe21a433829) (leaf 0x124898))) (.fork (.fork (leaf 0x10ca17) (leaf 0x15222414809)) (.fork (leaf 0x13e26c4581b) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1508f0)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15226444809) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xb8569236)) (.fork (leaf 0x1e62dc598a3) (leaf 0x12964b276))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 39 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(start h 3 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 43 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 55 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 2 3 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x13f8ce)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xba16c2681d) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x188f0a2ac)) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x12223c46889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x156ea6290)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfe1bc35867) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xba16c2a853)) (.fork (leaf 0x14227c48821) (leaf 0x113e2026a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x145683286)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x398370680ce18823026) (leaf 0x123896))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22844c889) (leaf 0x108e0a264)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x14e8ec)) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb4561234)) (.fork (leaf 0x1622bc568a9) (leaf 0x13a8c4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(inc h 61 7 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 47 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 42 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1418d2)) (leaf 0x19e3346584b)) (.fork (leaf 0xd619431843) (leaf 0x121812))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1616bb296)) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21d432835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x14227c4e89b)) (.fork (leaf 0x15229c52889) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x14ce9228a)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xca12422843) (leaf 0xda19416825)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x10de14266)))) (.fork (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x17a6ed2a4)) (leaf 0x1d239454869)) (.fork (leaf 0x19a2744688b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xbd5732e4)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x12de54278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 50 5 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 44 6 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 57 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 3 6 (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x13165b27a)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b61742d84b) (leaf 0xc05792f0))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x154878)) (leaf 0x1f63dc798d3)) (.fork (leaf 0x19a2744680d) (leaf 0xf85e925a)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x14fe9828c)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1622b41882d)) (.fork (leaf 0x14227c4e899) (leaf 0x110619268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1428d4)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe61ac31843) (leaf 0xcf597242))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x5d03a)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x103e003fe)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x14c8e8)) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ea1d432835) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1d22c454889) (leaf 0x11ee36270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 36 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 45 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x140850)) (leaf 0x1aa33462845)) (.fork (leaf 0xc217c2d857) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2b3)) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1a228448889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x15aeae292)) (leaf 0x1b235464859)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x144858)) (leaf 0x1a233c66851)) (.fork (leaf 0xd219c32829) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x12222408809)) (.fork (leaf 0x1b627c4d893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1706d929e)) (leaf 0x116a2b)) (.fork (leaf 0x15224444809) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11b806)) (.fork (leaf 0x1e22c457831) (leaf 0x13b8c6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(start h 1 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 48 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 54 7 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 2 0 (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x134e624c2)) (leaf 0x17e2dc5789f)) (.fork (leaf 0xfa1742d855) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1568fc)) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e27c4780f) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x148860)) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21bc3584f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xee19c2b847)) (.fork (leaf 0x1822844f891) (leaf 0x13583a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1438d6)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x2402803004003004)) (.fork (leaf 0x1b22644a889) (leaf 0x107607262)))) (.fork (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1696cb594)) (leaf 0x1c237c6789f)) (.fork (leaf 0x1021fc3b85f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb355f2bc)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x12363f272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 37 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 52 7 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 0 7 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x13be704de)) (leaf 0x1b633c668cb)) (.fork (leaf 0xce19431843) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2744c895) (leaf 0x101dfc260)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x15eeb656a)) (leaf 0x1be36c6985b)) (.fork (leaf 0xea1cc2a835) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1458da)) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1b43584b) (leaf 0x12581a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x13a26c0e81b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10d613266)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x152874)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xbc5712e0)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x12ce52278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 39 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 49 7 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 3 4 (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x133e604be)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x15587a)) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19e2bc4888f) (leaf 0xfadee25c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1478de)) (leaf 0x1be3646b857)) (.fork (leaf 0x1da1b435865) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x14227c4e821) (leaf 0x11161b268))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x14267d284)) (leaf 0x1de3446784f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7506a)) (.fork (leaf 0x1722644b889) (leaf 0x105e04262)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x165ec4586)) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1dc33857) (leaf 0xeadce252))) (.fork (.fork (leaf 0xea15422815) (leaf 0xb155b2b4)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1398c2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 37 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 41 6 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 51 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x13ae6e4da)) (leaf 0x1b232462889)) (.fork (leaf 0xfe17c2b84f) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x2bb)) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x15deb4294)) (leaf 0x1be3746d85b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x14968b288)) (leaf 0x1a233448851)) (.fork (leaf 0xf21a433829) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1422744681d) (leaf 0x1338b6)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x173ee02a0)) (leaf 0x1e6394718a3)) (.fork (leaf 0x1922a444809) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xb956b236)) (.fork (leaf 0x16a2944a835) (leaf 0x12a64d276))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 39 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(start h 5 (by decide))⟩,(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 49 5 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 43 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 55 7 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 2 5 (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x13766727e)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ba1742d81d) (leaf 0x11f88e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1578fe)) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16224447889) (leaf 0x12f82e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x157ea8290)) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac3382f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x20238440861)) (.fork (leaf 0x1c22844f821) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x145e84286)) (leaf 0x1a233c668c9)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11620c05803)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10960b414)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x16ced229c)) (leaf 0x1be35c6789f)) (.fork (leaf 0x14622c41803) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xb5563234)) (.fork (leaf 0x1622bc56831) (leaf 0x125e44274))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 38 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 47 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 42 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 53 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 1 4 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x13e675282)) (leaf 0x1b63346588b)) (.fork (leaf 0xe61ac33863) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x7)) (.fork (leaf 0x16e27c4c897) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x161ebc576)) (leaf 0x1f636c6585b)) (.fork (leaf 0xfa1d432835) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1622bc568ab)) (.fork (leaf 0x1d22a453889) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x14d69328a)) (leaf 0x1e636c698c3)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xea1941a825)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x10e615266)))) (.fork (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x153876)) (leaf 0x1da3946686d)) (.fork (leaf 0x19a2344580d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11d80a)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x13d8ca))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 40 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 50 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 44 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 4 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x130e5a27a)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b61742d853) (leaf 0xbfd782ee))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x17e6f52a6)) (leaf 0x1f63dc798e3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf7de825a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1468dc)) (leaf 0x1b235462895)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1348b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x142854)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1c61ac33863) (leaf 0xced96242))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x5b036)) (.fork (leaf 0x16e27c4b893) (leaf 0x103e00260)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x14c868)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ea1d432855) (leaf 0x129822))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1a233c668cb)) (.fork (leaf 0x1722c454889) (leaf 0x11e635270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 36 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 58 7 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x13866927e)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ba1742a81d) (leaf 0xc758723e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x18ff1862e)) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16228448889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x15a6ad292)) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xee1cc33863)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x146685508)) (leaf 0x1a233c66891)) (.fork (leaf 0xd219c32849) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x18620c21803)) (.fork (leaf 0x1b62744d893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x16fed829e)) (leaf 0x1121df)) (.fork (leaf 0x13224444809) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xb6d66234)) (.fork (leaf 0x1622bc48831) (leaf 0x13b846))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 38 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 63 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 48 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 42 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 54 6 (by decide))⟩,(bitC h 46 1 2 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 1 7 (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x134e6227c)) (leaf 0x1722dc4c839)) (.fork (leaf 0xc21742d81d) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x15687c)) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1546a128e)) (leaf 0x1b235c4b857)) (.fork (leaf 0xe21bc35867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xea1942a845)) (.fork (leaf 0x14227c4c821) (leaf 0x111e1c436))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x142e7e4fa)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd259d338))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x610a212422843084)) (.fork (leaf 0x1722644a889) (leaf 0x106e06262)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1696cb29a)) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb2d5e2ba)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x122e3e272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 37 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(inc h 46 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 41 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 52 7 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 0 6 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x13be70280)) (leaf 0x19e334658c3)) (.fork (leaf 0xd619c32863) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x63e)) (leaf 0x2023fc70881)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1308b0)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x15eeb6294)) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ea1d439865) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x10c151) (leaf 0x1ea3545a895)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x149e8c516)) (leaf 0x1b635469893)) (.fork (leaf 0x1d21a433829) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xba16c0e81b)) (.fork (leaf 0x14227c4d897) (leaf 0x10ce12422)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1776e72a2)) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19623445883) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xbbd702de)) (.fork (leaf 0x1ee2dc53897) (leaf 0x12c651278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 39 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(finish h)⟩,(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 49 7 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 43 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(inc h 56 7 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 3 3 (by decide))⟩,⟨(up h 91 [83, 75, 123] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x133e6027c)) (leaf 0x1822e45b899)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x181efc2a8)) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19e27c4888f) (leaf 0x12e8ac)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x14785e)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xda1ac3282d) (leaf 0x12689c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xea1cc1a833)) (.fork (leaf 0x1c22844f89d) (leaf 0x110e1a432))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x141e7c4f6)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ca19422825) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x72064)) (.fork (leaf 0x1422644b889) (leaf 0x105603262)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x165ec4298)) (leaf 0x1ba36c6685d)) (.fork (leaf 0xee1cc33857) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xb0d5a2b2)) (.fork (leaf 0x15e2b45588b) (leaf 0x139842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 37 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 59 7 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 41 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 51 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x13ae6e280)) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe17c2d857) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2b9)) (leaf 0x112a23)) (.fork (leaf 0x13625449883) (leaf 0xffdf825e)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x14a8e4)) (leaf 0x1111d9)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x148e8a512)) (leaf 0x1a233464851)) (.fork (leaf 0x1d21c434867) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x19222424809)) (.fork (leaf 0x13a26c4681d) (leaf 0x133836)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1736df2a0)) (leaf 0x1e6394718c3)) (.fork (leaf 0x19226444809) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xb8d6a236)) (.fork (leaf 0x1e62dc59893) (leaf 0x129e4c276))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 39 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(start h 4 (by decide))⟩,(conC h 8 (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(pinD h 49 1 (by decide))⟩,(bitC h 43 1 2 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(prev h 43 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 55 6 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 2 4 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x136e6627e)) (leaf 0x1ca334628c3)) (.fork (leaf 0xfa1742d81d) (leaf 0x11f80e))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x15787e)) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14224447889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1576a7290)) (leaf 0x1b235c6a899)) (.fork (leaf 0xde1ac3384f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1822844f821) (leaf 0x11462126a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x145683504)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b22e44c889) (leaf 0x10960b264)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x16c6d129c)) (leaf 0x1be36c6789f)) (.fork (leaf 0x2022043f841) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xb4d62234)) (.fork (leaf 0x1622bc56891) (leaf 0x125643274))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 38 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 47 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 42 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 53 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 1 3 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x13de74282)) (leaf 0x1b6334658c3)) (.fork (leaf 0xd619431823) (leaf 0x121892))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x85)) (.fork (leaf 0x16e2644b893) (leaf 0x102dfe260)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x161ebc296)) (leaf 0x1b634c4d85b)) (.fork (leaf 0xf21d42a835) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xae15429813) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1722a453889) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x14ce92522)) (leaf 0x1e635c698c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x15a29416825)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x10de14426)))) (.fork (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x17aeee2a4)) (leaf 0x1da394668ad)) (.fork (leaf 0x19a2b44688b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xbdd742e6)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x13d84a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 40 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 50 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(prev h 44 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 57 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 3 7 (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x13e84c)) (leaf 0x1722dc5a839)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1548f8)) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x15069928c)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xe21b43582d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1622bc1882f)) (.fork (leaf 0x14227c4e891) (leaf 0x110619430))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x14167b284)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ca1d436865) (leaf 0x122814))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x6704e)) (.fork (leaf 0x16e27c4b817) (leaf 0x131832)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1656c3298)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xf21dc39867) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1f63cc6d8d3)) (.fork (leaf 0x1d22e454889) (leaf 0x11f637270))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 37 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 121 [123, 113, 105] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 45 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 41 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 51 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1408d0)) (leaf 0x1ca33462845)) (.fork (leaf 0xc217c2b84f) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2b5)) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x340580a012223846010) (leaf 0xff5f725e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x15b6af292)) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31833) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1448d8)) (leaf 0x1a233c64851)) (.fork (leaf 0x1d21a433865) (leaf 0x124818))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1322240c809)) (.fork (leaf 0x1b627c4d88b) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x150870)) (leaf 0x2023846f8d9)) (.fork (leaf 0x19224444809) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xb7d68236)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x128e4a276))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(start h 2 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 48 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 2 2 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x13f84e)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xba16c2a81d) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1887092ac)) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19e27c4780f) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1488e0)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xe21bc3582f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1c22844f891) (leaf 0x1358ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x144e82286)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x123816))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x640a813024043084)) (.fork (leaf 0x1722844c889) (leaf 0x1328b4)))) (.fork (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x14e86c)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1021fc2f83f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11a804)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13a844))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 61 6 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 42 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x141852)) (leaf 0x19e3346588b)) (.fork (leaf 0xce19431823) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023f470881)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1025fd260)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x14b8e6)) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1ea1d439835) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e2bc53827) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x14c69128a)) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac2582b) (leaf 0x12589a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1422741081d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x10d613424)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1528f4)) (leaf 0x1d239464869)) (.fork (leaf 0x19a2444688b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xbcd722e2)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x12d653278))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 44 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 3 5 (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x13466127c)) (leaf 0x1722dc54839)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x184f022aa)) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15e27c4788b) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x15369f28e)) (leaf 0x1b235c63857)) (.fork (leaf 0xfa1b43582d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822844f899) (leaf 0x11161b434))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x14267d4f8)) (leaf 0x1be33c6584f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x79072)) (.fork (leaf 0x1b22644b889) (leaf 0x105e04406)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x14d8ea)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ee1dc33857) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xb1d5c2b6)) (.fork (leaf 0x15a2944682d) (leaf 0x121e3c272))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 37 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 60 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 46 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 41 6 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x13b66f280)) (leaf 0x1b234464889)) (.fork (leaf 0x1be17c2b84f) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2bd)) (leaf 0x1fa3ec798db)) (.fork (leaf 0x13a2644a893) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x15e6b5294)) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x128820))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x14968b514)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d21e434867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x13a2540e815)) (.fork (leaf 0x17a2844e81d) (leaf 0x10c611266)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x151872)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x11e23445883) (leaf 0x12c828))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xb9d6c236)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x13c848))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 39 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(start h 6 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 49 6 (by decide))⟩,(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(prev h 43 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(pinD h 56 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 2 6 (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1376674cc)) (leaf 0x1ca334648c5)) (.fork (leaf 0xc21742a81d) (leaf 0xc658523e))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x18bf102ae)) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14224446889) (leaf 0x12f8ae)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x149862)) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1de1bc35867) (leaf 0x12781e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xda1ac32863)) (.fork (leaf 0x1c22844e821) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x145e84506)) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21a433865) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12620c09803)) (.fork (leaf 0x13e2744d893) (leaf 0x109e0c264)))) (.fork (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x14f86e)) (leaf 0x1be33c4f85f)) (.fork (leaf 0x14624c41803) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xb5d64234)) (.fork (leaf 0x1622bc54831) (leaf 0x126645274))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 38 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 62 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(prev h 42 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 1 5 (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x13ee76282)) (leaf 0x1a23346288d)) (.fork (leaf 0xd619c31843) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x87)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1035ff260)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1626bd296)) (leaf 0x1f636c4d85b)) (.fork (leaf 0xfa1d42a835) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1622a452889) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x14d693524)) (leaf 0x1e636c69893)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xde19c17827)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x10e615428)))) (.fork (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1538f6)) (leaf 0x1de33c5786f)) (.fork (leaf 0x19a2744888d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x11d88a)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x12fe5827a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 40 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 50 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 44 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 4 1 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x2b562d7838095a7122c2a44ad18a9a08f4567c29d15912a161978a84959b04ec2a24acb8a9a09e42cf827c9563153414d8ab0959309e42a64a0991ce28244744ac78b1a04ea562c86503ee219a561c5250a4e2a52560c20b0b32081a55fc84110a12af644a8a07112d2ade4808ab69577108c2a54ab987fe150a505ca0b12152ade505890895572aac2a44ab589be08bc2a34ab3855e162c1544a878a8a04f42c48a86955f05f45574ab1846609e2557c4270a952a464e18a9113e52ab61af832c95232a444ef84409557074c2c981d49523270c5484aa99186099c4624aa791ea0b0c47b4aa589fe09e2551c45b0b621162550c4430b861102505c9051416241a54fc3770b720de254ec3eb07d227ba54dc59b04112a662a183ff0b7e0fda54bc3d10b7a0f4a54ac45f08c2156a549c9c714f227cc4ee8440952327744f94a8f93c227ca546c54708aa170c2294a8b884614642784a89827a1512543c1390a892a1623f83eb06c60cb2541c2590b2a096a53ac19514e92a062a1852907e929fe0fa81f113e129f62a785130b8e143a53dc0530292020a53cc46308ba27ca53bc499093627ca53ac19113d929ce0df81bd13d929c64918932942328443ea4a6f94221f4a536ca110fa129ae50887ce945328a437d4a6994521be2533ca290ded299651486f494c728a43794a1994321bb2530ca190dd5297e50c86e894bb28643734a5b94321b9250eca1d0d9d296650e86cc94af28743654a55943a1b22529ca1d0d8d294651886be949f287c3384a4d943e19ba525ca1f0cd9292650f866a948f28ac3274a25944a18fa522ca250c79289e51386309437289c317499f8c42267c50d86129487267c3074a418a760eba51fc53b060d28f628f833907dd28ee2a083d70b620f5251cc1c713d928de2a3829b146b060c0d34a17872a0e5c2ad496792ce27b2508c7cb13f61f32509c0f50a8128861a380590a85287636189f90d89286637086e3142b28541db80ad0a852856055854094471b442bd86d294531bbc50086f094671ac435785770d1528c6518869f0d5928c65188a33143e19cc51686651452195451286451446285450c8a1d1442284c5088931125e1752508ca110bc5284e50985f0944328842fd4a1d943a182250cca190c31285650a86289447288c31b4a33943e28b45158a25144e1a1c34486770ce2198433186590ca218fc3188a331436285c30886130c1a18044d085fe946718841ba861c9463287c5168a2b0d361a743458a2f0d0619c4331864f0c8e15bc3244a2f8d1619d42ba8676933f267c2fe89f50bfd267e50b8600943f199c4ff8668945b28ac5148652945728ac5168a1f1436285c31186250c3a1844309860d0c02267c2ff4a2d944e18ca515ca250c8128a65148a27144618d2514ca250c85289e31589fd0c59289631c89f70c75288e50a8a1f0c4d285650c8a150c2d286650e8a190c0d28765108a1d0bf128865108a23125e24b42e94a2394221782510ca130bdd287e50a8a1b0c29285650c8a150c09286650e8a190bed287650e8a1f125a24ac2e84a1f9422177a50eca130bd9286e50a8a170c05285650c8a150be9286650c8a1b125624a42e74a1b9422177250cca130bd5285e50a85f3142e286449389250b95286650885d8942f284c2f34a15942a285c49489270b99285e50885da942b17a4509c53d0bc9284629c85d6941f00242d5800a941b00242d4800a941700242d3800a941300242d2800a940f00242ce800a940b00242c8800a940700142b58006940300142b4800693ff00142b3800693fb00142b2800693f700042b1800293f300042b0800293ef00042af800293eb00042ae800293e714fc29d855693e314f429c855493df14ec29f855293db14e429e855093d7002c29b800893d3002c29a800893cf002c299800893cb14b400549e389ce002a4f0c431000d277e217800693bb10b400349db878e001a4ecc3c5000d275e1e1800693ab0f0400349d3877e001a4e8c3bd000d273e1dd8006939b0ee400349cb8742000a4e4c35b000d271e1ac8006938b0d5c00349c386aa001a4e0c353000d26fe1a88006937b0d3c00349bb869a001a4dcc34b000d26de1a48006936b0cac00149b38652000a4d8c325000d26be1918006935b0c8400349ab863e001a4d4c31d000d269e18d8006934b0c6400349a385e6000a4d0c2f10005267e1778002933b001c17680049337001c17580049333001c1748004932f001c1738004932b001c17280049327001c17180049323000c1708000931f000c16f8000931b000c16e80009317002416d800a93130b5c004498785aa00224c2c2d10011260e118800893030634002497f831600124bec189000925ee0c3800492f305cc000497782e200024bac16f000125ce0b6800892e305ac004496f816a00124b6c0b3000925ae058800492d302bc0024967812a00024b2c0930001258e032800492c3018c002495f80c200124aec05f0009256e02e800492b3016c0024957808600124aac0410009254e01f800492a300f4002494f804e00024a6c0250001252e0028023000d25260028021000d251e002801f000d2516002801d000d250e002801b000d25060028019000d24fe0008017000524f60008015000524ee0008013000524e60008011000524de000800f000524d6000800d0005) (q (ReplayFast.packedGroup 6 0x295c52c86dc9487299438b4a1b94ca1c52538c90f14e1282e4818a0a954f23cc5534b4b91e22d2a504c8d514112c164698a0894bf234452f4b1d91122c72593c887164d2af64428abd160a223a55ecabd11312c963f08b2494cf1f7c5334b318fba2cc2502c7db140928463d88a1094df1ebc5374a6d8f5a29b2535c7ab14d529163b78b218eb229563a58a5d8e6a294e3908a5b963e1c32531c6b516312c7e5808b1f14c6296c36a86b314a52c7e58f870096031a84523c6790d1929263068a489647182c5244a7194e22c8c523891896472c8c4904a7194e22c04523891696032c8c48f4a099412239458088dc941328244764a5f94be238c58088da94bf28244754b1d963a2c144494b1d957a2272593cb27160a2242593cabd11352c965928b27163a1fb2593cb270ff12c96592880494cf299c52f8b1d0fd5297e59387f694cf2c944014b319662299c58e87e894cf2c9c3fa4b31964a2002502ca0516622c743f34b31964e1fca502cb250ffd28465088a0516621ef2502ca050f9129be5378a6716621eea533ca050f8d29b65368a6716621ee2533ca050f8929ae5358a6716621eda533ca050f8529965328a6714ae1b6452f4a65963e1c1258ccb1914ca297452a86d696332c7c3814a4994922c645908a451436290c5944bb991be0a7c47049678a9a151413e828301a6259a5dbc545018a28c259fc217167d2ed610b85490a322cfa5d9c9f7009601125d8cab5095a08324fcc9f9019602a404b4aad93ee2ab25d7c54f0a3613ac2864bad87be03fc35886af0726022c5994bab83d216540f54ba98a8a2b342c1813e95472a8c2a34ba793fe019a5d2c2a90a9d2e8e1fe854297430fe42a14b9f87f6150a5cec1cf0a9127ee4fd8418973713cc2a54b9988a6151a506ca0d05a52e5e4ff835c972b12242a44b9393f605d25c8c9fd064d281e50384e8971f115c2a34b8d849a152a5c5c9f9012d2e260e88548970f074c2a44b8583ae15225c1c1d50a912e064fb804496ff27d40144b7d81ee15025bdc24f0a952de650080b696ef0a042a64b7584f615325b9c27f0a992dc613e854c96df27e41d14b6d850615325b5c4f50a952da60d4854696cf069c2a34b658a1e153a5b1c50b0a9d2d86277854a96bf14442a74b5d8a1a153a596c2ab0a9d28964fb832c941f283c16c4a998a86100c54c4a5794ae289435c86bb14661a7c351868f165a2d6e33a80730ced289634f8a2496b3065c0cf89ec96af0874261820a96ab1cc41ee873296a706d453f81d895172a2c2a54b51847627b25a7ca0f05b12d36140854c96532ca430f4a25944a1a9a553caa711f52d2e55388f896432c843254b199632196a5a4c0c1018e28e25a3c549084613442434b458a9a0a2c119827a96870f4c2a04b1780ea043c58b4b41824215f40924b3f8a92087459ec42309152cee41281ab104d2c5e4fb81bf162d2ce63c084070f052cde2a6828b053e08cc1404b3590ca12744334b3387c6041c4f98a0313e12cc63da8a2b0f652cbe3c6878f0f021e0c3ba858f0ed9267e4128465104d29461fa8542945f081c2b9820e943f060c12e4b1394f22c4c4f94a2d836a0832540c543068a2a02515c54502be105c2a14a318a8a052c5664a4d822e04544f64a4f868a0dda559cab30a9d28760628acc936326ac4d88440943327d417a4a2983e607bc2ac4a23904a06bc4134b2b9656288c5148a1914b21b7c50e8a4f149a28c45158a2d143e1afc3608a2f14a219d435780790c8d2946327866314a219dc35883730cb12946338865f0cde1a1434b869f0d512936526867f14a228cc3494a4f94a228cc52786970d5628c43604a23963e1c22595c71b0e322cac511870a9657296436d8a6114d2289e58f870694b329645138a250d562cac5278698944f1af4512869f0d4d289659586950d2628bc596ca4b0cf52cae5258a4d0d01292e5258b2b165a28945138b29133d2cb6590864c96572c6432e4b299652186c18b861c9653151c594861d062a186a594c5410c3a00ec30d4a058f7e28143e04b278fde280c3f84b258ff62c943fd819d0ff92c962a384390ff92c164458ab511192c06580854b11b213f446b4b0191ae2b9c46c4aa7954e23dc58088f4954f152c55388f7160a23d2553caa70a9d291e4898a0d12292c8e48d8a0f1239293e5268685149e2c645168660949b29345918b21148d2c8e58c865e9643191c02a8648963f1bf437f80c90a992c763f281850fc52c6e3c081370f052c6632b8a210cb12c5e0268044962b10f426482f908852a762a785130a2a11f454e4b13883a112a588c405080629e2587c543067a0de44e283fa961b230c13588c4938f26f44e38378961712142a44b0982121562572c541082a0ed45724b078a9e142c2e285129473070c51c4b0585662c0e580854a93a70ab42a749cd8a8227344e983d29603147415b854e95ff0dec4dc8afd870e27ca57dc54b051608e41264af984c609944f84af780d201b44f64af5850e0a3c2ac4af388d611b44f94af18a92108c26184710a322bba4dcc37b13720dda577c4870a912bb6278854a95d7014c03f4ae9894a129c4f94ae7851a1532572c3d10a812b8e0bf826304ba15fc12b4ae189a613642ad4adf887627ba553c8f511ee2a9c290854895bb10442ad4adb8e6e1d3256cc78102561e0a56bc33d07f5) (ReplayFast.packedGroup 6 0x314c5918a450f39299e6278a669783313c5e04a2798a6289a532cc5314c9298e5918c5314c5290e6298a4297c3314c5918be09643314c5918b20963f2c8c6298b1e97a72c8c6298a450f31294e6298b2314a5296e6298b2314b529866298b2314c129766298b2314ba1dda52cca5714b12c165dc8b0494132ee45044a5f9772297a651cca317a52f466518bd0964f31445934b1d98a221fc58e4cc99946228a663cca311492abe2128aaf0a91255e072895701d53316062854c9987034406989ec99832b643c64cbf88ea11dc4f74aab8a9206d453f8aaa997b1e0409a8782945b085c5164cbb8a8a05245d44cb98a92085c5554cb7919222dc45c4cb59186324c4624cb385220314658cb750b422dc2657c14f00fd32b6029805515dd32ae0278129024932a6219843713dd329e0e1859b18362d5a652c1931657086454dca9b0415295e6298a57165631ac38e4b2b944e2caa651c54d113e090c4504c538da2028c3694bb997721532627cc4f18a61522512c3650686289250cc367061e2862650c06d029600b403f4c9f96aa1c2a64ec18319370a6c1294c99805a0a2c05080e4992f01c461c4c95818626ba649c4f909ee27ca648cc0718b1323e10b8210991b106c57649a1936a26844f74c8b86ca0d9c4f74c89839a072c04149af805a2dfa4d4c9a9135e0de24d3c37d134e0dda643c529059e07b2642c3890716156a57fc9f306162bfa641c385067a0df2640c02b006e2dfa556c34315592b9e27e8ae70a9531f61858c7c98ff00bc5bf4c7d868a2a7a54bca970a81273e4e78b42939b15342a28071139a2eda541caf9150530fe02b8c3e98f70e441c7855a939b151408589cc989b15140a580c515112d162a680c505162dd24e6c9cd168a313263cc19918ef08a45174b458a9a151403880c5168a06840d18c58968b08245a282170a9614642a449cd8a9a15144e681a10346316263ac96f13e131ce53c89f3083e112a4e6c54500e2082410c8bf9042e152451782290a8e31342a1854d018a2b245ba829f0516152c5da8423168e13f44e189ad139a2c4a638c29f171d29260d689f096330f644f949bf937e26dc1bc4ad78f02103c3c14b118a8629e45888ad694670d0c5284a6194c228cc58c4b23964600d45244c6f90162072636c8c309f223124aac08312aa01fa635c73101f21cca634c86503fe219a633c8ad1171319639883e30e6531263ab875e95332a642a149cd8a9a307c2a083b3062627345a189d9189203142a58b75084613f45b04c638f02104c3c14ae990ca2ba44334c6181422dea62fcb9f139e294262ecad313862bba54cc3b31531316e152854098b3043408789ec954b2a945a14c578e620f7c3994c55916e2aa45ea88bb118e30d2629c7d7155e1f62628c88117f2220a627c7d7084a1f624e4c9c9173d30ce1308c32974b14a41a28a81139e2e7a626c54f189a0b2c5d24c4d8a9e04442a24c4b8a8e2ad41898b8e989315340628b44988f1ac43578c45811602344f84b6f96de27ba621c9f314ee10a424b4c4190ba21b261fc047170130f64368878987700e460049a5935626941bc4c39842e082261bc0cd0a8130d65828a5f14162d2c5348ab714e130ce12f8558986300d45504c2f880a27ca5cbc405172d30b63af8774985711142e08446983f153414e8c1e985313741a2831306ed309e57689d516d530962a183b308062e8a4edc9db13a22e8a611c423135b110c4d6844a98431524211852315dd307e2a680cd15912c0e1628b02983b15242918b46983701ac03789ec9833150c5d18b9f07660cf453c4c17806202340404c1581ce15e40764c13817a2b3a5ccc29f05362e62608c0d101a628e25f8ca79081a2fc2607c091011e1562606c33d070a0e0a605c0c113d930260ad814094330bec50c4c07805a2baa5ffc06b17fd2fbe2a483330a4615242118bee980b0524038810b0281300e087810d17ed2d4611c8b5095d7053c5754c01805a01bc05d8b7e972706045c94bff829e012c03f4bfd82f62e4a5fdc05317392fe611184d10a912fde0d081a313d92fd62d680350996130c03f80530a912fce27584ed13dd2fc654a840914f127ee275842b13f52fbe2a484c315dd2fb6423885a97d7211c42b4be9905220ea5f3c80910352816404881e94d729ac5024be58f0a1e625f1c7850f392f8652e877097bf1d6c3b84bdd8eb61dda529ca530e99298e5318728954f1c3c3944b1f94c61c8a52ac70f0e4529165908a450f0d2c8652e8b210ee5297652e8a550eb929765298a5d0e9d294e52d8a530e71296e5318a5b0e49298e5318b1f0e212a1655a84e096670f7c07f8b3293ef27dc19d8a84948f13941844b018a5612aa525c16902cd29865308a4a963329843518b1916021ada531ca6114c6291c3524a0994122a9a582cb05154d2f6e46088cc97b322fc4664bd79182232a5eac8bf11952f4e45388b497a3229c4594bcf90fa2c725e6c86110e52f2e4318870979321844384bc79082214a5e2c82310652f0e411883497832c944094a118f4628425dfc7a514212ef63bf879097771df43c84b298efe1e4a52cc7550ecd2cae595874494af2cac3a14a4b8d46298a530ca61149619f2530c6790d2129c64868a7094d324344884a4394861cb2513ca430e552cae5218b2b0e5d299653287129487290c5138a6914c2))) (q (q (ReplayFast.packedGroup 6 0x2f7a65bc86510ce31a465b499b867a266a6cbc80d103932de2538cb69b2b21646c9c82b1afa2122577c51915dd364662a8a0319d935c6398873319a227fc57e4cf78ec21dac67b87751ae1363e3cd8a429b1b2b6c3b08774930307b44ae89809b170bfc2224d898846146462e4c939186324c4624d8793c22b4a6c2cb3b100d360e10d8a0c9b03086c2ac4d3197ce34c26a5c2251a952bfe38e8aff0a8135fe6ad8acd028e15125f4cab519052bfe58f8afe94b7055c0a04d75867235d263fcc7f16fe0c14267842308852d6e63489f1149321940fd886695ff2b6c64f8d5c9907320c57f4cdd90ca219c6348cdd15d12ab61988aac95df108c5774afd87be0f8c4f9499b9336266457e83810b5e320a62ac7811abe1e0a4e7c09917152ace0e28ab293af275c4e74ab78a8a050c0ac8a8896972d2c55b4bb9960614645c64d619ac2313c5dc8c55149135766ae8b5b14b52f3e6b08bce9a6334c45f44b2396b635745914bc79a622f1a55fcd31157d298e5ad8a6297c32d6c6ae8be096432d6c6ae8b20963f2d6c58f4bd396b635745e94a5396b635745294a6196b6298256dcd5d15b529766ae8b5b14b929666ae8a5894af357452b87550ed1282e6b08a0a956f358455b4d7d9a6220f26bdcd5d0ea535e66ae87509aef34c441f4b8180ae01245c04d75899e308256acad506f930be2018c2e9ae72b643b54c939a7a27fc6494d718f161d5c5ef4d6f8a32014c2a44d6d9a7a0952592c3a7164935ae096855897c72f8c5214d3f813634fa6b4c4db199925b61238249173925be4b7896d01d9359e2118d4e9acb028469f4d63902e340c40c4d6191fa0b3c47f4b2f8ef62cba579ca7915e6151c14d8199030608a45b44d5f826a04c44f84d5d8e8e356c3a44cc18a861db43bc8cc09ab7044c2a24d5980e208641044d5799ca22ea605c0c718152f965f28a6a9aab2b9c5b84a4596b629125b7c7610eea2dba6a9cceb104131862a5828b18c135462a4820b040e13440e48ad29a9f15242618ad2943310f450c4d4d814602845764d4b8426082a6a4c545028e15140888a1c996f07ec2528cb69a8f00d401984489a8b290c3c4879a94db06dc4f64a43948629b2535ca4314d529be5218a6e977f290c5df4a119486284267dc36119f532de65b89f098e30a6c6384ce98062041c6744b738a9a08cc1458b7292bb07b44ae81e29a8702840a38c59009a047a6a0cb3510a931263c68b2f16723122615ca7916260c0461549c39386120c24089de9a7f0b0408f4d3d84e209cc4f84d3b8486153269cc54d052203145ba4d37904a11a44134b6f95b21e22524c8a91159337e1398cde985310546144a23904a209c5118a48931f280c4f94cdf84e2337a64dcc9b053625ae4b5825c998f331c52a498d931a263c1e483a5076a2dba69ac82515e6209a521c7a902a61e9a651cca3148634cc3934a4394861cfa699c7310e661c7c2c3871c9a6320e40e4883696df2fcc5b74cc5998a1512697cb030a322e1a696c393073227ca695c035029e03b25fac44717ea112a694ca2b150d349e06681409a4b1514038814b158f15145638a889a4715140a38c5915993486664886910d62cd442a8bea9a3f15140a48af7159934762a2814900e22b32594c54506d22ca2652c0711949342611f82411a11346e0918571024934663c081310f052e162a48b830ae22e1268bc2bf1419345653f81e6965305245664bbd977a2ca43c087830ef21db42c7876a964b152c28d8aec9663130c23884c093f3026c4fc4cc78d3e2d6c5304c5198a2331a58ecb1d198d2f4658e8bd094db29b45984a27944e1cfa651ca430e81331e6638ca2989f331c4584a6794ce313c59288149a27299c4084ceb94ce203a593c87b164d342603a8d0898b70a8c2a384ff18b5300e0a48c03023d30260a48071019a30225fdc54905822fea50cc3cb143132be17c82fd195d32ce659854c974b2e942a14c4b8452312a609cc130a9927ee23d89fa97fb08d40c08bfc94f7085c53d4b0d918623145868cea992b01b464a4aa798a62a9a688c23f048227b2687c5190a9d34365f98b649a1721e45934d0980ee27b2683c071010d2e0603a8b8092c731445e84a5b94b6294c56d8c6b0e39332e66583150a812af64348cc9999221dc55e495f92be258c0904b1987b62c6261ecc3d164d34164cf85469a0720942cb882695bf10f456f4d018a8e136c67fc313171d33f626d837699f7136c26284c097432e7c2dd8ba099f3067421c854699ef150c3b58b390eea1e22671c29d04b216546714cf58066053c03e4c07842e01bc6034cf38a960ea45764b2f8f1e2cbc3b5877499e308fc5c94cef93da2bdc5bf4ced95ae318c4f94ceb84de1562674c14b01cd339e08081050ab1339666388ae99c70a7412d4ce181462d8266fcc9313fa27c266ec9fd03f627c266dc09919b3053c08f4c8d8a9627bc5f98c8c99af027c132825099ab151c4cf882a93bf112c4d689df13e531362a280711899334e0da80710452323a668c7310e6603fc08389f095fb0e1457e4ccf86f616d41bf4ccd86260dea4c0c98113e1332e01d83170a8d291634f8a60943729cc61c4c35856a2e7265bca0113e52ee65dc88bd17b632dc61a4c55977231525e7cbb9186931466288bce957b314455e4c5398a6286a535cc4f14d52cc66278b309647) (ReplayFast.packedGroup 6 0x130c2a5851909f6359c6c489ca999321ac6644afb8a96028457d4cc18ebe33043bd8c4896fb332c1898b7c99db0ae46764a5d948a314c3938da50ec229746d58ada9baf090411f8c1a9bab2b9c5454dd3884613ec6bd8aa105f632fa6e8c4d1042e37225edc54d017a0a5c4eac28716e12bb65768b6b13aa2c4a6dbc54d047e304a590cb211b6d2dbe26e833f092d26860258cd893f3153411989f917ee307a5f1c40b17e135ce2a68233053a2dda5c9c80717252fbe2a4847317dd2c8e60d8217036a082265dc545021e32ea6d7cd5b197532660a78c9895b7291462987271b4a295456d8daf0eae2c845918d7317c5284e68c8db49b070a240aa8d8299b3028466c4b7d96fa284a4c1cabf179125ce60d82089397108c28c89cb13be0bec5f98cf296fb25c45be4dc1899e0c0c5504d7b8a9613ec1d284ed151533b608e8133025e27c252fc8cf14bd33ae18084409a6f08a41084c7788e2072463b4bc3902e151c5e28bc3104a209c69b882108ce33ac6768b3f8f1229ba4c7c40f131e357a5e3cceb178d31fe1c6808696a70d145cf4dcd842608941064d2798b2349a572c29f0a9935866b0829d0a992f864178d7697a72f4c5f08b3917c9272e21184429727151c40b899f1a6130a66318cbd1665316e26782f9154135866b0898d0a9935866b08547053615326b0cd610b4215326b0cd610a9e150c2a280710a9a2edc062847508ee316c2a08c2905160c4c5c94d398a9a29d469c4b938a9a152c087810d17ee2dd45c98ae713ea2fcc4f78a8b13962b9259dc54710322cec6d84d618a9a35842a5828b0b4215140628071168a335c0d18d229ac3153414d8d611b9a16845a98c5b18fe09d42c0854f0a3215146d98071172632546658a9b167e12342478a8c98ff15140388c298a9a15145db80c5021e04345fb8b7496a715346b085411b9a0a6c2d0854500e203145a985430a9e1514062854700e235fc294851916be12fc6144b538a960a2c5a28cd70346348a6e5c5450296031464c8d2299af068411c8b749a3f316468f4d619ac215342a280c50b42335c2a6829b0a8e35840da85a11b9610d42618545018a01c4626821708462d4c5738275157636746788c8f156a2bac691836d06d633dc63f4b538a9a151406285a11b662dd40d081a318b1335e66b854a9ac315342a285a11ac2201c4678b530a9a0a2c2a584231b9a153c28c8275051e2b9c2a2814b018a0a6c2a38299052616842a08c4d00e228ac6bd84c3086a2bc46b38abb1b123674538805506e201fc6e084ed09d608041018973130626845d58a2119f935ee2a68dcd0a860a2c2a5854f0a8a03140388c4d0a3222a413a828f0296210c14d8547133e1e5c40b82990526168447788550e16299438e87270a821dac6518a5710ea2a6c2688b3f168e2aec01a8dc112e6260c522886514aa35e43b28779177a31245348da7178a35ea5a9c5450a9a03142d08b750a9a151406280710342068c6914cfd862633f26bdcceb1af5335e1458217029e0b04050805319ae255c5a94d61832634e26bdc821105e35ec42e8abf116e2f244b18d611016363c5b7886d15b6342c398873318ca339408388bb19262f6a6c1c2bd1b052ae619e8ab89b9f0f8c5a14db797c636dc5914dc180aa021c04284d11b8137364c6854c9b9715146268c97145633e44e64dc998ba277c5694dc793ae2e8a593c869164d37162a280c51a49344e68988209b8721ac5934b3189da13ac5984dc186e237026dfc5430766100c6df498d8a8a03144c64dc195762dd24e7c0c1139d29c6573829105162dac57689d513bd282e5058a709b7f2ae42db8c249a5b1ac469686ae965b168c5964a6b94c229525e3c82114cf20bc6bd4d61904220bc6bb8bc91ac1303e3588c0f0d5d358640e8d7b1b3e21746b04daf8eae1d7c5ee8dae9ad7217c4364b958e62040c3994bd38eae2c845f28d7317a5353e2618d4f0b662e5258dc7810f062c6c6b54b3396661cc266fc8c319be231257ec73115fa1cca6a1c93d126a350a4c6c545022234724c8c99107d226324fcc237021a27e25dfcbbf14cd28465088a6697832efc5e04a6994222f02505ca0b14d135de6bb8bc69aa335dc4274d7b9aee2132513ca271af5328e6518d7a94df1e845374d798e7a35e2560cac11aa12cc621a8b3095df2bbc2a44d899b12152255dc29115ce0a2c55d8aa09813042c6044d759aea152267bcccb14560dea5fec1b717f929060518a409b5736ac67b4b6f96de33da60ec217183936d635886af1b6a311a5e9cbd314d5290e3c48be2987b217c61e4dab9b562dba591cb2314852f3e56d8bdc97b72f6c5e74dbd81d615b40744d7d905a35f26d5cdb70f11260e4c18daa9b7729e46804db999962e3a6dbcb390ed936d65018d2c982b305407680a315d9335662788ba979f231c5e74ccf8616333a518c54515ee28c2681cd7d1a0633526d9c54500e228c26d8c81d1b3d36be67b8ad90f112cc626d8c8b166136b6432886703f236ae0fe85589567153c1658ab29b531c7c079871c9ac321b44248d0b10b22c7455e8d609b4f1e7c5374b93821a316451c8b929a7b230c69e88c49b4b1cec6bc4da398ca33b26d0cc59139d2cce59987329b3f20ac6be4b2b831e2caa6cec0350066110a673c84910b12d6e432886716b607f40fc8ce69b372b6c3b04d9995b6)) (q (ReplayFast.packedGroup 6 0x385c5e78c9f148928762a281471439385e7158c28981b30346dd4dcf8a820c346e74c298ed61dd42a18d451852385a6fecc531bf936c66d88ce69ca32d2c5054c3f80e231644f68a39187d2cee59d8db097532ad426d8a2c9907136c1b08c82949b078442a4a17942e27ca719c33d1c652b462a280710a9a033456881a3034229340a48ba89c9f31ac6fc4a6398d6298a726cb4b1415392e4568e4a97af205c2a3899f1789313e6278bd699cb33945eb4e4b99ca22f2553c85f10dd2f3642e8bcc977721744374bdd97ba2eea52bca5717752ef65ee8bbc9abb295c5de4b0591de2c12504c8ef14112d2e4778b4a9adb0b3c6b64da1926e36825a7c299169d35ce05e8d7295732ae42a14e1f9c3e153261acc350a9132c6658854c948b29146ae4a0d851e2832522ca45154d369661f89ec94c7298c6d24e49957e2f2a6d8c8071b61391e5f98b249c8b151c26e8a8c9c8734ec5644c0f981e09a46234d8b8992362a720cae716ed38fe59f8bc69c7b15242388d7499f711c467d4b4f859a2d3a607cc4704da303a5e3c8070a8e205c4cf8bc69b63202c6d84e39902e151c6898e3894471dd45538e351b352cee406881d167538163c18e050f01252e4a58949144538ee4c989951a6925064a08943144538e64cf8a669c1b153414e82331c1938de5c98bea9573101455c4e3596ce36d2719cc7b06f92f3e5e78e2a9afb35f44244e138e4e384a6a8cd9f1aa138c66cd8bce9c3b366470e49fb886627ea717c9ed18163262716cd49160d38ae56c8d449c531d5c70b4e2785920b1c2ac4e25966a215442c4c3580a630d2711c29d150538864e087571981262e4c5854a9c3f0a2c70f4bfb97f6152270fc0c7196128164068a049a0b2f4c5c94a6d837629b24fdc41b13f5288e5118d049bfb29146fe870a97e31c745f84e1d948631ba6bcc54d17ee2d12575c21715d52c4e228844d08952b7653c8add162529165228da51af234cc52a4e1b871a2b5270ccbe519a2366270bcbcf1a8a363c70acad917192fee10b8bfa9c2731ac6d24e1198d63662707c4230986112a5c6c76b1b3129865308da51af234cc5354bf192fa1c9c6bc8dfd0e1629aa681caa71b361c2c5aa8d0294b329645f84a6392fa298a6a8c8311aa135de4188d7694df1e2c5374d8f8f16363a513ca270ec52c86513876494af289c52b4ca399461d8a5eecca314ad35766ae8bdc954f35743b04a45948a2a9a629ca4518a529865308aa696e32dc42a64c5d98ba1522529ca5316413836706854c981b0d846064cd38332334a508c1990a9927564ea854c973b14645ce4d1782aa345a556c4771559274e69d89d29a0f0e346834bf1977a2fc26ffc14b1bfd2fc65f88a1092fb298462949c18a861dac59c8a3696b72d6c07d80fd1b5935262a68d4900e215126decbf901052dc61488b7099b7014c66d4d2b9a562aec6de49b7936e27045cf4b7b96f625f45c64e0d851602f45a64e0b8e621ccc4a28c9307c6340e635854096772cec6818d9e97cf309c6e44d63856a08f41584d7d9b3e35f46b18be69c13150c20a83b5150133f61b2834319f9293e26b8a4e955b0fac5564a0d857e054410a8a0c97fb06845fe4e078a9a064c6594e05881e04ac2a149d5852a275251ac547045228d25d9cc5917652d4e2948b529c0734ec6094e019ac20a12606c415181937fe0628ac696e3302c5b84c0d8626136c6064dfd8a821c745aa8df897e333046d34b6f89362dba5efc2930532156257fcaff17bd2b7617b8444964b2c942a54973842e25ca52aca4514a927a6230845f13d22b745f84ad795ae318c6c5ca791b1631ca6fdcbf7145d37e63938da4946f1de43c6498192a626026d8c547102e267c6d84a4f882a293a4a6c547048234445ac894d146d37de398873307c20f942ad4df59a762dd25cecb031ade2e7251fc22d0ab1291e1d88a47147d37ce2a6829b03322b226f8c0dd0e1537be665837a9bdb022c028807c97d308a45f48546931713ec5b04d178442345a4dfcab509b608324e3c9c7137e2c2a62ecc5d15a6128c4f94deb9bd6262c51581649bd728ac0b149bb974626ec5284b378a9a031459b4de98626271a6f3ccf916e9379662c8d1c9bc715345ac8ac897c705fc0f881e69b572dac5738daa9557152410b8aaa951328ac5444d59832635626b9c28b1ae52a0e1198a8294f701c453d49d39ab6274a647c1b5191d274e1538b62965b153c59689d294bb15341208ac89567153c11e8ab29bb7376c2254a8f8456283a6eecddd151d32ae085814919552b6e56c8c630a852bb663c8546944f289c3988ca314ca1c2c2c28732947f00d451f49ad935a2bb26e8c2191ba1349e0388d2696432c8456d4a5394a629726eac28b1ba927a64f48be299af335c2a64ba19742150a61dc19b1875263e209898e976308745d84cff99fe151a4a2c945128233425b3c94b128e33424abc03500fd353e6a7854896f72dec4ab80ea92a72da44a98b669bc31534564858116d9377e2a68b5d159f34ec5674c7599f2312257dc54b0582152c0bd8afa9a2f0a3c68b4b9188c62e424abc95718e937760cc85469bb716b42234d278292349a6ecc51b16c92a3e2a38229146d33ce6798a8f16d536ae05e8b7098932b9c5ba49cb818a1512662ccc516e936ee2a384351b7525ae4b582529937060c64d4d678a92) (ReplayFast.packedGroup 6 0x29ac6c68d4518de38246a88875164e21646c98d9f108a2e4c5e9868b06c2333451e4b438a8e15041898ba916862a3467481851a2933361b78ccc938327042a680c5051608cc5a680710a8e085c4e88bb71ab637fc6908ad10a82052c5448313175231c45cc8af3162206144ff833d15720b3c1bc8a9f142a095c60b8af8938301c42a68217018a27042a68071018a27ec0d081a31a4527ee568854100e215342a38ba91c0e085c4e881b50a9627ec5c68a79062631c45db80c51bc2355411f8d8b1921270654d81a10346348a5c6ce07100e205c3cb854d00e237fc568871d0d3e2e344e08da71aa628643858a6b17e2151c2a083131152152c4cf8d2116721dac52b8a69178a2edc6ad88b7018a052c54489931bd226e419e8ab9172e0de41da868b182e288c6498d451c1221d425d8c8b097e2eba4fdc54715a21504189854f0a9a01c45db8d5b1bfe3484062814b151214a44fd8e57149e2a8c6ec89cc943301c42a680c514320a2c1198b4519ae068c6914a198a8e381c50c854d00e203140a58a890a9e152c5f78c1d0342068c6914a1980e2153410b8ad11a4203142a08a1904662ff45a281a31a4528662a3854d0a9e03142a583ad0a36286454d81a10346348a4e8ccf9086a2a6a4cecc6f17b3151c4cf8983178e31045ec4aa387ce14a424a8345154626745794b2194ca37e459049d998da38745454c1d95a2150418985490846147c2a6807119622a6c5738c1d0756309c5b08d3b13b227445524c1d97f22b442a083130a92108c28f8071183a072423a8477040e2c9455a8437138e2b7260ecbf90a92108c28f8c1d1b920ccc7234b2597e62c944f74d95805a3442723c4371c8e32a2690c54d0a8601c46ff4c2f9882342c6174a1798f6285a553c05506e2255a5e5ce0518da35146378a679086299c5e5854897db210c2a48bed154e342c6288d2119a92f2e5e58d931b2a2adc59a8c3c94770e6c6b44b198a822c644f989d11475366e1a2852918852f3e5748cb51ae930be45b8c2e97772154421854918822eec5e78cb696432c846638d9a97df2fbc2a54b7b8a960a2c0508b7b18c130be2a588ab15522ada511ca2318ae3632704c8070a8e205c4cf8e089bc7378c2a64b2d8a9e0ad40888b2c9333356c5db4e419c8231246b0c9751ac138266378d94949f150c5278e09191526764ce8999132a10546174a1f8536287a6f1c29b1bc52fbe5f78ade9467150c20a8a3293bf277c6a74d9590aa35445f08ab71a1634245dd88431b2935d66208a8b9a162ade4b18ce495a32b442a78ab70a9a03340388d1d197604640868bf70a9a152428f80cd053a27e460f8d550a9634ec6888423151627d459283ed1aea32fc5a38ca0964f2eec5934e4b8a9a0a3c1438dad161a392a56fc54908e235ec56f8d669ad735ac7128aa6956f15340668ab70342068c6f24ab7956e01c410b8a9a956f153462681611c1a152c6e28543019a01c455b8bb71c0e052c568854f1b5e085c66981b50a8e014c50689cf1976046c5fb8bdb1b6e28a46488cfb170d38d658f8e349433105467e854b09f6264450c8c8c9bb334ec6ec4a238d3e29845114e358d3e366471a8e109bb3153c2948dd8964f2c9c5e88ce59aae33945e6494b9b26252c5f24bd99a16364c5ec4bcd979a28247284e4b957a392c6274bd990b22af458e8cd49c9b2f345a54c4f989e393266accd517b22c145058b4b179a297c72a8c669c9b2c145e68e4c9abb355c5e64c5398a635726c7ca271ab9314e6298b20971b384c5904e2b9c6238ac5c68d8e9297252c4a08c549c3b31045dd886510ce31a442c84a7166638746c949e78eda150c56c8bdc9afb1dac6164a05940a35f25e5cbcb1a8235da59dc817167530be61789f307661002681c7571a0527ae4f589e719092e060e3810f1701368649f80bf1b41314e6298e4f1bf9384e5f8897d1c25297e4648a5e9413231c5044bcd918e297a582c8cf16092f865f08bcc9aef35dc5e64abf957e2f325e4cbe117912f2e6bb8bca9b37366c5974d9f9b3e212a681cd03185138a66818e289cb7396c2a64e119c222bfa681ca631a052efe5df8bd693cb29645eb4b098e621ccc5ca8b089bb3153c1f38dd894c7298c6fe4dab928e250c0528e22939f0904054810d139d2d3e0b08b4e990b321426a8a06981b30342a34d8b886a362a5cbc33d172d342642a8ac5188133ee238829d017a1464211843509920d8467d84db0a5e14c45fb8e0d1a12380c6aa8dab17ea34a44d68b6513ca11847194e2998d638a26d5c4230a3236aa51aca351a2139662a78e5916c5397658b8bf69cb70a6c1198de09ac7337c4c98d629cb317245af4b3d8a92146459e4d099a12304a6bac549197e35d25cbc335070a2e5a72bc543068210145d04ce785fe339a72acaa91151394e5628d6a9717026c0868b8a9ae735cc2a64b5396a6150a673c3871721333e1c38cce97230c2c5c84c9f828e02e40764a358a8e0a8401c819b146938267048542979f21644a08d9296e7153414d8b729c130fa47044c63958a318c2a44e198eae31a45248e1918c7381468c8cdc9c171d5c7058d991486318c65e8cde9c2b2cfc70a8a6e96772cec4244b4f84562d3a716cbf31c59370621184fb1b81385e59f8cbd167e29bc6318b331b31358e3ab8e0b196a366456d8be49c4f389c6b14c299852)))) (q (q (q (ReplayFast.packedGroup 6 0x3144ec8cb1051622a42a08b3110ea32bc4218e07100e2acc3ab871d1b1e2f044cf852910aa152c14380711536086c6a589bf140a22dc55f869f14d52afe40b8bc50a9a0314703807115662cfc5e38abf12c632dc4a18e170ed6042c6028a5b02ba36b45868d7493b315142a680c5034606846f24e17900e2f0c40b87571c2e2f1c55f899d18c6276466e499d978e205c4ce8c411c162a2a598c545195e26fc707ce07098611c42a68435018a01c45db810d021e2fdc658828b15ce2aec2a58e0f087e14645f38503166132be4df854d0a8a01c40a48053042e381c0628d2913a232bc2a68545018a06d44cd854d137e15146b9854b084614644e7829d042e01c470389d1018a34a465d8bf71c0635546ef8c271bb61174641499b992e068c0d08de4995f15046578545018a068c0d08de4995f2a6c65884c319fa0a2c5738abb0a96383c657843f12ae14645f98361133626b24dfc54515660524038854900a6085c2a681b5137e2f442a08415062629a434f8bf11c1a38e43ab80c50f2e34946be4bd18a92085c29481b50a9a151403882cf137e033414e8d291c0e35cc4e7854b17a21c7c1898ac5153e288419e8b1717c62fdc6eb8d55170a362c64981f514023202562c5290a922b1442a88450a8a153434f897d15661d5c6518bbd1c1a334c604876b029201c40298217036a26fc0668d2917a21c7c1898a69146e2efc4c18e07178e34246b988a9139e281445b89551942324c43a8c971a16068455b8c3f1a79320664089f0992715342a28d730a9601c42a480cd036a324c6478c1f1b6e2e1468881db17652f4629485491c1a21142a6854519a6381c5e38d09042e01c46b988a90a962acc0668d2918121dac71c869f12fa1d5c6518bbd036a26fc5628a0510aa22dc7098cc1185a2efc4c18bd112da085c029807102921e0c65e8adb14d20fc466f830b19ca36446858955006221d41b08e1b010d25b63cb8d4494d31e0c1f88379153e29ec4aa83991b2138362a28ab30eae1a7c4be8ca31c1a151455980710a9a29a40668d2918121dac3ab869f12fa328c10b81b5137e0c4c4b68cc1146e1e0c7028d1907e236d454f868b14c525b63cb8da69c1b1c7c7098cc10f2e369a534cab30eae1a7c4be8ca317e233043cb8da6992706842a281a31bc938e6294854d0a8a15246698817158a21145598757140a215445b8e39133e324c4038c6f1b2621645348c930a92085c2a6854500e214a44e881b51566014c6698ac5108a05243ab8a0510aa22dc34f897d19462ef47068545018a1532706cd291c1a25b44548c550a8a15340d181a11bc931566588ae7170a07d40f88c550d3e25f4559875719462ef426d854d06c2266c2648ccf15ae32d45938983177e330451b8bf517e131564aa8c55158e1daa534c875133a1a7c4be8ca3177a1e5c5344bf598121daa5c2c54519622b9c2a48071191e06d44b681491a52324c10b89d100a616fc6978b85155e2fd422e8ddf06c2132458a8be91542309c1b88507144a2fca6efc54500e232c4573821713a205245fa8d2900a628142df8a7b12ae2a8425884b3095e131c6ef8ac31476150262acd3d18aa2c9c4c18a37177d25b62a482171566014c2a6896d17f60b04658824b180538364be8ca3177a152c4558aa9164e260c5df8cc11c1a2fc2649ce070a89304e40b899c9baf153461c8dd7182532060d180cf190132de65b8c931aad2f765ee8bbd16721d5c651499d900e2f144ce4b499bee2d240a7845f099a1cc439983e518ae13544f58a0718f6285c1ce8b33083a013c56982171bda33d46a380d518e92d2624f84a115f930c613b8a9a99eb053c03e8cf51861396e2a48e5b18f20a6c63b854b0386071c5a48de114ba35545b884231a76329c5f34d7d9afa3512502ca050a8938662a58afb1c5d332642a8abd1992386471b4a0580e239362a681111439355e6208bd51a162c146ab8e4d1415365e6cb8a051b0a364a5d8ccff1762112a52dc14514b52ace559898d0a9a066472d898d0a9a334c2a4819918ee08a4038854b17b234ec5e78cb11baa2d5c1f68c2095672acc2a64bcf818a15325ecc98d0a9a066414d8de0985f151c4cf8807102e2f0459f8bc5178e2afc6174c538a8e267c40b880718a62f045e28db519ba29144c18b3f178e2f645e78c6f18ca294a4c6c54d131a153403880c5143234841458cd71b95348634f85471c0e267c2a68071176e356c69080c515a215040a58a891bfe277c6df8855100e205c3cb871d14321c2c62b8b211b4e354c59c876b14ae29a45e289c110862f1c5f08a651bf2152c6368a01132a22dc454854f14d636346a28bcb18de21d45dd8d931c7a2f4442c868b19ca2c9c6e18a4917d6311c68249df8a9e27042a589df0a9a0314038814b1512381c2a38c1d0342068c69149df9c0e1524211854d018a052c2a38071086a2bc42618471066e277c53c8ae7089232c41028aa6938328642a7854d00e22edc6ad8dff1a420314568854102962a244e08a01076636fc6128a99059e28840da8bc905162cdc5a14bc99382152c1d58c6d115215340388bb71ab634840628ad10a82052c5448dff1b7e21542a38e07133e205c3cb88070e3a2ce43b58a5714d22f145628a190e16315c5908da71aa62f2450081b5184a0b3c2a78a9914422f8c6238a651bf2100c45b869f1752) (ReplayFast.packedGroup 6 0x27d464d8bf315392e1e0628d1c96c331ac2a08b611aca15342a48053128a2d9c53f8b83170e27745598b950e661cc40848c57129227fc6b88959005a036c06b8a6d155e152415d8d17018a051c08682411a36379c4b0895b175628fc2a3845d1a8e13240388c8894db29b411f897516da2b9414d8dba92b32d846b2854d0a92014c4a28b6714fe2e1c15d8d17028e01c44a28b6714fe2e54043895901122eac5848bdf130e26245474d65842e15225b0cc6b0a8215240298ab316aa051c5b0854b1aca34fc0878e190a992d865b08b2d0a9a03147268d011a392cb659685490372153a596c549165a15240298ab3028e2e5439987310212306408882b50a9a345c713821f186a2e1c4bd895f19a130665b08c191a0215340628d1c9a03356c0858d011cb130662a48053156631ac2a08b55028e152c6b28d3f021e38642a64b618a9207042a689dd08f22cb24eec549018a325c0d181a115c527864f089dd16c1255e4ab84469b032a6c6a58d8093af153c6ad810b160e340664d85429b4b152415a81b9170d28fe1138a3e955715244a2805316ce2aaa536caf714da3692566c9cb159925366928e4d0a9d34962a280c51a4a15146da854b14e6152428c85431936253469d824514fa01c44cc494d8a8a24fc49e85c71b6a152c5398549098636246f08ae50a86326c0628939129a36dc2a38541086a0c4c03884151b7634044cc89d7183129ce2a28db50a96031449f89391c9a01c4692821714e626642a18c9b19a634e469d8977173a29f269cc54500e2151449f893d1a7237845728547086a052c0628c490a6214bc49c8ac7133234a42a18c9b14da150c2a389bf1b6e2abc2a08bb113d230626dac239168934662a280c51bc9387649a893d1a3d318e42185491882318c70e4a6f8d3e384c616897d1946330459f8a6f1a3236d434f8e349a0f05240388d0700fd39360388e4c9b7b133c6de4c2b98562b9c6624caf95ca2b22686c0d1021a347265fc54f0a3232fc686494d9a22378a64dc545193625346578547143e28142df8a110a9a334c2a48c770a322d7264dc54b0a9a14a41678caf0a8e08a414d8233193606640c1825d13022ac46ee494d995e151c294822903060b3c2a6829b033237744a68caf0a8e15340cc85290452060c14d895316d2141450f82cf165612c425e854500e2334c2a48c871656151465785470a9a334c2a48ddd0536066425e84b10452060c5b485010a0a287c16781c703862ac460889671aaa06945f34c87990e257469b897f13e2086464d8d7304662cc24a6c54b0466326c12e8ab113012cae2a68caf0a8e08a41678c79038e070c595894d183632744b28df2965714a42a68caf0a8e31e40da85490386071c6ee8ccb033208a40c1829b12a62da42808505143e149c29282cf16562a6c6a5821d176a108c6c48ab1181613ec6138cf315e633aa605cde11816275451a8cb11aaa15046ea8c2716d610540518af313c211044f989ab13c625fc0ff81fd036227c46b681b312d6029c5258149029a37ac5078af493c70794510837913c612a45428b0109c52ac60cc8ab10466253c64e4ae39bca151250fc54d195e151c0cc82cf0a5232bc2a38d3b143e326c64e829b030608a46ee89811592253e4b2894f147136ae1198dab15c6320265cc071156605242a48053042e06d45168cb91a7e2a6c0ed8e5c99b72acc0868cda9b4b31646d2496b92d636544b74d73813a03140a482cf03060a6c64d896f047e00b46b9496f92de03b44b482549c83108c2a680c5005a36746888e4118b138167028a129a7f043469f4d7398b22b32604caaf137d2cc62a5851909f62f9a4dfc1a119e12f9e2a5842317cd32be6578843137e15342a2807115661d5c502852910aa22dc7038807133e2cc46048b4f1ae61dac2a588a90a32108c4e7870b14ca328c5ee8dc115ce0a1c1478d4d0a9a151406281a3034237926a6ce031a9a2fe461d802d192a1a7c64f8e0f14c203c45ad88751a963304616871f16362f045e18a6b167e260c4ce4bf98a9a36dc0628de49b8315340628cb1034606846f249cf8a9a35cc2a589cf169e381c0628dc117f201c4559814901c2038c55d81a303422fdc6938c5900962ffc0ac811f024a084c4c28af497f332c40d181a11bc92aee7018dd5079e2aec5fc84c315352cc62a2854d018a32bc4df807102922a2459889d9153632c410e828b1576152c28c84231bfa2afc6bd83cd06020f3c17d8cbf1316362456989e116312afe55f854500e215344df80c513b232c4145854b084614645988a9b043a2aec01a8ae702922a247038caf0452396c6f98c771626113c5608d3b1b1230545b58c2713c227cc4d283f31b9d2afe385854d0a8a03144ec8cb100e215045988a9b15661d5c38e8a2719822afc55981490eae30b43b5810b180a1a7c0938a6b1c621cc439980d9175a0494522807b0d152afe2a28e07100e2acc3ab871d1b1e2f042a680c513b232c414588a90a9614a42a08b3110ea267c6578843137e281442a88b7157e2b6468c876b198e385a55fc5451c0e201c55987570e3a363c5e0899f102e2f144df854d018a276465880710a5215045988a9b043a2aec14588a90a9621d46578843140a22dc59f8d53157e26544c989fd18ca26ac17f86b10d162acc3ab88550d3e314c52989471a7a382255fc54d0a8a)) (q (ReplayFast.packedGroup 6 0x26462a08991043208745778c2b136a32a255ecabd166a33224b9c9371272068c4b949c5938a2b52626c5451b8a031472685431a3a153c64d810d021e2fdc62684bf097634044e98b450a9531362a280c51a3a04340878bf71c9a153c6268a2b00e2381c0e484af096a12e42388549042e014c669854719622b9c6b48c1f180234426b4c5411ad231fc6838d2318123672703c545018a3474086810f17ee39342a78dc50a86326c0388d7f189a28ac7038cb115ce0a2c2a58e59096212dc25e8d2515c627d44d78cf70a922bc459e8d89084614644e18a7118be26cc5f94cf7842e31fc67b4def95ca3782600c217180237bc63fc06f005a053c0298c7f180d376e6ed89569a5f15346978b3308e211bc0e48d2f145e08ac0388a9b09a230e463c85471ab237346a48dd310ea22a442a80711536086c2688547018a34ac5ad8843102e267c403869f12fa2acc3ab8ca3177a1c2c5308cc117822f144c1896318d61e5c5438da712e22f1c6208d0b1c96151c0668071150e2a6c2688d2b01de26bc6db8ae29c971c745358e2b18de364c42c8e4b19612cce1198b449ba7374c2a54d2f8346068462c8071143931ae63585411a5e2ccc2a68b81145a34345fb4a2d945a2154635854116aa34bc5998c69141a210c2a68b751c9a26640e48c79102e315c69a8aab100e34cc55987571b1e32f4513873115fa03145c08df519561dac51b8bc1178a260c2a1804f140601c443a8b950e161ccc0848149128a28bc34f822b1c2629ac6c08c2d19da2cfc2a588a9116e26726fac0d901322fdc658499998d615046978b3316ea2e0450685490a9a031457e8e4d0a9e01c439889990146036405080990a962fdc28c8df5153613446c3499998d615045aa8d2f16662dd45c08a0d0a9201c42a680c5009e39342a78b950e661cc40848149156626645818519180604742a5813319320a2c5a88d8105320a124cccb751c9a153c5598c6b0a822d546978b331956150c64d8b8115fa2aac5068549083a01c42a68999018a315c6328b651a7636845fb8d79153631242a584d11ba22ed45a384ed13c22a4452083711346291a6d0cc6b0a821534062814900e22acc6978b331956150c5448e4d0a9e326c4cc804f021a36840928a15026a2e8a516cc6b0a8234bc57e8a0d0a921074599804f1c9a153c0388c5718ca0524559846f14ee28b40868099023e049458189611b7a2b4a516cc6b0a8234bc2a68b33145a31ac2a08c65141a152462b8a771c9a153c2378d2f15fa10745aa854d018a2ccc0278ab309a22ed4569854b1606336464c828b021e335c4f64a2d945a068c0d08c3e945b2dd40388a9a941b31ac2a0854d16ea283410b8d2f166601c45ca87330e6204240da8a2d17022a6c6e6822b17ee156415d8cda9a5f15340628db3021a043c5fb8d2f021e04345fb810b00e226640628cd10a962e6c5818549084626da668cb9b13fe3344635854116aa0b042a4854d018a32641458b7b021604340878c5917ee2d440bc8e0096f715340628db2973727fc5cd854d0a9631ac2a08b5502922acc0628c9916f608e45a88c5913412e6e2a68b9b0a92108c6b78071018a26646868dff018a38745fb4dff9bfe26de2a48b751c9a153c03881490a86326c54489b71536134458589bd13912e6e66d854d018a34bc70e8bf69a5f2dd40388217153535be4ff8cd11c9a153c28c8d6f0a92085c0da8d2e96eb2dd4726854e96eb2dd469d8b9b14ea15247268c6b0a822d542a68afb00a603144eb85310a5e05240388db3097e12dc626821714fa043428b8bf71bee29cc6f28c91005a2dfc043839f19ed2dd65cd8a750a923934635854116aa153457d80c513ae14c429787330e620f841f28b750a8e10d45188d1914622e6c53a85491c9a15340298b67128a25344bc897500e229f45818a7f1711346668c8d1f15ee00b453e851715c22a545fb8caf1b7233ba518cb9b0a9a28c40d0894c946331ac2a08b550a9a29d42a48afb15562dd42a380c513ae315c68c8a311a3e2bdc08589f5005a150c5f98bf715d631244fb8d8a9a33153449b8d1896eb153406289d71bc6043468e4a7594ea31ac2a08b550a9a03144eb8c9905162d445ba8b7700e237fc6b08dca94eb39342618c6b0a822d545cd854d018a275c2e385310a5e152c28c842314ea01c45db8dff021a150c6f18547086a39042a384c318ae31945a48bf718ba32bc6068aea94eb152c28c8d3b00e229f62a68dff1332150c64d8a7c95572aac53a8937127e379253acaab0a9a275c53a8cb293af24ec70e4aab818a15325cdc54d1736031468e4b9b9736151c635854116aa03146998ab30eae289c6c78c6518ae2aac5748147128a356c088810b021a043c4eb854f0a861dac69d8d91193628dc5af846f08e2072423b885510ea37ec6ac807117ee2ad45448caf192e1a7c42183131c262c3c6168a7919fe32a42768c2e96bf04442a7810b0a86326c4eb8d3b021e04346ad8d0116be152c050828b1c5e2ee44ba8db4973703145558b9b02220434087854f16b231dc6808b730a952e6e0628d1c9b0f152c2108d87173534be697897b173934060888d010a9d2bee0298ab3028e152c57d82c11a7e350c7174aab8a9206d42a68aab0a961524029894516ce29fc6b28da50a9e2e0c69789dd16c233440bb8b870216340462c854308fe) (ReplayFast.packedGroup 6 0x2acc3ab869f12fa328c635876b10ea3294403899f1a1630c42a48843143a16bc14e85410e3a2fc454b8c2d1c421c2c5358e15178e318c6d84a1d9862152450e85430a8a01c461b8d0b19a6150c64d8a51068626ec57285470a8a0a742d085410626371c53c8b8f19f210dc5a28cbf0a9530c62a28071132a085c50d8c3115c5342e685829d0a812d465a88cc31a9628ba685c54515ca334c2a389950a860ecc1da8d0b14420cf41a18af31952312c6a5893d1a1a37ea685ccd30a8e1514652899f102e1dac34f897d17ba201c559875719460a745f88e2117822f14616871d10ea31ac6858545132a01c40a489cd1436316456649cd99a6151c2a28ca5133e205c3b5869f12fa2f744038ab30eae328c14e8bf11c422f045e28c2d0b420a64149831310ea28744ca80710a86052461b8e1d193615244218d4b1b9a272c566810d021e31643cb89cd17ee37ec6788da713a231d455a8aaf178e354c10e8b0f06ee0de4724899113622ba46284d0b8e1629ac70a8d531a161514062899500e2286c5714d0b8a92210c5e38e4918c6342c58e8cd30a8a329443a8cd50f2e1514559876b1c56150a6d8c547133e205c3b5869f12fa2f74403854515661d5c6518e2117822f146168c6b1c2a354c5e38e491a162c742a18cd50f2e38ae7158db1157931462a58c511b06310458d8e3e9a97343451c4a1d8a8a01c46ad8a1c99a71514062854519a615240cc8d1d0536390c6878acb0a9534766ad8d1c932b26546a58995126e151449a89391992068c069829b1c86343c565854a926f068c2a289371996325249bc545034601c44fa8935127233244ca8c4d1536087449b8b231c3a27146a88543126a24e466489951932151406981a3126a24e46648995159e152c2a2893513f132664e28545034601c40698c4d1536087449b8b23186e387464d8c99046632bc6e38e1f1b1226426a8c54b197e26d45774d4b8a8e0a6c2a28935127233240d180d31c86343c565854a96cb343c2a54e439c3a150c64d8e4316c927162a281a301a624d449c8cc9132a271456789f90a9527163b5869f12fa2f742a289f501a6068c2a18935127233244ca8c4d194a201c559875719462fc47108bc1185a1c742a08071029230dc64d89c5133e2a6c10d821d126e2c8c4218d4b10ea354470e88b71c3e343c65f8423176a2d946568aad068628cc6588d3b0d16317c5d08ad5142a2b9c5648a6f13e62ba454982930532304c501803516363514677808514aa2c7c4a88c450e1637c460780e11abe2de270fce1f0a95265649c81a3126e15246268b229aa3068c49c89371aa21e5c4ca89971a5a38ec2a18935127233240d1854501a624dc4fa8071186e2acc3ab869f12fa328c70e8c9b1b46068c70f4da38a9622a45678d0f197e22dc2a0871d17e2368c5b28aad14b2369c69d868b1bc6340c58f8547102e27946898cfd10ea32945918807108631bc5e38c131aee31a46c94d518a9231345914acf9c3a150c64d8d0f159e2d926c9c8431b2635442a28ab30ed6299c6b18d3117d9335645b8cd4998706845fb8cc317152dbe6378a66997f38742a18c9b1a1e32fc5b78b649993356c664493b927624fc0868cc89c3b15342a280c51c3a25cc2a28d0d0a92366c59a8d2f01462fdc6ea8cb09b3725cc2a48d9b0a8a34bc6158071039205242a18c9b0a9a31e42a380c5014202646bf854b160e38b469d843715122edc2a281c912e615246cd854d18f2151c2a18c9b1a5e02842a58c2b018a01c46bf8e2d086e27d42118b0701322e7c0a48b4d1c0630dc57380df03422fdc6708c5b1aba316402589db043a2ca461189c518e52a262a08a89062237842a2854d018a38726f0cdfb17ee2ad46f08def161e31c46e38a78976f15144b985491b3632942a649738a9a15140e48c4d12e601c450d8c59176d2d3669d829d1699286e49c893f0342286a6b5cd6b18a139367268e44932339344c84d2f9c9a34ba65fce4d197d38b67268e2c9937393464d4c139c9a304a5f6ce4d17d9299e7268a6699ab393466a4b539c9a2d4a556ce4d155937567268dd495df39345774d899c9a36225d2ce4d17492a067268a80976b39345da4b079c9a2c1a59ace4d166930ae7268c2a973f39345cf4d9b9c9a366a5b7ce4d16dd343e7268d0e96cb39345b24e2b8eae30b46a28e2b0f021e0c4a28c65131d35ae6b58e530a9133064be8ca3198228dc7028a629c231d5c7088e2918de252c6cb4da38ed6150c38e85411c4228dc6d18df89847108c2318c2309a2376a724ce491a822f82628cd0b18a222ac2a588b715522f526a2cd4514861e546358d989abb012c035807e97ab2f546ae8b4a927b01a449e8bb29c3b24ec70e854496972d2c7268b0494ef124453b4e299c52340a6cbcd9716752f765ee89e6986f105461b8d289a071c742a08b1f1a052d2e5a58a0a999315146618d1c9b6715140628db2969739345a54e459c8a153a4c8c9910a9d34be697854e9c5b38b42a74c9b9936153a5a9cb530a9d2ab6556854e9bab37542a74aef95de153a6c4cd890a9d2e965d2854e95032a042a74bb5976a153a59ac5090a9d30ae23b854e973f17142a74d9b88e2153a5b7c4ed0a9d391623785431936151c7228b6f174a13741858d9a938b150c19e89c5173d3936726854494ef124c62f8a769b8f15042a183b31b8d))) (q (q (ReplayFast.packedGroup 4 0x152c6c183451c3a326c6268c791b9a151c6218b0f062608cc2a08ce3019a0a745a78b7d186532e66268cb895db135c26e8aec999328e42a5854319a621541a2854500e230dc70e8c9b038606d42cd81c703be33242a48a81174a28546268b51127613744ff854519a63134652893b133e215426e859b1472152c0e381b500e2150c61b81c319922a0450a8b510346201c43a8ba5108615246088ab30eae1a7c4be8ca30ed6265c63e8d2d0f2e2a1c565868b1b520a6c58f8a6f14c6205c4f28bc71c22354c7248d6a93ff310c4ff8b0f062636ac2a0493b8a8a334c2cd8a390a96071c42a80710a8630dc0e18cc9150228546268b51034630442a3829b159528e62a28071147224ec0e38d0d17ee313454d493b94721514038893b0346313454d493b9472334c2a280711276313454d820d17ee293449e4a398a8a28e466988551c3a2ed42468217043a2bbc2a48543068a15140388c37126a27d449c8cc914ee26d465f4a399472334c42a8e1d176a123c10b85490a8615140388c371a4631340628c791a3a390c5728e4c936b26d44d34d238342151403880c51a4528e66868a389c8715140388a9b1c86085c687854899a7313466989950a8a01c44e58d1d15c6286c0d085491c862b2c5b24cd3989a2b9466988170a8e15140388543186e) (ReplayFast.packedGroup 2 0x3734403854719ce2e44345839914f62aa45598149009e04d45c0810d16812e0642a804f026a2e046fd8a4d03ba2e9a554caa9116e205c3b5869f12fa2f742a28ab30eae33045e08bc514c630b47118a830e3a0a4c14c8b1f14de2c6c6a28d5316dd387666988550a8a01c42a18c37150228545d28cc91472)) (q (ReplayFast.packedGroup 1 0x33245768a390a9632e466988550a8a01c42a18c37150228545d28b53199228e42a58d8311560d1470e899713fa38ec4d489a51a5a313443a8ca518f2) (ReplayFast.packedGroup 0 0x334c6e2854c99a715346698d5b1b65334e2a28cd310aa)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000002000040000008000000004000080088000000020200060000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000002000040000008000000004000080088000000020200060000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000002000040000008000000004000080088000000020200060000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [29, 30, 45, 53, 87, 91, 103, 122, 159, 186, 205, 230, 234] 0x44000002000040000008000000004000080088000000020200060000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ false
    have hv : Q7.OrbitH7.ext p d 14 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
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
