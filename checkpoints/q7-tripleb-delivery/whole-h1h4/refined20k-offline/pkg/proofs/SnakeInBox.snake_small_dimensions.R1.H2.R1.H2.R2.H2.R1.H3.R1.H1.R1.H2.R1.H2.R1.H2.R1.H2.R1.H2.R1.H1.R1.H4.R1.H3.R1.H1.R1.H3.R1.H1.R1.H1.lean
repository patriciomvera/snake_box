import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x13a2644a893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1298a2)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb1d5c2b6)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x11be3026e)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xbe16c0f81b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1318b2)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xd1d9c244)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x102a03) (leaf 0x140850)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x72064)) (.fork (leaf 0x1722644a889) (leaf 0x14c868))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xf8dea25a)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xc2d7e23c)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x13c8c8)) (leaf 0x1d239462865)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3544e895)) (.fork (leaf 0x16629c51883) (leaf 0x2bd))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x110619268)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xdedb624c)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x145683286)) (leaf 0x1f63cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 42 5 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x2023f47d8ed)) (.fork (leaf 0x16e27c4c897) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xf0dda256)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xb9d6c236)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x13a844)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xea1942a845)) (.fork (leaf 0x1c22844f89d) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10ae0e264)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd8daa248)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x13224444809) (leaf 0x13e675282)) (leaf 0x2023c4768e9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x15222414809)) (.fork (leaf 0x17627c4d893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xff5f73ec)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xc9d8c240)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x133e6027c)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f63cc5d8b3)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x114e22442)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xe3dc024e)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x14be9028a)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 2 6 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 5 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 7 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 37 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xecdd2254)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xb5d64234)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11fe38270)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xde1ac1782b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1328b4)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xd55a3246)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x2022043c841) (leaf 0x13b66f4dc)) (leaf 0x1e23bc738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b627c4e89b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0xc658523e)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x12fe5827a)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f636c5d89b)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13583a)) (leaf 0x1ba36c6585b))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0xe0dba372)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x148689288)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(prev h 39 6 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 43 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x87)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x14b866))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf4de2258)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11d88a)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13b846)) (leaf 0x1d2394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x2023c440871)) (.fork (leaf 0x1422744c821) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10d613424)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xdc5b124a)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x15623445883) (leaf 0x141e7c284)) (leaf 0x1f63d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x13a2540e815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1508f0))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1025fd3f8)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xcdd94242)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x136e6627e)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be36c6b8d3)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x117e2826c)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xe65c5388)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x1468dc)) (leaf 0x1f23dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 69 [70, 65, 85] (by decide)),(inc h 41 5 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 8 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 15 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xeadce252)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x11a804)) (leaf 0x17e2bc558a7)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11de34270)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xda19416825)) (.fork (leaf 0x14227c4b81f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x106605262)) (leaf 0x1b235462855))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x123816)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x13a66d4d8)) (leaf 0x1e23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22e44c889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xfadee25c)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xc4581300)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x12d653278)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ee35c5b897)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x11161b268)) (leaf 0x1f637c6e8db))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xdfdb836e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x146685286)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 35 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(inc h 42 7 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12c828)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xbcd722e2)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x125643484)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x20238440861)) (.fork (leaf 0x1c22844f891) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd619431823) (leaf 0x10c611266)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x12589a)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x19226444809) (leaf 0x142854)) (leaf 0x2023c4688b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x130830)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xcbd9031e)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x134e6227c)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee39c6b8c7)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1368bc)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x103145) (leaf 0x128820)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x16228448889) (leaf 0x14ce92522)) (leaf 0x1fa3d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x10e195) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xeedd63aa)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xb7d68236)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x121e3c272)) (leaf 0x2023846c8d1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x109e0c264)) (leaf 0x1ee3646b8c7))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x124818)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x1418d2)) (leaf 0x1de39c678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x14620c11803)) (.fork (leaf 0x1762744d88b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xfe5f525e)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc7d8830e)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13e8cc)) (leaf 0x1ee39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x17e2ec578ab)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x113e2043e)) (leaf 0x1f637c6d8cb))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xe2dbe24e)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x19e2bc4780f) (leaf 0x14968b514)) (leaf 0x1ea3cc728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 32 4 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 6 6 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [111, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 71 [87, 103, 7] (by decide)),(prev h 43 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x5a034)) (.fork (leaf 0x13225c4a889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x12d8aa)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc0d7a2f2)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x12964b276)) (leaf 0x1ca38c628a5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822844e821) (leaf 0x2b5))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10e615428)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xdd5b324a)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x142e7e284)) (leaf 0x1ee3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x151872))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1035ff3fc)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x122814)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x137e6827e)) (leaf 0x1e23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ea3cc728e3)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1378be)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe75c738c)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x16626c49883) (leaf 0x150e9a28c)) (leaf 0x1fe3dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 41 7 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(up h 73 [77, 65, 89] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16a2744a893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe9dcc252)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xb2d5e2ba)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x138840)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4d897) (leaf 0x152874))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x105e04262)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd259d338)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x139e6c280)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x7506a)) (.fork (leaf 0x1722844c889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x12e82c)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xc357f2fc)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x12c651278)) (leaf 0x1da394628a5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x63e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x110e1a268)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xdf5b736c)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x3183305609011a2284200c) (leaf 0x145e84286)) (leaf 0x1e634c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [118, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 42 6 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xf1ddc256)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xbbd702de)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x124e42274)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xba16c2a853)) (.fork (leaf 0x14227c4c821) (leaf 0x15687c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x133836)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd9dac248)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x19224444809) (leaf 0x13f677282)) (leaf 0x2023c4768b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17627c4d88b) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xffdf83ee)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xcad8e240)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x13466127c)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1be35c678c7)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x115623444)) (leaf 0x1b632c4d85b))) (.fork (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xe45c124e)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x16224446889) (leaf 0x14c691520)) (leaf 0x1fa3d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 3 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 7 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 7 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(prev h 44 5 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xeddd4254)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xb6d66234)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1398c2)) (leaf 0x1fe37c6789f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x154878))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x10960b264)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xd5da4346)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x13be704de)) (leaf 0x1fe3bc738cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x11620c05803)) (.fork (leaf 0x1762744d893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfcdf225c)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xc758723e)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x130e5a27a)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1de39c578a7)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11361f26a)) (leaf 0x1ba36c4d85b))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12789e)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x148e8a512)) (leaf 0x1f23d4798e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 7 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(prev h 43 5 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x4f01e)) (.fork (leaf 0x10d197) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf5de4258)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xbfd782ee)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x128649276)) (leaf 0x1da394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023f44087d)) (.fork (leaf 0x1c22844e891) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10de14426)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xdcdb224a)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x14267d284)) (leaf 0x1f63dc79873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ba2744d81d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x102dfe3fa)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xced96242)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13766727e)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f63cc6d8d3)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x118e2a26c)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe6dc638a)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x16625c49883) (leaf 0x14fe9828c)) (leaf 0x1f23dc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 19 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 34 3 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(inc h 41 6 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 15 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 73 [75, 65, 89] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2744c895) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x12a824)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb4d62234)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11ee36270)) (leaf 0x1be35c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x107607262)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13ae6e4da)) (leaf 0x1d239464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x2402803004003004)) (.fork (leaf 0x13e2744d88b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xfb5ef3dc)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x11f80e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x13d84a)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x17a2ec4e89b)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x111e1c268)) (leaf 0x1f63746d8cb))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0xe05b9370)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x144858)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 24 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [110, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x85)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf3de0258)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xbdd742e6)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x126645274)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0xea1cc32863)) (.fork (leaf 0x1822844e899) (leaf 0x15787e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10ce12422)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xdbdb024a)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x14167b284)) (leaf 0x1ee3d479873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x101dfc260)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x121892)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13f84e)) (leaf 0x3d8770e81ce388630a6)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c6a8d3)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x11762726c)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xe5dc4250)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x14d693524)) (leaf 0x1ea3945a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 4 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x10ea1b)) (.fork (leaf 0x16e2644b893) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12b8a6)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xb8d6a236)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x122e3e272)) (leaf 0x202384688a1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xba15426845)) (.fork (leaf 0x14227c4e891) (leaf 0x15587a))) (.fork (.fork (leaf 0x10915f) (leaf 0x10a60d264)) (leaf 0x1ee3646b897))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd7da8248)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x13de74282)) (leaf 0x1de39c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x12222408809)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xfedf63ea)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x120810)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13365f27c)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x17a2ec5a8b3)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x114621440)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xe35bf24e)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x14224447889) (leaf 0x149e8c516)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 32 6 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x5d03a)) (.fork (leaf 0x1722644b889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x101153) (leaf 0xf7de825a)) (leaf 0x10d1cb))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x11e80c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x10416f) (leaf 0x12a64d276)) (leaf 0x1da3a4728a5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de33c5788f)) (.fork (leaf 0x1c629451883) (leaf 0x2b9))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1348b8)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12681c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x19626c45883) (leaf 0x143856)) (leaf 0x1f63cc718b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x103e003fe)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xd0d9a244)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x13866927e)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb0d5a2b2)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11ae2e26e)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe7dc838e)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0x1a62cc49883) (leaf 0x1478de)) (leaf 0x1ee3cc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 20 4 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(bitC h 54 0 1 (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 121 [125, 113, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2644a893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe95cb252)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb255d2b8)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x11c63126e)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x105603262)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xd1d9c336)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x104a07) (leaf 0x1408d0)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x73066)) (.fork (leaf 0x1b22644a889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xf95eb25a)) (leaf 0x1a233c6584f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xc357f23c)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x12be50278)) (leaf 0x1d239452865)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ea3545a895)) (.fork (leaf 0x1662ac51883) (leaf 0x2bf))) (.fork (.fork (leaf 0xd219431845) (leaf 0x110619430)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x145683504)) (leaf 0x1e638c69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 9 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [116, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(prev h 42 5 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xf15db256)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xba56d236)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13a8c4)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1a233c2884f)) (.fork (leaf 0x14227c4e821) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x10ae0e41a)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd95ab248)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x15224444809) (leaf 0x13ee76282)) (leaf 0x2023c4768d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19222424809)) (.fork (leaf 0x1b627c4d893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xffdf825e)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xca58d240)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x133e604be)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3946a8c5)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x11562326a)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xe3dc037e)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0x14224446889) (leaf 0x14c69128a)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 2 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 25 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 6 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 7 4 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 37 5 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x16a2744a815) (leaf 0x149862))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xed5d3254)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb6565234)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x139842)) (leaf 0x1be35c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x108e0a264)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xd5da4246)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x20220430841) (leaf 0x13be70280)) (leaf 0x1e23bc678af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x13e2744d81b) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfc5f13e0)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xc6d8623e)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x13065927a)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3945a8a5)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1358ba)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x12781e)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x148e8a288)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(inc h 39 7 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 43 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x4e01c)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf55e3258)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xbf57723a)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x13b8c6)) (leaf 0x1da394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023e440879)) (.fork (leaf 0x1822844e891) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10de14266)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xdc5b1360)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x19623445883) (leaf 0x141e7c4f6)) (leaf 0x1ea3cc59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1422744d895) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x102dfe260)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xce595242)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x136e664ca)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11862926c)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe6dc6250)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x14f69728c)) (leaf 0x1f23dc798d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(prev h 41 5 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 8 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 15 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(inc h 45 4 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023e4748b9)) (.fork (leaf 0x16a2744c895) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xeb5cf252)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb4561234)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11e635270)) (leaf 0x1fe37c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e26c4b88f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x106e06262)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x123896)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x13ae6e280)) (leaf 0x1f23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x610a212422843084)) (.fork (leaf 0x13e2744d893) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xea15422815) (leaf 0xfb5ef25c)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xc4d82302)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x12de54278)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x14227c4e89b)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xda19422825) (leaf 0x11161b434)) (leaf 0x1be3746d89b))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xe05b924c)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x146685508)) (leaf 0x3d87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(inc h 35 7 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 27 6 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12c8a8)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xbd5732e4)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x125e44274)) (leaf 0x1e639471863)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xda1ac32863)) (.fork (leaf 0x14227c48821) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x10ce12266)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xdb5af24a)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x1428d4)) (leaf 0x3c4770ec1d034058070))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xda1341680d)) (.fork (leaf 0x17627c4d81b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1308b0)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x121812)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x134e624c2)) (leaf 0x3d8770e81ce38863066)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1be36c678cb)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x116e2626c)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x1288a0)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x14d69328a)) (leaf 0x1ea3946a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x13e2644b893) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12b826)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xb8569236)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x12263d272)) (leaf 0x2023846c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x20230440841)) (.fork (leaf 0x14227c4e899) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x109e0c416)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x124898)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x13d673282)) (leaf 0x1de39c6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x18620c21803)) (.fork (leaf 0x1b62744d88b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xfedf625e)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc8589310)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x132e5e27c)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1722dc5a8b3)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x11462126a)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xe2dbe37a)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x149e8c288)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 2 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 5 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 6 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 43 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x5b036)) (.fork (leaf 0x1422644b889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xf75e725a)) (leaf 0x3943a86d0cc1963084504a))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xc157b2f4)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x10116f) (leaf 0x129e4c276)) (leaf 0x1ca38c62865)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1c22844e821) (leaf 0x2b7))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x134838)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xdd5b3364)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x142e7e4fa)) (leaf 0x1f63cc718d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xba16c0e81b)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1518f2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x103e00260)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x122894)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x137e684ce)) (leaf 0x1e23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ee3cc738e3)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x11a62d26e)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe7dc8250)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x1a626c49883) (leaf 0x14785e)) (leaf 0x1ee3cc738d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 20 3 (by decide))⟩,(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(bitC h 54 0 0 (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(prev h 41 7 (by decide))⟩,(up h 121 [125, 113, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 15 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1aa2744a893) (leaf 0x148860))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xea5cd252)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0xb355f2bc)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1388c0)) (leaf 0x1be36c6789f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2844f897) (leaf 0x1528f4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x105e04406)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a66d280)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x79072)) (.fork (leaf 0x1b22844c889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x12e8ac)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xc3d802fe)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x12ce52278)) (leaf 0x1ea39462865)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be35c4f897)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x110e1a432)) (leaf 0x1be3746d8cb))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xdfdb824c)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x10e18d) (leaf 0x145e84506)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 27 5 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(bitC h 5 1 0 (by decide)),(prev h 42 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16e27c4b893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf25dd256)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xbc5712e0)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x125643274)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822844f891) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1338b6)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12581a)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x15226444809) (leaf 0x13f6774ec)) (leaf 0x2023c4748d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xba1340e80d)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1005f93f0)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xcb58f240)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x1346614c0)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de39c678c7)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13683c)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0x102145) (leaf 0xe45c1380)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x14ce9228a)) (leaf 0x1fa3d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 3 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 40 7 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 7 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 0 (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x159eac292))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xee5d53a8)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x11b806)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x12163b272)) (leaf 0x2023846f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xee1cc1b833)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x10960b414)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xd65a5348)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x141852)) (leaf 0x1fe3bc738af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x12620c09803)) (.fork (leaf 0x1b62744d893) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12f82e)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xc758730c)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x13165b27a)) (leaf 0x1de39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee39c5b8a7)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x113e2026a)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xe25bd24e)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x14968b288)) (leaf 0x1ea3cc728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 32 3 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 43 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x5602c)) (.fork (leaf 0x110197) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12d82a)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc05792f0)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x128e4a276)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023fc4087f)) (.fork (leaf 0x14227448821) (leaf 0x2b3))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10e615266)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xdcdb2362)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x14267d4f8)) (leaf 0x1ee3cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x4207c0e81b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1035ff260)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xcf597242)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1376674cc)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d239c728e3)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13783e)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe75c7250)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x15069928c)) (leaf 0x1fe3dc798e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(filled h 21 (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(inc h 34 4 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 12 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(prev h 41 6 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fa3ec798db)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12a8a4)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb5563234)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x11f637270)) (leaf 0x1be35c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xda1ac1682b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1538f6))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x132834)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xd4da2246)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x2022043e841) (leaf 0x13b66f280)) (leaf 0x1d239454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x640a813024043084)) (.fork (leaf 0x17627c4e89b) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xfbdf025c)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x11f88e)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x12f65727a)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x17e2ec4f89b)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x111e1c436)) (leaf 0x1ba36c6589b))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xe0dba24c)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x1448d8)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 31 6 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 64 [62, 32, 128] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 27 7 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x7)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xf45e1258)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x11d80a)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x126e46274)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xde1ac33863)) (.fork (leaf 0x1c22844e899) (leaf 0x1578fe))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10d613266)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xdbdb035e)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x13623445883) (leaf 0x14167b4f4)) (leaf 0x1f63d4798e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xba1540e815)) (.fork (leaf 0x1b62ec4d893) (leaf 0x150870))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1025fd260)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xcd593242)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13666527e)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba36c6a8d3)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11762744c)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xe65c5250)) (leaf 0x2023045c8a1)) (.fork (.fork (leaf 0x340580a012223846010) (leaf 0x14685c)) (leaf 0x1ea3545a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 41 4 (by decide))⟩,(up h 121 [122, 125, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 8 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x110a1f)) (.fork (leaf 0x1ae2644b893) (leaf 0x14a864))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf05d9256)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xb956b236)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12363f272)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0xda19426845)) (.fork (leaf 0x1822844f89d) (leaf 0x1558fa))) (.fork (.fork (leaf 0x10aa13) (leaf 0x10a60d418)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd85a9248)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x13de744e6)) (leaf 0x1de33c5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1322240c809)) (.fork (leaf 0x1762744d81b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xff5f725e)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x120890)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13365f4bc)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x114e2226a)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xe35bf37c)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x16224447889) (leaf 0x1458da)) (leaf 0x1ea3cc5a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 2 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 40 4 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x6a054)) (.fork (leaf 0x1b22644b889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf85e925a)) (leaf 0x1de344678cb))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x11e88c)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x10a16f) (leaf 0x13c848)) (leaf 0x1d2394628a5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x17a2d44e895)) (.fork (leaf 0x15629c51883) (leaf 0x2bb))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10fe18268)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12689c)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1962ac45883) (leaf 0x144e82286)) (leaf 0x1f63cc69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x131832)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xd159b244)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x1386694d0)) (leaf 0x1f23a4738c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xb155b2b4)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x11b62f26e)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x129822)) (leaf 0x1c634c61883)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x152e9e28e)) (leaf 0x1ee3cc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(pinD h 35 0 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 69 [65, 85, 101] (by decide)),(inc h 42 4 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6860d0883c86af0d5c41f419d833a20f21cfc83b0aa21ff42c1439d8d0a0712035c06b086220ea031c063082a20fa174c841059e0b5402882e903910e6e196832f0a390e66423854b072f1f6c3e4439589b614721c9c6ab11d21aa2128c7db0fbe09421c8c8470f9e23d43e5438f8e5a1cbc0e2438b845e08ac35187fb108d0e2623e8832870b0ddc1ac437986f2201c41d43558d660d521c1c6ef0dd6214a1bfc27f04ca0dce11a823703810d5e0c3869106ab1adc0e54353890220ca1a8c4db0e5e13121a7c52711aa148206dc0db01ba07221a6c7ef0fb60d7a1a5c6670cd607121a4c0690ffe20ea1a3c2990d661ab20c3c83f0d1a061c348434590660cf414381c103ae07d21a1c2a3068308b411481c0867b20cc143805f01610cee11982310381087610b821d03910cde65a8cc4848b091458f4333848a2c72193c24516350c5e1228b188623091458b4205840a28d217fc20514650be61028a3085ef081451742dd840a28b2103c207144d0b161038a248587081c51142c1840e288215fc207143d08361068a0a857b083450442bb841a281a15cc20d14090ade1068a02856b002c4fd42b384f2268a158c27913410abe13c899e855b09e44ce42ab84362602129c25312e10aa6129896e84ab09544b1428f84aa258210ac953051e08544a242a7851e25020f2c82b03c9078e0f1860b10810a9642187fb0c3a1d82151c27704c90a86195833710861354292428b894e12a44294257839e102433983fe8497034441a42459626000458a421992f225ec107c413107108364ff81d11401081e50d8a1d02231384271883b0222210a102ca2903b628aa04ac45f012a20f2063c9eb13d226f444289be8183274c06089d48017002c4f289d313aa032c005826104f227940638993134626d400582790436279406389e7139627344de89bf1362268415089908197269c44189a8818f27544e9898910ea262a005c2a3018e09e44d28261132e095c4c3825312ee032c103820d041e0864102800b19863304483400b80162452102c20512450866122892c841f086449d420d841e252a103c20712b5032e1258968818f09e4130821b04a609544dc89bb134e26a44d18993132a26244c5898312e2258c0638215041a250c4a2893f1266032c49840c792a625344a780c705150a8e13c82610436273c4e889bd137e0a544da89a3132a0a864c0897910e225ea14ac9bf137a269c43e89a8851f0a3c49781cd12610a3e10689328517122c41a42799332074c4cd42618436095c4c2421b84c209e410d8215041a25544ab894f1286251449f8933019224c213cc25512c90986129897284af095c12a824b12cd095e129897484ab2574001895e84a725ac0e7896c8497081c10d8958840f083c1038948841f086410789388433091410c892a848b09141258cc1197e2412125c00b1225091610289208437081c10a8946840f083c1038936841f086410789288433086410d8cbf197a240a10dc00b12210866102891e842b081c1068934840f083c1038926841f083c10a8cbd1976240210ac00b121d083e102891c841b081c492820d041e32e465b88fc841f002c485420d840a2462103c207041a32ec65c88fe841b002c4864207923608164178916801720ac4844009801222dc00541f1801222d400541ef801222cc00541ed801222c400541e9801222a400540078012226c0054005800a218c00341db800a218400341d3800a217c0034003800a217400340018002216c00141d18002216400141cf8002215c00141cd8002215400141cb906220b442741c9905e20ac42641c5905a20c442541c1905620bc42441bd9012002a0dcc7a9001506d63d2800a835b1e8400541a98e3a002a0d3c71b001506963198006833f18bc00341878c56001a0c1c629000d05f6313800682f7189400341798c46001a0bbc5ff000505a62fe800282cf17e4001415b8bee000a0acc4f7000d055e27a800682ab13cc003415389e2001a0a8c4ef000d05362768006829713ac003414989d2001a0a1c4e7000d04ee2728006826712f40014127888e001a091c445000d047e2218006823b10fc003411b887a001a08cc43b000d045e21c8006822b0fdc001411387ea000a087c3f3000504361f8800282170fb4003410987d6001a083c3e9000d04161f3800681fb0f8c00340fb87c2001a07cc3df000d03de1ee800681eb0f6c00340f3877a000a076c3bb000503661dc800281af0ed400140cd8766000a065c3af000503261d680028187001c1d58004817f001c1d48004815b001c1d380048153001c1d280048143001c1d18004813f001c1d080048137000c1cf80008133000c1ce8000811f000c1cd80008117000c1cc8000810f000c1cb80008107000c1ca800080ff0e240044071870a0022037c37f001101b61a0800880b30a84004405783de001202ac1d10001014e0e7800080a3046c002404f822e0012026c1150009012e07c8000809303dc000404780da0012022c0590001010e02b8000807f0154000403b80a60002017c04f000100ae0268000804b01240024023808e0012010c0450009007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x16be3a688408b571d8c42145a18ed6210a2cfc7651085162e00286348b071d8442145818ed2210a1c3c1f1070d02d605a883288f311e4419447788ee20ca2bfc5bd107915f62dc883c8ae71a4c41f45718d1e20fa0eac00103a915be348883e859f0b3c42044f983b613e22b0c1cf00b502be0578832817302e441940b1816220ca059c0b3106502de05b88328abf0734013455b85aa2102168c2d110810b4e1698840828f051c41b4309861221122acc30310890c1e1838844860b0c1442244c583a213120c2c185107506060c0883a8aaf0c2c42245538e9e210229dc751108114be3a988408a4f1f2c423451b8f9e211a004c009105114663e388468a2f16fc41e45158ae220e2287c7d1108d14363e688468a131f2442340cf819e20d2283c35b108d068e0d1883c8927124c41a43ff839e0ffa24bc49710691236246883489e3170441e4491892220d21c6c5bb10790aee2db883c84ab00241c640cb8576032c4f989f513d627a406384f1019627cc06389e913d627d4251883513aa27644e18255134e02544d444f19066038c4e989d913860954157c9a7011226a2065c4f1055e27544e980cb055e274c28484f10a0e09544e289ab055a12f410c82a9051e1384153893d10d224fa284c2af13a613c441989bf1386141c12a40cb937a270c06582548a0f269c03e89a887f32f341fc8bce8a0720f42dc88d90b7905160a28836811b024404681c08a0320cc2e484110711034e069883489ef1afc361885289eb008c0e444e189c22542157c2af13b90ee61dc8c8a89e70ee464444f1855e277a10cc21912f912f625e898c804b00cc01281f689df20e42c9857489db2e0410f8b8289d72aec2cb8abc89d32f3435c8bce80af07d402b81f689cf14d40b181cb09cb00140e444e395f205d457b448595922b2c55d8abd155e226455344738b0620ea1e0c26310f609b2197c833016221dc05742e58bc216da15ac4690b6d0ac63cd832f10850aae0fe886703f10a560ef883e84f30cb418042618d6a1ac442941c38cd219b40dfc385108d05d62f2883d037e070c41d85eb106905ce0ba81730381086e26f851c841b096435c883e840f210418982ce840b0b9442140c1839a0f0205ec8390af2234c2ba409d899215c2005c4e309ca081410382531432083415882ab0016086c130827913f627a44fe89a7052a02f44d489a713d627a44bc897b013a11cc41940bd9302265406089a9134e27ac4f48989131602f424288348183268c4c889a1136e272c06089e085570aac4d882b5018e271a158c2b5018e0ac44e589e3001627f2272c12d1485138e5238a54857b04b45204253857a138c15789e304a60ac44e644e393f20abc4ee89d313aa27dc4f5888713d10abe12989c9138e0a5412ac2151359094e10a82ab1365085615784e309ca094c12a84e10429139610c897e89c712f44c744e1929a0f644a74007960a001c58344dd967e00145a0429989ba20d45fd829917f913765fd871317f90c8641b8c5b064231721dcc3b9190e112c64243b990820ee4643836f19090ee61dc8846898732940f88ca6856732b40048cae85630aac4db82b3097a09844c942ab8562130c10c82aa898712f44c8421992f220e44bd821900c620ca096ca37106e28e4096884489832cc430f8b3282ff05fc41d44bf9076137c2ee8588897b2624035898a897727a44f584b70962072a25ccb7b171e2e445c08b8316ea228c5b644a98396129e0e981c8893b0dbc3d68360892b00040ec81d4891f15dc41c42ef98820bbc621410b8a42050c08581ca89171a2c41f44898ade20e2243c16510a1050e28e81430a4112061138221039111fe2f484d90a3911f6019822703ed1136422832b06150dbe1b7844b10810d761ae884688971fb441c4449906a124421c8447893a072a222c5c90b9a20cc41b80350165110e30e86ac8883211418c8125060510fe01a8836887b01ec41a443b907e1a444718692887320d42488119091910de346883e886b1d2c42044338d5a0e8c3514431896612d4429442f8eea1dc43b78773039612b42578852883b31043bb8c4288371b0436281ca883314bc429441782020e9220ac84105d60404168441386062112200c84105d6040416941959576065455e43fd897212ec429439d8d0e0e721fdc7810ef6214a1dccc85190e0ee43ee883e87f31af435d81ca87ef29bc54243f58ff619fc30d83f38d5a231c35340d581aa20d21f8c84506560fa21f7c695107d0fb619683e887d71ab446486aa85430cd415043e9860221121f3cc6f03da31c21d1c11d07450f9630d876087c7310462187850f0e072a068c83510e603421f0c7cb11c21f421efc267114a098a035c06b085e20d21eecba5177107a660381e918110f3664883cc86bf229c1af43db8b1620ea0f7c1ef19350f360f78c9887931dc43b7885282ef1d9c421413382ee04ca1e3c493117212521e2c8430ec623ec3b343b58ff60ed21d8c3b110750efe22583fe877b150c26243af90060eba1ddcc4105da310a1dccc8506e2321a1dbc651117a193a1dac61d0d4507be64a81ef192d0eae1d588348767155c2aa81c487631ff41d7c4df0b050eb62dd88e10b810eae24688cb091d0ea622b84788247048c0a881ca826704cc0e243a78c2e191a1d2c2d111420b4a1d1c1a503950e8655d818d1579)) (q (ReplayFast.packedGroup 6 0x155a0cfc6110d5a067c32847358e6a0d5435447498c22194239ac8c9084a1c2a395c27b04c91c96614871d98723122106c20d03911c6e31984bd03de174c15e83cd05fd1c6610883c08e2f164c0e5471595322aba389c69510891c4620483fe8b0f164c2c34709906a1c34384470b86aa072c30886ac8e1320d421683d70919068e21a81530a5d067641e819d111a068a382c83b09a616442c4414b82b2052c2c446fd892e231c24846f9908a0c542094493906a126c21184928deb10a41ff46f3907e072c1aa840f0ae5198641d84df085a200c23943718fde0dc441f465d8cc2197442946ed863220da042c081010a07020f0c1e303c220fa373c2b1066a191a303c60705a91b6618c803503e9135e26b85888daf0ac418243ed82420fb2365c2b10656191a364c4ff02520aea363c79904351b0627e84fb03891afe27f85588d7b04940e0460d8c0618342d841798c8e192c0bc810a8d7707dc44f81fa8d5f1c8439181c48d570c4c34a46978e421a5a350c7730eea072a107c20f10651a5e30282d48d2b156444885568d27075c0ea46918b9a1724419808106791a3e2da868d82e205bc0e0468b835606cc2bf444b83be0c740fa437188960dc442043038e3e0c0c18988408d1311841ff46878e4e1ca40e2465b8e4e193e30b85b08c8b1bcc144883e8c7b1bcc3788833063200d40fb416782ce05a42c1463b907a13f423882ba8c6b0c4c22640b9906602e443780b28bcb308c61a4317982e2fcc18b45d197a22f822e7c4c11785171e5d68bc28b872eb45df45c1970e2e722dfcb5d16e113765ae8b7686230c4426e45bd95822b5a2ddcac115b916de1df8aaa89cf2a5455544e3952a2ac216ec2dd150913865258a60825b04b452d44c39496296a260c4c10ba22eba260c2c10b9e2e7a160c2a90b8e2e22154c00709c62dca003c4c105520b040038b28898313045af42a989860aa42e18aee898712a42e08ad889530f9c2df8ac287cf0efc2de8aac877f0efc2dd8a96877f0b742708a8685bb0afc16e8a70857f04b415f8a5c825b0adc0968a4c804f0734020802685371c3c14d43bd844e1964331822109510ee6296815f09cd0e0641e84fd0bc211942db41d189f61c8c0e884db09920ef214fc681080a073c2a68429077d0a7614f829c83cf0e040f34215842a1792147c21513b20a3c26189f0856f085415b83e713b50c8619083b8899b13341dc45d986421762319c4cd0bb118c661f8c4e8c5f30f4627462d987e3132315cc3d189918a660e8c2e8c4f3074616462597d60c9a311cbc917b918865e58bda8c172f245ed4601974a2eea2ffcba7177117f65be8b928bf72dfc5c945f996fe2e522fbc2f916d1091657182448beb2b9412245f395722b322f8cab7159917be55c8ace8bdb2a34550400b801629f22f5c00b14f517964ec82b6842b179410a89ae8bcb26ac4e242b3993e0aca17fcc9d05650b1664f8ca2857b327465140cb81962992153c0cb14c5002e065800b14cd094e1538a4e8197179415e82ff058a032c1298a168bcb0a9c52945db854e2942159cca1056507be64981ee8773320c1dc45d999020ee2279cc7f09e5174e63e84f28643316419044cd98ae0c8225ecc5509990cce62984bc864f2fe4199429997ee0c9a0f4cbf503d20a6460041e983d230322e8cb9b0b9f2e142e3cb6f09c713045ad42f9965e0be217bcb2d05ed0b0e59582c289bb2c9c16044c1800e138c26e8b2509822cd226ec4dd1685138e5a68b4e848b2bd412242b995e60ae2156caf105590c4657682a8800f170c188800715d6138c57d4007800e2c222e1cad50b832afc2dfcaa90b7b2a4c2ddca8309c329b416eca59057f04b452442b793de0a3a096c4c3025a0b7415f8a1113da0ada096c12d1475130e4eb83e79356270210cc93f04310cde49e821885670cdc15984c319550ace1598cb2866f0cdc1f384c319510f9e1598cb086430f9c636832118c50f9e1f38c76899b1334635832118c113361f38c74897b12f4634832118bd12f61f38c7286670ccc14c8c04866707a46084327864e0a64601432783d2303a18bc31705322ffa18bc1e918150be617c831709822cf218bc4dd16950be65a68b5685ef0bdc17c84c116750be626e8b4885ef2d345aa42c385860bdc2608b3885ef13745a342c3969a2d4a160c2c10586130459b42c389ba2d12160cb4d16a1091612282c109c62c0a160c00716210ae619982b909c62c0215cc007161d0ab619382ad09c62bfa156c00716190aa618b82a909c62bf2154c00716150a9e15382f90196285416142a7825a28fa147c28f05ee0b0415c8a12851f04b451e4219855a12f410c82a9051e0a9c270443d899a20e2218cc650562319a20ccbf105022fba20bc6b50d6210641aa42d5800218dc30c8600856b20f42f082b4852b1f6442087df0fb60a5416a405b839e01d4034805a85d721041758416885f1dbc3b88431085d09ae37f870f0e1a10f413545b9908e1f6439387c886a307441a84385870a211a2bcc52d02be27ac4f484a50946139c077883286030c04422425788de151412b447b906611ec46083528aef20e42bc88c30aed034606880d4874b0e9442043ad875a20f2039c1d300e516d61ac884686c30d8442345898b1220ea2bac5751071161e2c3883a8b0b161441d45b1800218020f6c1ed0f55) (q (ReplayFast.packedGroup 6 0x792069c31109c1019e41a806701a5166e29e859a8b0b161441d450f8ff6143a434c7db0a19219e2a38508833f211c33487fb033d21963fd839090c70c4c2ac486197ce0a6242ec3d70a390e1e42e8840863f0c7c1c3485f8bba05e2354c6690ffe1aa242ec6a1099616ba415c839105614522cdc4090b350256149826e8113022404a883290b71064313485996b22d8242bc41d1085215615f87ef07ee057452b425b84b613a441f484f97a621363f68be303d11e263c48c4284b72f3412d8bce9097007400d89eb13d203c40728833094620d2424c3bb07c6210a112cb81044a2e0a111cb8304462e022e8cb8111462e0a18bc5d1062d192e38383d70c951d2637f8748906320d4383848c905f20f415d88cd0a2d20b607184b110650dc61b8883888af115c202853d0b3502d605a88328e230d2c388482b91b612223ddc83b154a13ac3b4caaf15891c9641989bf0ed11bee3f3872487431eec41f4195832a0e84428407381b601ca28fc4d50f32147c46c8522875f0ebc41d46798cf219f40e2459b8cfa10ac1ff40a78462075c37d40a5814a029c02b80da890b2b2c2428aa5155d0f1e1e3883483ff075c0ff4215842a166c0e542f185e22142414cabb016e2af221ec1f9113a07da011c38f087900860108023015d040e0818836904f01d403b81c0804b015c01281c8904b1f9c6144823881a072a3bbc2f30eee210a410c47108de071240fc6ff0d4511ce2ef84728b3f210c2d088d50b3d087610e81f8841f1724208847880c7018c1074145906e0c640a2481d8a8e1f6c3e948158aa21ff43e94145806a0512407c7db0a2920360a4852290171f643e94809850e1b623b3c7990549110e37f84428b9b1c7c21ec7fb0fa5051e2e681468207040c21e88408deb11c41ce454196da2e345ac85be88c7118c37a416d908e1d9c33d850c82c715040b6883a808f02c402380b282bf29a4535815f02c60722223c49b088d09463ec825103be21023fbc1df062607d2027c145009e051a3e5c3d709211ee606f80e110a10d6e423836d06b51da606382b70abe274a22fc1db0395066e03d809310660254278407d833613c422f807d10651c6e41f87db03c510c641f87b90ae10cde41e845d1036140a113c431066e089a218c841066e30ec31887cb0e350b7622784f0806f10c452b8833006e26fc52382dc8c4b0cdc3b445db866e1c6a266c3370999106620c8624862f304c20c831686670cdc19941e9883207a2188c4310bb508663a68310800f10c43a68219000e2dda161c74d058512a6218821909522b7217bc74d05ed17de3a685f684a710c412940cb8862032a260c2190e9a10c42608bbe855310c43a68219055116de21882190b6d0f9e218821907cd0b0610c84310e9a0b045ce412d843210c409647f1843210c42548ad68fdf10c410c82dc857f10c410c82be856f10c410c82b6818f10c410c80c6877f10c410c83bf156117b600585ec8b9f10c43a682190b9d18ce19b863286430cdc19045d9866e176225ec337097918a660986288c4f304c313429988320a62193c41917da0c9a3f6cc1318311f9e6098c1a8fcb115422c81c486f70dec1948297038e0952172c2e5107904e641b8129108904de09b81390381168e2428a8f1531112641a80a90796112205bc5a50b46072a05ac0b710ca02d23efc7fd033f1f5c0cf43bd97020ef45c14135908a0cd409a83e88f771bc43dd47dd87ae1e64323406380c620e23e8c4250d4d1f3e41d87fd09be1622251c9eb094627a2157c9a713520abc22988328f9b072c30784328f973124625841d186630da3e4c3ef0f8f18240e5478f863204a42ac45858b0a236c23945418a8220e22f5c77705ea210a153c70f0dfe0f7a005c4310bd60a9c52b87c50f1e002a153c2a700151f160ae8a44886328342188a0d141e040c41b4431908210f450743378862211210cc837066e00e410c47c3851220ca3c7c2530195109e231842707fd161e3c7878d0395157e4f580e313d105f60be858088cf118c23381c480830104014855e884320ec21085868f7b127c250885283c720fc0f187bb882210da3dcc8c107dd1ede196830c8f6b18743b641518a2a05442ba46fb83d60752144c2890df620fa3d9c02d0abd1eb6084810508ed0eae41a842d075505f60be85828f570d941b141a1907a06ac09481a08b332114094828f862a15620cfc71f0a4d0476351819f0d5a04740e54227987618c438d8c4918960eec6188c3683e7089c0f942159576166455e40c7842a031c1474037866e00dc10c47a996c22dd23d3cc410f1e310a0aeca6902ba29aa1f9c35507e51e9635b84230d511e8e6128c3681f3086c26f80f88f4329a429a8a6a8f372a4454c47959076134c292815507b51e0641d84d30b120554292477f8efe0f6a06ac0db01a9166e55d859b1579106e5e6841b179d1dfe08e81170add047e1f7811f086d01ce03380728ef71ce428a47798c962394326476b94d214b45354769908630cc1dd862b1872312438d47678ff60df442147658d5a047435147639576168c55e459581b602ca07cc0f90a49163e2c785948ec30f5c41a44d79076164426b475380c6104405840f193d627a407780f103911d4626281c4891f054c24745958b2a214a2b0cbc517ad017602e85608e9f0a4c41a474d96420784591474b8656) (ReplayFast.packedGroup 6 0x24243a684c08b6f0abc48485b687cf0abc48483e6825b0abc09647f1855e24243f847ef855e24243f742bf855e0afa063c2af018d0fde48483f6877f242415783be8bdb24242f6400b9212002c5468aa28b9f244448482af0e9a173a0f7c91303dd0f3648983cc925b24445d0492b92122a2a494c9091511249e4888ba29117222c0fe4925882217240a980fd08f1054e2e4850102a611ea3d6c7ad0c910f4e38683d30c8d052605e814892471eb41aa81cb030615ca44bc84706c2225c2834921906a0a4c131491f82a20d5a104c83908221fac403890c81a3082406848f1830e2432440c265110209b2445c28911e11dd60c381228e2f210c26a8775118906060c681808cbf0f3c32f45778b221c5a0a9c039005b0a240fa4027805a024401341498aea15dc1b8888a8277210c0a4848902a604ec462491d820614520bbc84309aa05240bb8153091105660468262829305240ac8176858309fc36c42a99212244415782a90b82245416045878eee074c2c34435899210d248dc4e70b7716ec1564919906a1c1c3e54917908e19c443449158ba22db2489c913108632344028c8e922732341be8c8e92232e5c4888b970cda2e62488c83f045e2e62487cab509091d3e235844f0e9e0f7a247c159091d165e2cb81931075048e2b5850108f203f4091490d8a2a048c2ba490b907e1994378856e921329fc0b18a80920f211418c87128b4720ec5538ab30b450d6e423822b06b5236641f83c104da20cc14088d8920b080c0fe4903811a20d236ec6dd0d9a0fba480c825187123fe31b8639038923a605f80a90d421e14420831311d123f601c81f491f30e0c1f7477390821dcc29746bd82561af247bc5bf11eb16f410c4039807220da478c03908f123be0ef81fc91d30db40ef855a91cf0abc41b815f109621520d2cabb031e2af20cec193151e2af454c8768812720f40dd8093033905ee0bd81a50b3d238e149807b04cd23860e286790b611c96157883513a6128c15f42b7855e0adc39242af934e26a415780891069119654d8aaf113d058e0b184651079236e2ea8b7891b3104424548d786da0d6c44b836091ab178c3cb8008919f150c2a281c4919b20fc24588ef0ae10ade15b80c709462752465c319060923160bb88e90b01230e095812506e5198641d85e90cc11f9e13987e6918320f42e48502917f20f42a3850289032e042408b82917b2e3c25c8b81170622845b08659105222ee1568ac515b522e65c082f1170521c610581f889df13bc43848b781fe0b3a45ac83f082222ca156c74d055908663a6821885731d3415c45f58e9a17d2122c74d04890aa63a682a885831d3416045959066013c2ca48b3907e1f6c21b48b19862210c17c8c39044e18c461285db1842107462448af8e0e05e2456c845062a0c1a37dc8470fb619a429345ff96c22dec25c85f9174617fc5da860b178a216c5eb862b10c21bec2ed4397908e19c41cb479b95921214275879a8eef1ddc2f581c891570de41bb85aa816f02dc41c48a989aa14a429248a7908a0c6409485588f2b20ec3ca88c90f01229630886b307d51d8e3b1883891470f5c2f0814291432e043318b82913f2b1c54784e6913b307c6124885908a221435f47098e1217a441a489b8c720f5432348999086160c47b85aa912b0f3c3318648912730c416d8c329123004c0078372911b1f5c2e643f1908a1d2c44783f09117040c167470b8f4a1c2a320c6410215208e32286d8840f208c41f40519082081c18980510ab5104e09c8412911310a4246482390460d5a403c83f0d66201a443c845063204a42094885863220da40ac81b1029220e2e285d70a2d152e2a5854d038912ce1b8836d0a3512b625684b307c51d3657481b315cd032e3a680cb10fe297a065c0cb14ed21fe5348a6b1126295a43ec8390a8e1f6c20881030b921452395c22b0e5504e609c86bf107912ae2088479106e1724094883c894b129425581ca8a9320f42ee84ff05750d6629c85470a9220ec423837704560d6243dc31303b207d20f5c61f03d6191a32fc7930cbe1922020c12b008121e64198287006a0cba232c5491071118623084650389101e20383fe8d4b1a8c47686a490ef1c3c37f826c90eb2f5c430882482bb291c069883714e629d40ae8a57098521ce140856e90e305440e5462987ae18a2437c683054521b601c80c0900f182421847e784fa214234ac27704d918a62f4821a875720d438683aa8be7177c15d45ef8be617bc55d8abd15662a9c44c8aa4886b21043ec84348c4f211434a844d0aae0ac40bc4419883218a2193c3270c510b0e1938626855b0ab4161474d819629e2314c7e70c510be63f38c2a83d307a45e88be485ef0bdc3a682f916d51fb617b8b668bab0bdc5b241e983d21fb214ccbe90531114e044845310690df6403837d107511b6044846d106906ce41b88390baa06cc419446b811211ac41a438781420e1a388c08f0e2101ce00e807288c71994204846282db0ddc0b647df863220da16ec83d0bc20b72224c0a10891010603b80408f1f1e7c2ab46ab8f1e211234bc7df108d181e39086068d130c4c42243ed87da211232dc67f0cb518d62a284090d11117e355884486170ac418542f18cb21204331845e85df310462182ef05e11386337869686df18d4422435d86de1ec41ae41e583c2)))) (q (q (ReplayFast.packedGroup 6 0x14a6294852b10a5101e472840692fb0b7c2da49399072150c2e4893892ef031c15b89d5137e25d62e482dc92df17fc11086591705259e06384c292bb2e3c495492f8fca0a042b248a18456179613b88808217042c324422196da2d642ff85e917022e0c273822112f908565b68b5912aa17545bc85f907ba182c42d863516c212e45ba892b178a2f5c4308825125e30944268bd317822ec42ff892d17022e0c45085bf0cb2088410a895c8643309c61b8c4b097a0c8415e85e505fd25664ac8bb0813b20e42a1809c8bd317fc49688a10b7e20a447a43ab906a0f5c2f483aa81a3080c06845e5879a0ccc6228c470776307c2f2494d9086200c30e8898924f2f1c5eb416194d20584535489f85ae24723bac83508d601b22cdc8210b3516f643e82ce833b2a9c41d85bd033a227a103c0ad013e081a124c455049117d64a68a688a5b29a42968a6a89f3132c27c4565907e15943ba42f78bea0bda122c24505ed17de2fa85f6858b09142fb41ef83de0b1215ec1ef05791806493860092a7249c5db492b924e2ed2065c0cb12550ae657082b8925329d4494492392ea21023bfc77f10752486491883e88f711ec41941238aca048a46bc987108d03ae075883c915311ac49044ab895620ca3bec99310791d6e4b7883c8eab254c41e406d80da20f22d8c7210b61193e333864e8e9f11743a7474b91ae211a388c74b10890e1e05683868ce7020c3884073803601ca213c673084d08664bb82188a9f310462187550f0e10ca1e9c3d305350fce3ad83f28a7b20ec2a7842b0bba0eba232caa70b46119456f8adb057214f2248c5d711510f2e1e584908497080c1e040f193d627a44b380f081cf1df4621403d807a039c1254473907610b42394999836606ac2be41f382a20d5204ec09d107100ce01981f2932331ec4c847f18fe208624cbc27f11c5222e4458832932b2b4431a45859076200c2ee8584801320040044909850209dc48449938bba14e415d488b911607e2438c8330416222c438496b92d611924c8cbc717ae21841938625131f21345e9898d977a2f02484c833041e140407e89088b170d54350858b0395262e1d9888c92131fac4844449906a02a4224498984560a8a254c7eb100d0ab625482ac841f083c419498786da0cec44b4985845609dc3c14975908e0db444b8975059d260e35b857293030fdc271497f89ce25f638e83f692f718744bcc6ff113525de54787f092eb03fc19d48c58e1e098a34ac22b0d29105e20b834e893f0f4428e43fb893e111c25084d507f623122c5c6150c12162a4b9c83b100610b42f4858589be16120aec15d125125c626e85fe925b2e34496496f889e01b24b6c6f70a0125665b0895892d7129c5624969850209dc45a419d87ee00140ce815e8be727ac07389e885fb0fdc17e8a6a81d711842f940e993d203a4075457986e20db447844a789d62a9a17eca470af220da17dcc4118860f8c17e82fb094d259e00284a4927708040fd45bd954e2b1444f893b1051064e10c85bd031f2aec55e88290326063c2724965805602c24b1c2f9187125860fa803908f1257e32c822112bb086438e84f30b79253e38e83e690ab26f4523894f07ee001442a495b8ed60ef232bcb811706228432b493b8f420fda2e8c93b08f1150649685d10a8125665ba85fe92af076c0e4457987ee0abc2bc8a6892ab2b7c15c49538a7217242bf495194e624a24a7c9bd1066291c41b83f7055e1dac25d494d877229aa213c409084d17fe5c5892c85170a2c35040218042072229ec5d5055a17fa213c53d084d252e1fb8a9a90bb178442e44f387ee139a1e6c4f3079923de47b85c090d716fc45c85c08fd32d8c5ba47e3971624b45d8471d94d229ac0af81d30a5918d656d82ac8bb70fdc54d8aae81d703ac428458784be07d20fdc1fd10d607ea19fc62b104a1c742ed43399882161c62142e58cb21d2214ec7e90fc6214a14dc1c500ff10a431a406d8bc20b9446e838c80b301fc036820300b20ce414d829d067d1dfe2c9877e929316fc2e0494784fe07d2433c8470fb6219a4a2c8470456235a2cbcabb0b2e2af249fc8430c2a24fa004c5e30011250e32c86110c9125065c0865d17051c2e386870a923b156c1688371123924fe3c285aa8c27184c32c86488fa320f446788c0880f1adc3e842498a9e101a11fc23f0492225a49ec3cf073524ee07e83889273104404ec7eb013905e606b8178926f0a243788264926b05cc2da49338de211e2203c42b080d2486227845d124124c614486f104cd193e302864e9227216c315488d8cd22232488ca47055d1dce42086090ee516c630286190b61242638b88c7900e081a406c605086d14b629685350395196e0aa880c892f181432d4449888e11241e588c7092d241655d8ac4820f03dc083852091cf1f6c41c48b182aa122223dc47b007200b601683888f07241413644ef81f213ba23bc0f708ed1df63be878310a5227630283a08caf19640e5458f8b2616442c786570395028e05186d88ba7174c1e6436586ca0da442848559212239a2ffc911122617fa312c9131161089e48982f9044e189444e42af92120abc42a492f9226089a01bc2af121200da3a6c9130c49176e48985da8b8324442e0400792120abc3a6800689530abc48484a88c03244430043dd92220f72260c911055e) (ReplayFast.packedGroup 6 0x1adc29683f709c625ac31a8b6103122a9c04488a910e1022641c88330822061c5d48bdf107a1724421861d15a213a45ac8a8f16da2de42fc83dd0c16216c45e892b178a2dd45eb886104422ec45e08bd3109a189463d854705ba0c8448f8835124224941e78089118a192202cc1fb1102016413641899072177429c84ee8293089c41b8579025220f40518841062a04e441c832306520ddc2c88149058220da0a4c83308f610442e482dd0292247441a82e705ae0b6444087e703aa06340db86bd02e201a40c4422796b220dc2bc812915a2028c4208315107220ec2758a4704a62a3c5528a5714be04e441e85390b62130c4948a990f7618d45b085dd062e314415882c1106626f420883ab0b9220bc16e87c9029201f44ea88d10b26098c5ef86570e1e0a4c4528b6d097615dc5ba80f9120a089c4214579906e028c42083150ab111ee41e88330de210442e4845d015611ec4928579112d16c64bb883c8b23058c2a385b486430c8441c40d580f60352295c841062a25141b685bc89b30dc43ed8896862f20ec2ee8539062d134e41a83d70e1a1304384847f08c103a607489ea894f187438687dc855b16ec25382ac898b0f5c21c44c18bc213ec3608461111112e635e8558895714cc29044498142112214ccbd3053112a603d8094893f178424f44918fda2de2241cbd5053111960b8805a864310442e48150862f20ec26985910a55089e2748a4704a6032c54e8ab3159225542ea8b79171e254c5de8bc517ae002c2f882f70bfa18043108861064e30cc52b8837055e139c47a85bf0b822ecc5e08bd3109a0be41138c3918f618c419087ff062e1cd43d084c0881b1b043a843db91920f6a1fec08d01290f4e35086af0b010e6e2068982866f27ac1fe89e88147211441b82c101450bfe20885c910550af6271896a82871b040a181c4835706cc0d587c8837b0f3c331877882cf05bc1c2415382e20e120a1c3d50bba086a068c5390aee15ea051c837108a028c15e81bd1072050c41985c908221fac4de82b718a20c641588a47114e156448386bf15a2230c52b84c302a61afc41982ff066e1afc41985c908221fac450888109520a0421b860501a20e140b1893902ce247a19bc835089e17841eb870d0926189a17fc5c908221fac158883b0a720eac2ee87c90f2a2284440892f0502136449e88c682a7210c0e8892f0f921fac41984111086074449785b1083a30c45ac8a4704a6032c00589bd056e034c4948a9f0bde0b145ef84e90c3a0f4c41a89d51142220442a8ba90502242421b871f0e7631ec60f8bbd08c9050e18c8985066a20cc2e484110fd60ac4453855908821afc46188a90f06054c445828110e6049c1008203086e061c49281cb03aa098c30281431205082626384c4837b20cc37882bd08ba028c422883706320ac445385590882241c35f812b0412210c41c87eb082217240a9820f124a02ac0e8888b0f9200e441d81f50b3621cc1d08187024e18140e5849109aa0dcc43882ff03aa187c44c81bd0dfe200437486511026197217fc1c1039e25ec0e241438b92178416e814307a2233a104c845106e0c642ac812b057a1afc22088a710661bc422e8373107210442e48153124a02ac3e4883b070a166c0b18208857b20dc41e88a6847f0af417f4167925e249206cc84309be2532051c837108a229c41e88390146151c18c86bf0ab2036441b8845114e20e405180ab058220ca06cc2c1118620cc2e482dd106a2204450896909521814068c833107a151c2e482dd106a220414084110fd6034449c87e481a3054c492890c815720f42a385c9066d028e41b8845114e2b445ac8a4704a6032c0058a8f153a17bc162839b120e295c52f8319107a1afc2ac88390fd63144158877f108607440b38837108a20e43bf839b047e229c41e89071086074418c86bf0ab21fac15884110b921174378865f0b36242c1d084a90c0a12e42e4841106320ac406680d90956120c36c82ab014602ac06885e10286111a25cc8cf038a145412b87390e7e1a6c34e85a0847f20cc13f86d882cf2f7c16088c3106626f420885c9056e130c4948a99156a12144aa85d5047e20f42e4884309be200c3e481670fc908fe5538aaf033a18d45b08b7b097217e4300892f1116257c11f88a100b209b24afc8330b92104444584e9151e2ea4495862110e22db45ba896f17622642497c46b0fca262449b880c904713542d547c9907a14e42ee84f08eff0e6c42288370632229c41e86bf0ab204ac22088390fd61dfc1958837114e0c6441e86bf0cbe0b04419477f8582230c41983850822172449c816302e215d428a82dd038220d40008881114224ba32fc637107a18e446788eb0fd610442e4893908ba1bc43e8815111fe13c440c881304ae175c2cd890b06ae098434d865e8b370c64404823f12c10e6e42288371072229c41e89071076177429c83190d7e0ac43ca895f114e20f441d8539120e177418c86bf05621e542ac87eb132620ec2ee85390fd6166c26c8939073620cc1e7880910460d543bf87c893270b0446188330822172449c83ab09e2220445087e5050220324afc8430b0a03e426f8803084a072c30a88988b3718dc2cd88fe920b2d642ff892d17022e0c4af85be833b067448248e5820e072a382c1af017114ae1ed88c90e0912964f584a513d1)) (q (ReplayFast.packedGroup 6 0x2fc103469b863221121afc84706be16d228dc8470a3623cc28446558d3620f21f0c3e1108d1626119865485d313ec174405d80ea01721edc83b07b61622124c66b049101fe335807e841b08345e6450f8a1e211a00cc019002a057a00dc01f0036057a175c14903c222ca08fc1db05d610040e58371023d1d36441883c8e7f1a840e586150b3d1ce60eb893b0d2512762e888f087d321141f4888f0aad0de61bc849c8c4b20e446786250a291ab60ed83f8899f244441b44c78ff61ab2206c4cf098e103239ac83d0a8e05f2106cbcf04b60832382c6110c9219640fe46e1807207da34fc7e5075910f618c843c8d370e3446e82ba891b200c21286a481c7123407184988a4f151c3ec85268cbf07540e0465580be11920fdc8470ffa07ea318c31311dd189e422831b0ab118961b887d9112d187e41e844f118114fe09484ff107904e609c85588723211c29f87fd07210d46421879911310ba62aa835081bb21040e481dd05d100c6419803101ba02ca2fbc3bf0c690fae37f83ea8be3078446643b58dfe0ed21d3c6ff074d17965ea884c8bbf151c40545c1901e20e2155c2ab1115019641e806505690e76238846f05ab0e3c0e2839d05a9019627f830680bb019402e4191916e210203bc7d90d0e1f4a014c83300ee00a442887b90e09062e3ec85c080e701cc0c5819110a117362a381c50d0e132420645c18cf617322dec83d0d820ad22bec26111f10816410857c82230814088840c8b77136c20645b19036225a2cdc1b30b9221e441b45939532168c55a879a81b3210c3cc80d88b1f20cc20886f10711065e0d98163032e15f22c0c2630782114c41943bf856e0c4452f895115360efc4b5883887ff15141ff42ad87ce0ab22bccaa70fe1039e0738c408a6720d44ea855f02590a0e14187c282bf057c41b452b84ee1fda277c637104112fe42387d7097d134e0e6838e897f1a1c284428985122202255c37302b10d261a4817e890b0f7430540418082070223dc08504c90e5e423854710360e5a239c8470a8e0ac63ed82b0882b211c2a3886887cb021413f826e8763151c446429b86960a6a1cfc5390bbe13c217fcc5109790bf63c48c4085cf1fac0f1428b8ede1dc414542d98242232a16bc24d0486141a09aca990ed218d2097c335026a04bc1f4415985260562097c12f03810af65478a99057a20e2158c50d11f6142213ac5c908ba15f210dc2ff1071034605084cb01a1085601a827f016500160028837120d0686423881b122d052e158884482372e3c30040d591ea13ac41c4005800a20ec06a85391071035641b883d114d001616b883b0296177406a88430f3a00140d08677023506860d08845106e0b644208315184220ec06a88430296177416b8c5117be0014523825314ae297c55280cb0016211c63d8239114e11042ac8ad110722a3c09584eb0b622a742f884c3156624a45648a9912aa1eec17b8bbd09d2198441a82b304ea2ea410a411b9076210c10d811b07aa0e3a16cc0d5108620ec3ce80050296177441d884309be200c1d7869f11310b5e0a5800509fa13ec1a541a18cca00120cfc6e10dbe0aea0a5c837107a229a03cc0790341046e41d88430ffa137c1d887cf01f2046c0a540d5907603540cf85391071067e0cf832b108909a632a858e833f2d645528a4704a6032c005883b107213ac2f88a8f153a2acc56485f7000a19945ef866918f6199c06a866b0d821e7c13484e9033e177452b8a5f106e211462888a705822b442d88bbd1066228426185c9175224a42788a990fca1eec49c8c21042906ae04488330bba06cc0d588d10a2d09d64cb8293106609d413142d184fe220213ac5c9033509a633384d283df09d41488268833f0014334884681d70f5c23f80ea82b7027c20d40d5907a20dc453405995321eea002c83b106e056c42188451006137c02c82b1108e07bc2ee8551073e14f425f8473033e01ac08d883510820c5416b80f904361e5416881cb07b221f408080050c2a0d1c06a883285af210c27e86c1071e0f92168c83b1086137c40180f90f2a072c49f82d083df20dc41e88a682b707bc5ef879f09d2291c1298a5714be2a9441d80cb001620dc4228c5100b20cac4238c7916da2d641608319106626f41d582b70986229c2208559125220f4568812b02722a7c2ee85510f2a2acc2f7879b058a25542ea8b790bf20acc5d483dd177a182c0ad883b107a177442385510ffe1f5c29387290e4e1f941d685c91071056e4208c21082a21f442d83bd05a22e3c16d892b02b50ace1a085e4844f0d54299826084430f3c255826083f7154429341ef908a20ec41b8059108e07bc453883c83df206c2a887ff11ce14320bec7e51181052e2c0817d0296072a0c6c71d0b6d06263b08830830f20d44e982fc82ef07bc159415b978a21d43a641498146210422f8059906e15e4092812b06e60162044c83d0b9211743e440598146210441b83151072089c26c8b59148e094c065800b151e2a742f7857902522b44162883d0272295c52f82b10292210c30e8059058220da02cc833137a10442e482b7098624a454c8ab5090a25542ea80590dfe1bc423d80ab08ba166c21b892510e20d5c44d817702b6233a02cc841062a2a3c54c883d107220cc2e48411108613645688c5116b20ac4610852b177a01641408873030e) (q (ReplayFast.packedGroup 6 0x13c22a0c935108d14d6031805f116620e2184c8f50fe21d8c1844527906a0f442f086a881f703ec32344cf94d229ac00c85350671130e2a085fe895300440068341054512662ff892d122a16fa18fc27f09510a3614681b1063d10de41f86690e3510d63fd8526885b0dc41b683e087ef20cc22e820e872f211c1cb88fb03410ece0b1875110710d261be87fb06bd0b264f589e9109620b445c40b7818602da15ec8470cd21052106c83f041a052213dc3d7093108360f0843683df0df43ff8348833f09fc4714057806a0c6413f8056833320f41d985bc830f164c4aa4173906611743c4416585920b344a3415d8d1a06fa0a7c323065221420a0c4cf09cd04fe21a8840827b1ab410641398c3a1e6444d41298c3a207a05cc27b08f501f62fc85fb122a2de2025c7cb106900de01b89d3018e057415e8a47009620dc483404b94ae01f42618187075626fa01bc837120e02e44ea80c702ba0af4094817314ae01f452384c310aa157c01b845d1072172441b804b027203644204139908a166418a81390f9104a605c89d5018e057415e81730096210c523883702c604a452b807d0986177426f83f710aa29a4535876b0f42058403d8165107221141f4814b10061e7c268888f118604f430a893f03de098c1a8829710820d941694129906e241a05cc0b9137e0adc0ae82bd106e04a402580b9137e0adc0ae8173106e210c442890701c504a603e890714ad03ae383861911fe191a05cc04b0172058c330884281c71e6431440b9906e058c0b58839107a1d4427f879c80fb20e4523883702ba130c32c83b907ed012e02583e9106d016615b84c280971ecc02c89d5018e057415e814f148e295c26188550abe00dc0b984ff07ee20e42e48199106e0ee432c808902c6177403e804b108a04ac1bf40598f6620dc0b188450252223c09c80590ea220e202cc7b3106e211409083d7025220f42f0888f0272052c4518a570256012c5238163106626fc15b815d09860af402c83f7000229a43d0813f028220e41dc865908fe03ac230879b0e0e20cc0a5837300f6067c37186d3085a1b2c0f580e30c22075405c81e10de5126638684988f6720dc3ce40d18b9210443f580d08f3f211418c85588f3b211418c85588f3701ec1bf475588ba1d523cbc45d11810c1e4228319060d196641d8aa702d62a3c5688134833b067431a4173907a2b4c32c863480b305cc02c89948c63212c2f989570975016634680588aa7297c4a8446d84fe11ea15cc95505721964568440d8aa6210215ec839151e0af431a846d02d62b42043c087011e026c2aa840c82630fbc140813089eb072c3318630816702cc02b84f48f2b1fec33487d28f1324cc419463989fe22b441b460f907e19941f745378c1e180c4704531908e05ac19844c194d229ac298853710a5129e45c85fe8797211419a82d8851720d4350828b0795062641a87030bc2129c0c483d70c7218dc21484c10ed207122c6c8a7106d03ee07d865089a3072c2bb84250b190dd626a849e8663211c1bb835e84131344104425586620dd412a45538a5e234c2a946fd8bc21122354c6fd10690c260d280f081df210c35484d506a2156a057c14b061101860778061015d1e1e1438035089500b63b0802c81db0e3c076478390c621123bfc14b07d11a3e45188e48b4b20d42f08469031115ee47f86ff0c8d10fe1be87fb0d1e211a0aac14d02aa15ea1dcca6b14d22aec55e85970b4a0ee2058c833036610fc058477b8d8e23d2067c5ff019e2e0a363c5970d8d0ad641e888505691cde31b83a68dd304ac3d946e786fa1fec2da46e1908a0c4c2ab46c789d620a441d8003034a0722354c78710451a6e42188030c3a16aa27ac04709ea1aea32cc16b00b320e454780588c2f071430b88e08c8b058c2a381be8bd30fe4001820c8a3320e43ed84110ae90fae1aa86110cca0faa287c7370ef50ebe41d83af084a200c26f879501f2072c35086150ed911b641d8aa509d6246a233c8470cea12fa22dc3190cd90ed64238671097d084e18c803500ad04c62b8843100c602c203cc6390dfe01e433d82130dd2206c41e813084271e6403c863904262114322861d0dfe0f540608319106d084e27e883d0261030632386530182087c3704131914e20da076c7fb0a1e237c28c40cf8bfe17a432c8b8080f301e434d883680f31bfc30e867b108a01e41da80ce80f301e441d40cf810e022c233883508e220f40dd846d0f32226c2ab8213019d01e6043808b08ce20d4238883d08b620cc07680d70c72187437f81310d8e05d403c8836826311c441e80d702621b9c3ef830484a30a1c12840cf8422033a203c4250d6e1ffc33484070d511de625680e68ee30b6441b449d907e20cc22e86f10b92104424e85008ed30f5c3cc83948ec300e41a9466d82421eda157c2af106d0df61be8805108507d643981e103e9190641f809f015a0d543348570894b02fc056855f094a20d21dac06b076915f60658a4704a508ee41f866d047515b62be883e8acb15b42b242ad855a20e22ddc0870b7506ae0d5883c805b00b441943bf8fde0efa2fbc7ef0bed04be097884481a3030c06844c1898220d231fc63f0c8105f60be883c842b0854419427584ea20f23a8c97510790b6616c884482a7054c423416782ce211a1cdc39b107d00263cb8008840f) (ReplayFast.packedGroup 6 0x40c0358837108a0fc41f482df05c60b840dd883d022a043408981cf00521d641b0883906e21bfc221807110322352038c88509721a4c41f820d0d6a1bbc369863d0da21d3432e83b680d700a4422875d0eae1abc035832b12f101ae1f48836805320dc01486af039a1c7c423808310760ddc277883d020601ac3ae875f0eae1c841f883e907da0b8c17083d50d82147442e8175106a05fc0b1816f0d1a20e41b981d511020d841238283107e03f432380f3019a0b441074029820614bc0818115021a044c0e7871f108e020c41d837709de20f4422806b06f6143c014871f108e073c11a84b9106d00a6440816706c20a0c038883906e220dc1f4832305c60834123827106ce197c014814f0b92060405e452f885220d2287c2e107d220da041c1030a5e13bc41e87230e42020c28781428a5f10ac357450f87da20da277c8a7106d139e1ce85a2878306cc2814269907a13f4036410382060fa441b41b784d215da094c67d0251060641d81b70301040e1e084ef0e3e211c08184e70e1a20d4450816305be03f40228235097220da1e0c83d0d5620da07ec83f0e1e0d8443b858107820dc441c82831066083c28084110b920c8407e850f06aa2362277c6ff0205139e38f884712fa08dc11a84b9106d040e3ae87590d460b8438f88470eba1d6411c81030d261a9441f41038e3e211c11c82df108a0cb439187210206073c25c883682071abc0e6854102ba040c41e44b9897221120ddc06b085210ac41a883b037605ac0bf44b9863212e201fc03f12c9031e0638951125221fc4b344e3823a297c4948a4712cd136e52382b6830f17b40c3412f96b204ba0c8c395073a17bc2d1819089672e44495449d9722254a23bcb910c01119e5c7895280fb1fb403e44398fda2dea20bc5d500f90fae2ea8b7a87cf2b1c31a43bf8afa2a721d9c57d153d002e2be800a8197032c54e439d81962a7a1cac0cb00150abe15784e287230abc27342b7855e2a6a069c2b701a50c4615b8310818f031c06943438a6e071219dc56b0ac90c6e47f88a082bb057442340ed81da211a075c09b01d50bb624e883885d323fc30b42ad877e0ab2169c16b07650a963aa883c81631724058425181860faa122c09908cd08763b38842810f1ca404340b7814202da104c4390d1d068e38f8390830f17bc0c3419192aa09120c3c187048904be09782c515a220dc453412f948e094c065800b0bde2a3c54e411d818e0c4205dc0db0175045e30e84c6821f07842454103828620ea06bc4fb0bc21da2057c8390822170202fc3e700bd004605785ad002220cc2d9845d08d6035c41f822b0545035e44688410d121afa057c837015e155404d80d7107e19a4422861d002220cc22a8459071e1fec23583e902920784081820913161f5c0d185a9100e045c1e782508207211441f8841062a15644618937086e20e2057c837002220cc22c8455038a211418c8103046e02ba081c0111066115422c80d7107e19a40e281030c0a11ac49b88b51071040e4208839002220cc06b883f0cd22114370878308d61f6c2088103118620da081c83f126e083206bc01110661174235822b0545035607a847680a30c4c028821c811f13fc37c8836808309fc1334011811e035c42288370082004438780d5108a04bc41b83150ab1035e33d867f0cd2118441f88a1106900460978845106e0c54047861d00221fec351810f01ae03cc2ac81c500021af206bc7fb108a04bc41b8041011e004406b86f906860fa206bc61d0d46043c3cc83150c8e035c05781c481ab230c1e040af80021af42ac4041825e211404780110ff6206c234846f08e21bfc41084ef073a20d41c780010082151c41c404180460c5435e80af03c218741b887470322156c02084d501f60472047c7fb0e5e155409782e901aa211404d808f0f3216ec26d8103054a1ed4176874306260b4a174c72f025e18743fd846b103616cc2d487bf08be1e6426d83950f6a14941e7815708661c3c13f8266825f21143fd846b10821c7c19d87b10f82206c2d9812f04121cac41f841709661c7c18d830b05d112ce3b9883f0c3a0f3c41b85f9022d105e19d812f0b6616a43cc8395120e20da0d1c3190e2504be30e87fb06761efc2bc86a3021e1d9426384b3103616a42d9881710221ec4420871f002211ac395883f0ee609fc13288910f32177c3278605034614bc3e6876f025e18fc4838836825f0f3c324812f082d177e23081c5106a03cc06b819f0c8d15e619d881b08d61c3c13f82668967211419d881b08d612cc4228627024a20da259c627106e04ac1bf434391861c6219dc8410e3e1fec19d8669103a20e208bc66903960d5432081170d4d0cee41f884108d60cec41a84690e550cee3fd88a10bbe20e2174c4db05d21cf43da40d586e212cc3ca883e80bf03542bc401180be0044006846b06fd09463bf839480bf073c238838f00be20fc334881b0ff6207441c405f8686073c238838f0cf611a441a85891076205402f800d00220cec128883886870034008846b068518560f0865e89cb212c2f984e50975156e42080af0eda160c176855a82871e640a145df88de11c41c7881b03a21bd42ef454b83c20522231c54b08c5184641e86c10ea117ee24588cd050609b22fcc1e105810b66422832d05b116fe42386690ffe0f822dec51711a2))))) (q (q (q (ReplayFast.packedGroup 6 0x243c4aa81cd12ba189c2fb44b18bce12c42874619954e26f4069883313a61c9415b8618853b0adc55741a3908e1f640d14261907e098414e465d877223d2327c8f5077208622f3c50f0772291c2f3464d88560fe2320c80309be1774268463f8c3a13541a483508c6b230c454456f803a1c7214ec29d0add059e4de81f91066059c4a584b193d627a442584b10be91866557819c854b20f42ee82a4875320cc20283a88c2f185c60f4493931a16b2211cbbd0b510f7e270814284e320d4381849280cf0a4403341c9818e2a644de8833155e22ec1f3801f0c31019e138826e807b019c01e81c8878f108c1e340e5852602341ef4067906a039403345f3937a17cc419463394ae26f441b8a4700b218a2066c9bd019a20ca316c01d12fd18a6523839082470c640914627803a005c38e45f3906a274c25181408bbf2db44aa88db0806257445d801f07790ffe3eb83fe8ba70f5428f45c197be0acc2e98ba90bbd16fe0808bb0826f04dc3c145bd8be6017a13dc44f0bc209ea1c8c9bd10660e44279427b8846126c13d43918ed60e4417180bf097503f65d889270b8e218442780fc86a7213c07e8963183e185c2e040fd984a16f42dd80fd0b7d0426084835281fb312420e80fc8c472d6415445bb8b7618bc20e8c328c3312ec1c846178776215a2f2c84f0bca096c43585c28c03211c34285b88bdf211c3ff86fa8bd30ecc2d145e784a222ea25ecc3310862ef4201856110c20c9c5d88bc1097906de0db87488bbf100c2b041bb90b206ea25ec4bd109e307c4b183bb0bcd12f65de8c33178216b443089010c5e03f42ef44839866210c24189010c5e15e411f8565097a31246258c4118861e9c61b82f5184a17a40f445e78c56179a07ecc33108631246258c4118861e9c61b82f501f9119e423881b08cd0c7642387f305790376420831d01b90a5618982948bdb15940bb45df8af2177a196c60b0ac2216c19645e78af231242efc5df047d170631785c08b7f165c2df45df897a15922ecc62f0b760eec61845b3984a16ca2eacb59082d174e42d88610c5624042e0c597189216fe11f84bd0af907a65e981e885f30be431645bd85f230ea2ddc8250c5916ce4128c3a8b5b2f1c5ec45a9978a188a2d0cbc517b10e561ca85ee8017002c2f7459798f218ca2becc790ba515e663d86328ad731ec2ec456598f6174a038c6b100e115062a0883c84c7098c422420f841e2112157c5bd1079094615b82ae848b02a4128408b811609122adc2090dad0ade06982b68a8717242a182dc8aab0f7431044a7835e085224fc4a717610bce179878d0bd6127a2a0c8170bce15fa257c29f0c21119e42387ff057903ae5b689d5106a119c07543f790661bc41fb40e78ef212bc073453f8c9223ac3264537801617bc54783be8a5f2d643d4451d8c12122a261c2c9043112de240818e88cf252400f81a5077909f613e826c8377119c0dd849c890327ac25b89e8848f0bf41238852886b00d418e81d9128d03c655782b701e2252a080cb6316ea130a05bc833006a09fc0ec8101010a02ca00fcabd016e2aea00ec01f003a1202215c09f0142195a00bc0bf0186195a00ac015002e120220fc8470e3e10d2201cb5903990ffe34385be867f107c20183fe865b218463d833e80c3018441940f1803603c2113c32d044d04a6401842b0251089e09082268a33211c3fd86fa8a1f260408944fd89322ec205eca5f0179135e41d880309ad10065538400866b0cd442244ef8a8e206c0c5401380260aca271c5ff093911e64548478893f0ef424f43fd84ee0ff226ec49500a6227a0e6cb61039911e614484788803252c2004259929626020afc25902bd03de26e849881eb03dc07a4335866a1dc20e6c43903990f3642286ed0e2509e64228278851f21141474173806a00e40b940f581ea0d4a199c3cd18a20cca25ac58d15a112ce2f9818e83ff0c6413b81fe804320cc01a8319042600840fb416783ba059a256c949034a165c240449f8d8e23da221c355088511ee4ea80ea8207040c41e40fd81fa3092073c4ad109212d40734401955e044a1f6c12b106d0fae30c80fa87a720f4234806c86ff162441a4373908a049437c418582ea17740c2431596c20faa131c31504c50b56161862a84c704ac2ac412391861562075c05909e623d45b6894905920aa2057c83d0a8e1d4204dcb6309b900360758835024620dc04580990136003416a81e1107202ac1608832801b20f43fd88a1107e19a400886190002110425c808d001a08dc131837f068e02ba075c123107a1e6404c83d701d60dcc2a3883886e720dc41e88850002110425c8237061a20cc3a88838861b09fc23d41238d5620da057c833107217242a380af0a320a2409142e3872213cc42585f4841314fc41b404b906a0f5c104804a848f31043c58c42844f0c64186420f8656155a08dc11b037611da0fcca4701a5077652b84e2839b257425981bb922a2dd20c0c313042e07740fc4167948e0ada0a7c3d31085034e0698951125221fc02c41158bd603f206ec40101b9044e547883911760f9c2758aa709e504361be83770b41040e00888be81fb21342f48bd2819b20d44e984a3025902f64a887c5018d020e41f87eb0ae101c635a8529044d01ae27e849e80531c7c423806b039e20dc0148235097100a63ae871f108e) (ReplayFast.packedGroup 6 0xbcc17b85ec8123024441a8843019e087441d8833060e20f4180888505a606fc11b8235097220da183c8a7106d0c0641b8839108a0c64048883510661aac41e86bf015d0bfe5ac81ea85972f7c4c78962855b2eac3f1421d906602441d5411d977a0ada07fc21d1085001e156805f16c6001a05bc0ff059602da05ec1dd023a02f217ecc4b05fd0bde624856a85e7312417f42eb96c610e216ccc510af10b2662885968573314426642b788ee16a2144c3dd0b5109e623b862084930adc48742299296243a0f5c499093906ee24c8bb2820304042f3419b88f220ca0c6c6351079061e31f884282d714e4320403d807a20d208dc3ff108d004e4c38846801f003c009410183f2136a075c2f70ba9024e4aa81870ba9024641b80911066033c04988a1107202ac45340cb849a0522053c7d50fe61f4a048c0931086029c41d8531107a20e444280910195034e42288410f060fb446b40cb96da210c0498845019e029c41d8531107a0cc40b1816f02e220cc41c85c90c6a228422e888509e226f41888a8f019623045688aa718a220dc5238037063219b41f4868901a6295c0c9800f0462075c34985a303222d8c08088d712462ef44aa807d0872046c0dd8c1f08461bfc0eb814b148e033c42189bd0dc61b7c0f580a30a0a2eac5358bb109262f0416184830b862d6407540a7906e029c41b86ab019e20e404988a11066221404440a78d5620f204ac6bd060d02460498843019e029c41e88330b9208ac13b867b012a1f24048815d1075048641f87eb1019027641f88330de2199422e85d1118d024e0498837107a229a049c093106e229a049c9bd024207e4188839d151e2b440c3859312aa20cc41c85c9012614e441f841114ae31444228ba9019e30cc4218837148e0c6402c85d507ba063441988390b92024c29c883f082202743f588850f921f94333816a831b210461083bb110a02243e4875117be11ac4ea86e1177a03dc2ac84e90806230c19689370cd20baa0b5c0cf108a221404985dd107e20cc41b883906320fa420885c90ab208340cd88c3126d0486421884504f2048441b4167907e1fac337889c81ef2a3c4de8a4701a62a6441b84b11071006e00d84e4812703dc41e80cf107605ac049883682c3028c35e830081ef210c07b884508b620da07bc837107e13a45d489bd03f2295c2f48537019e058415c82f70baa0f7441d8a8f02d62b4441c8843106617240b1884502e218d44ea81c9080618843448001063215641f48c510822230c26c818d02ce291c5ac80f6831b13744204167906620fc20885c909d22ea404e87e502ce19a43328bdf0979059e41985c9107e10442ba851505da0a2419d41619086033c422883b06ee20cc41f8839069a070c18c8411114e0fa42ac88c3070a02ac44082810419020e302808281ef2d8407b89d5154e20ec4de883300b20e442cc88f5096e193a07eca6914d6058424340cf907220dc4de8311108619f4067884108be07e41ce839514ae0eec61084ad108e151c41985c90d0a18d44ea8229107e13a45d48ad118a218e4619826308822ef4523805902ce243c4aa82f70baa0f7430585c1151e12c2067c229107e20cc34284ad110a033c2e4824908b21f22067c83701fa19f44218639177a08a441f84e917521a14568883316b226f4188845f03f20e741ca82c5095a211c2a385c90c6a275452b8a4700b2059c4878955082e0f74305836f16da236c33487db100e2f7c6288c33154e17dc5578561033a21845b0832706a62dd45e08bb10bfe033c00e82c9031903f6114883316b2210c25688470a8e1724422867d0d0a18d44ea883f0cd22ea45688c510c7230cc4de8311183e20dc52382d90632034c52b8559073a016427f812502560e540b382c5121e255420b83dd01fa1c9c394844d0e6a1f945b68811102e1f2427888db154e175c2fb8aaf033a0bcc62182470e621bdc45a42f389d218842b740fd84522ea43428ad110662d644de8311148e034c1ce8395058a210c25688470a8e1724422867d0c6a275441b82d914ae01640b3890f12aa105c1ee83190ab204ac0928c1f107e19a42748bdf18a218e461988670bde1bec4088817154e1fcc557819d039a2d84310885b01fa211418c844c81fb2db45ba86a31882310c17e84cf0f4e17ac19b83bd0b6e17fc17980fc8d4718842b742298cfa18e413b8881045208b441b8689908a0c6435e85588d0b1aac41b467d9066211c05588a7106d19ee3a788328cc3195c4ae4639906620d425688470b92151c31a86ab106d18d6422883305ba13fc31a88368c47211c33f872707c112b625688368adf2ef42e044ad907a1aaa254cb6d043212b431142a98ade0aa204bc097095107d60fa8570892f18dc24b42f39882310c3d382f28c6b0c642ac46338c4e08622dec01b12b5166600a85bd12e112060d288ba832727543198a57148e20dc4de883303261204327448f8412172431a87c88327291c4ea89bd14ae18cc2de8192878b211c38f8864843b18743cc84d5043a0f143d7848e8967166435f83ac857f0cac31c4249908e09241ff41c9954e26f452380d315322abc41d8837117606740e482bf015212ca32fc8470ff61c7c3eb866907c115be2b789488b7b275441a80190b7912c64de84b1106517de4ae81cd003a005c38e84008a1f0c44069839d056e)) (q (ReplayFast.packedGroup 6 0x125c1e68a57015626fc338881b0a8e0ad429989d5106a00d43ed83e9110a028c0f08053088e20f42e585c503662ea45ac812f15a2157c1e680ab137e295c12d824912aa105c2748b6d11b6143c2aa803503f219c43ed881b0bba178c553827f053a0cbc0ce80630f5222cc2b886eb0d6a1acc1808247128208643f18949124e171c16a806080a70aec31d846b08de208421c81310d0e01dc26486b50ff216bc0d6856c8007019c223883d0ce2151c421881b106e0c643ed816d07d21564051812b018e019c3388447107a151c421881b106e0ad441a8497117e208426483e901460784194830f08de1b0415784710b9a1444289874d00ee1fe434380a7010e1bfc18c80350fb605b4010813f0b5e06b41c1856d041a0fbc0f880630d721a641aa84650c92000c33184b903ee014c142811100e61dda063c1d9059a1a341b140618532240417982b902ee0ccc62287a303d22ef42e14021908a20dc033802100c1022e235845d0169018644b824d1011008641b8035022a019c3388447107a02ac40d8547106e0c6401a82870042111c41e854710360ad441a88370b120812010c08b0732208445f81b3018e20d42f089190d922024030804f049e008208ac52b1081031e223883d103622fc033859b049e202205cc83d0a8e040c158406780ce2112040caa7018d019e41b8067107e00d421e820b07d1019e422883f050e02e4136870f088e20f41e682d1106a17841eb82a308d602040338799110a0cec3098837006a07fc25c40b9888e20f405c881b107e019c223883d079a211c0c48589106e0b040eb84b88173211441f84470172211c08a817d107e02e43a5417d907e019c05c8841088e20f40e8817d0a8a20dc16081e1031505f64238287106e00d416080570632075c41b8447107a0f340e88189027219e403d85890c0e1af4410817d078216520c5c1390d5e0ba205cc83f01721e1c41b40b9907e02e40c58447107a151c03388410e3e1f6428d418b888e045205cc0b9107e077c16088368173111c41e854700ce062c4204067908a20fc03388430172054c10288368173111c41e881b05460204231883680cf211405c8847107e111c0338115907a0a8c45088850ee9033e08a8901188216ec0674067888e20f4421883f0172211c4428359112e0f4c13a830f06ce0dac41a807b06f6019c3dc8851094e20da102c205101102e605c883f03be211416088368173111c41e8547107e211405c8837058211040eb846d0d120ad41bf4463858208160eb8688817320fc42288410fb2111c41e85470a361ca439388370582075c01a8447107a1a24220888501721a44102445b87ae22ba226c70f0dfe01021abc83f06aa1b4c1ab860f081e1f1a223c837110d10e6343813f03890c8e2b0864d05590c3e422830f0646155a0c4c83508d20622012c0470049109638183d70f32187447f8652836f06dc2bb441b88c607121ccc729073102a641f80c30152106c00b8ba9124e14bc3f143af8f3200a41d743078dfe210c3cc883b062e14f42c284df0d3623fc0a1842511d20c1a211c37d06a10c262b481f485c72a9c171883b14ae197418443c98fc6005c1e443ff94ae0b8c32740c7818e06721fdca4705390b8e52b89670282129417140c7818e1dac2ed43df906a1c1c26243c583a20f7a0f5c53500b506fe27181bf03d503b63f181bf065901e64238671056201e407640f189d2249a063c9d3018e03c441a4137826e211a158c8470ce20ac209bc7d9078903b62a680ec812f21140078097026d03d637f80910c3a20cc07d80f5080a23fa1f5c09107f620ca1f3c83f1066111c3b0835503e90f76453883683f720f42ee88470aa22114048883307ba1a5c4208839062617243ed81fb0e5a1afc34f43dd8cee19d40a14391907e104423587e512620482111ca8f154e1c545b6883b107206743d48222856f258c31782c9056e05da112c9550721088e3f18223044a005c0ca83c985ee1f8c31688f482b72ea417b8bc10b5a218420c815b078f258c31782c9047e0ade2be82f305fa0ddc3d1425996da236c3d48403056e216c31582c9047e15f4179890104b221821d5c861075615f20adcba905ee2f040ad43b3978216b44308327109e0be44b180ce829f01ac0a74105937a07e432c801f02090eae48082f28723100c24085de86ef185c610400b8016096e0fc83b2817b02f41d942598ac216845e68bcf04b62f04362849e8227096408942ad8ac2124c27482ac82b72ea40ad40098e0200221a9c091106610bc4b683c88107020c41f4237937a0c440fc84e712aa06445ac841681ab03543d641a58ba20a044404109954e1f8c3138236820b26f40fc8aa7107620cc38a88bb07ce0694272814081eb03d4324810502110d3641f87eb0a39043e087891c867720d4386804a81af035c14d42ff907e1fac38b835682731bfc09c428996da1fa417f401b94ae26f402c81f908021dac52b89bd00b207e45538833033a100400d829c82bf0a2424281cd179a2f3c12d815f08010cde41a849b078d0cb604d84fc84f313a413c430787d6072a11bc9bd05ee130c3f1415b82b602b411b430189821b0c29642f796da16fa0adcba9107e213c0ad823796da179210ecb6d137a12a42de8948822b240431782d902ee159417982fd18861e9c08a87a2837f007400b877a819f) (q (ReplayFast.packedGroup 6 0x111c41b8319006a1564102812b00ea211441b8319107a14e44428441011206ac1a2404b8006014c223883d107609143328317108a20dc18c803504fe0b0436a86e5009607dc0f086f307d2052c0de4053907620fc025c845088e20f429c8837006a11742358885040a06ac19e4003908a000c029805d04fe111c41e83cd04da0b4438788350bc2221441b803506321dfc1f481f704960f5c309804a80c32f04427803e80bb09fc223883d08d60992029c84300a620dc18c820e80a7111c41e800304fe0f34135805305a220d444285e107ae20dc01a831903ee0c2c4a1804a80a7000c13f8447107a11ac1324023908e1e1c0118475086d008e5ac8447025e2b441e68a5713aa07742f48955082e1e1c5d4848516da236c6198bdf137e14cc2fb856110c20c9c15b884f04462f02001c0031089005e1798565047d000e22380670006005c332805300ba20d40118847106e00d41b986e10292076413f83e504061aea011c83d00fe11a4332854710361f6c134802280bb0c7c00b40538006019c029831f002d014e42088370632014c41a405b888e0f3452b8a4713a6259c0ee883715a20202029c447107a01fc27086c1088e20f403f870308d20f340e887990c3a138447f83d701ae09fc0604021882e255406c85e8802f000c223883d079a0624001806700ee01a44238017004220dc37f861d0cca136418985570f0605241f681d90972029423283b700c61b34106403f8b66176416c823f0aca0bcc17e8c4111261e8a00bc83700ce01a442386ff000618743cc8021002e000431b83a700f619441ec86e90149005e223883d000604e44678bbd148e20dc223883d079a295c0338069108e01dc01f89d5017a077437f80030c3a199427480871842157c1898b6d00422ea45ac8ad1112e0fa43c186bf029204ac13a8a8f03b20b1c21f815d0d1a26fc2c9809300c212e462087651862255424287a9080601742fa801700b622e402f8bc10586252402940a58d1a1bfc30e866509b20fa425c843f08ca01743b2806305e218f410640a392ce04043d48016810f20dc0338003010e01da045c6650292155a043c03509c2111c41e81d1027209fc0e281cf10f612e203bc83700ce000c42084e1088e20f40e88069108e008433281390dfe07142048257063221043f58077050208342ab40778c3a0c6401a88410fd61e6436c81f703ea078444a869d06aa13541c3802906a101a60018067088e20f413f8837006a01a4223883d000613bc42040699036151c33887db02721e540118303088221ec0e783ed0381000e001884480c3111c1e68a570a6620d42af89d515a22a3c08040039086000c19588370632155a001c003108900de1b280dc800720dc18c80030042019c223883d079a00dc41a85e108d224641ef8847107a1784332803f09b2155c442814b0292116c34781e10d661b7201fc83d110a0f4a01bc8370632210c001884700ce19940a986890aae00dc0ec8148806f00dc0018847106e0c642ab806709b200844208665014607841d0814b063200d413f807b0da61b8c0fb820d037a018c3a98357016a076c0524037906e000c421803f006d005e3f180ed003a005a02dc7a9175202a449387e301da00744a7403f886a00aa01bc06710821fac60f8a470cca13a42af88371086000c4238b6d186600845d48b59088e20f41e68a5715a209fc1bd807b00ae09bc2fc8bbd070a191415a8291074200dc54789d5137e1ea41df81dd049209440498225090a1584161803f0c560b640bb856505e6240414c8bc10fc603b400bc017129d00fe03d8c4118860bd406d8215036206bc177402b82a612e200ac56110c22404067862f17820b643f18177002a10ac2b2833905e5000e223883d106e000c42080350a8e206c15a8441106a00ac12f887b104d00ae223883d00ce19c42a3884310360ad441a8885000621043c180ab106e016c3ed850d063200d40b68061106e111c41e80ab0a8e019c40d80030ce2210c15a8835110a210401f802b032d00fe01a827f086a00fc344406184fe10d403082c1086a1b540f081eb0d11018634486c9133201a40ba8185016601340f7402b8632111c41e88410f1e00d413f82c100ae10d436a86e503ee078434482e5037a00ac08f80db0115016e223883d079a151c40d884300ce19c4442874d015626fc0fc8a5704b6000c4208a8f15a2164c0498b6d16b2255446d802117520ad4299883713aa20d42af810108061ea413c83bb18420c6401a87db186613a4030884100ce008402d4061917e09fc32a89990efa291c2e582130bc60cbc553806302820ffc0fa80ed0d6a1ac435989271282130436382a90586173c315806080b7111c41e846b06321e3c338854710360ad441a80350fb605b413186e1061e0ca40a481e103b21a3434483630f56016c29a836900c60a0431e86cf0f7207d40de844503e5000e223883d0a8e206c0338671000616e403b8067000620dc010807280ef20d42d2838108520662039c447107a206c2a386710b720e6441088bf0b9617140d987db0a1a0c6401a80ab063a1fe413f86d9065e0784031856d03ea1e4c34c869d12f219cc25f40538c560182001c447107a019c33885471086206c41b87db02da01cc001802100ce20dc619805280e70fa413180c70145014e60f8447107a172c2e281b3148e) (ReplayFast.packedGroup 6 0x2ef40018069108e1a0c223883d0a8e211409783cd14ae2b440218313106e01d441f8ba90fb6008c2ee84670bde101c5ef88850f0609fc21a82c100ae1e3c09286bd010a073c017844d016222941d6871d0076046c1c78c21148e011412989bf0aa6096c02c8a8f04520074089895500b5008e011870d088e20f41e683d70bc220dc01a884500ee010c13f86bb086a01d441f84e906262ef40018069108e1a0c3c780410ff6187430986bf0f4a042a020cc330081011623a81e280770f54079885e804701dc41a807b106e00d4422804304fe1aec21a8bdf00e6308403a883f09d22ea41898bbd000601a44238683088e20f42a383cd0f1e11340118817102200ec28c81170c3a0c0c35986b10d6a1adc44a86bd0396073c29485d3071d00ee5ac8447025e2b441e689d503ba17a44aa8417090a216c553883b00d2210c61983bb0c560b2411f857d05e624044308561044a2a3c38a402380ee20d4422807b04fe099c14b883700ae0b04021843500ea20fc274803506262ef40018069108e1a0c223883d0a8e11cc20a837d0d7e1a2401d8045005e02c445f8517004605d40c281b102fe013405d407780e63084021883700ea20fc2748ba916da2ef40348847088e20f42a3812f16b20f3452b8ad1103602ac1cb89bf108630cc0fc83bb148e17a402c8955082e236c24285f70ac20b0c31582c9047e15f4179890105322f0415a883513aa2a3c2af80a280e7010c41b8075107e13a45de800300d2211c3418447107a107c6198073086a010441b804300ea01cc0018069108e1a0c223883d083e30cc421883f09d22ea45de8b59088e04bc56883cd14ae27540ee85e912aa105c2428b6d11b6211441d883506f600d40b28bdf00d20a3452389670bee15844308419078e213c1118bc0808301043444073907e000c03488470d06111c41e8547108a206c3008073073220d41c0841a80eb00d4295884480b72d644218c3307760962021c00300d2211c4228447107a0f3442088370632010c2ee827f0582156422088850616015409586bd010a0d040e7802f089a02c441f811b0f92101c0798178808720dc0018069108e1a0c223883d1082107c6198bbd0a8e211403a8043108a000c4048055045a1a22021c83f09d201fc03b82c100ae01540f281e7047a08ec020c003005e010c13f8bdf17522a9c41d8845063201a44238b59088e0f3456885590082082405789bf016a07e412d8a8f018a17a4049871513a6016c5238485044a0b8c0ad4077908e20f440d8381076901d65b68b59088e2b4441e83cd14ae27540ee85e912aa236c0978417106a211441b800300d2211c3418841083e30cc4218c1f177a01dc0018075001e08b43444077907e2ea42748073090a2f7c42d8a4712ce17dc2b08861078e240442785bb17820b2411f857d05e6310462184cf0f4e0bd420083bd12b101d603488470fb2000c3418447107a151c422881b0c02142439488210a062024120859a802f07343d485610fc621845e0801680d3000c41b804a80c32184030401d96da17542fe8955003a1c74114406580ca20f2033c837108a090c119823102c10196442808880c72114461878280530efc553883b16b217a438a8093044a00a202ec0ed07920ee4279404f8fc618cc27e4017909e005a025c123108900a62aa8561008d00961618bc1002b18ac14c8024800b13f400a40038052000c00289731069001618f80048053001442183f1106d00564938861064e00541bb83b2800b00a44208063088e20f44428447000620ec41e83cd0bba001429c804b106e00a402782af0f3203e44208845006a0c4c26f805c80c720dc21a830d0881017626b866507b60d542b3830880a71e6441d84df0bba14e41ed81b700132064004404f908220dc01a82870895012e41b803500522104422852b107d00a64228447107a0f3400280031076012c223883d079a000c41d8005005204a41e2404b85a220dc41a831901c61afa014c0050006012c168883f000a111c41e83cd108a000c014404b92e620d200bc32712c60be400b40299076068c0e8879909be177429c84d7060e04e437f853d0c3a200c0148679038a23fc07d860d09a1011e42d8861006f18ac012c901002f0b6400b4005888e000c41e8025000a0b4413f883b04ca11ac3844031875608fa002c447107a000c41d8469000a014c3844005908a111c41e83cd000620ec41b831907ae177429c883f084e00c442080371036204c40c85570f1e1afc42380050a4211fc15781e111fe1714325845b0372103c21084f706f2233201bc83b088e20f441b831908d2177429c861f0d1615240328145016e0012018c83b107e109c1eb8845107a177429c87eb0062204c40c855904120abc2ab85c50296148423f88ff0c96116c0dc8005081e13dc2f84031907a11a429c85490ab1009641a82d104fe210c4228447107a000c41d88370632012c012881b108e155c194830f0a72156410481ab0bba0abc0448125006a20d41978063009e210443d8827088a011c01880df01c200da027c0031076111c41e83cd106a211441b8319009600942ac820900a620fc2ab800503c2052c2ee8539055e171440c88130fd6233441d85dd062e08841aa4025907620d44228447107a20dc18c80350bba14e4152868b0afe1524027814704fe01ec0124053908a)))) (q (q (ReplayFast.packedGroup 6 0x110441f841117520c645ac8417005a009c0ec8047092900b656889bd03f2295c2f48955154e20f4419883513a6033425180af07f62ef40ce802c808f08041554037800e20dc01883dd107a20cc422802110820a3c247883b0dc220fc3788665006b2114419883f0822018c26c820c805f20fc33288330de2104442283550a9615ca010c833000e20dc01883dd107a1724220883f082202440e8802f0042017c0138001046a1f940334021906e211418c8413000e20dc01883cb07ba20cc41f883d006a0c5c2658091005e1fac2e48411108a0c6401080550e4215643bf88c30336122431280c90cb50086003883700620f2c1ee8ad1137a07e452b8833107e20f401a80d10bd225543b58317012213540178bdf00162d6416283f1004230c42748ba9106a033403f80af05a610040e68555006e018c3738046806f2b444de81f9106620f406885e912aa07342748c1f10b600dc4308bbd0ac1019e44082830ba1009e42281590956230c013405f906620d422786fc80af02440e686590b6a1874211405587e21c5c3bf40478efe053a01ac007005e20dc1ee8833107a02440e8883f0fd6104442283190396162c1aa805d100e087c1a682930cd6199c1a58281106a1b043f283d103ee190c436402f907e1fac419883707ba20f42e483f10822211418c809111a21bc4332858f1216204c40c809d05ce17441d0842f034e1ad426a82ab0a52087c27c859d04c21e4417f873303d9001e4228837063200c40488833000e22844c48835114e114c4b9883d0b92178401a8837108a0c642098833005e2eac04888370062211400388a11312114c41a88a7107a178422485c912e609dc1f8831905a60eb40c380910b16087c0fe82d6806b21042598944805f20dc0188845000e1a5418c802f04120844182402f806220dc0038989114e20f404883cb114220cc22988350bc217244b984a314ae03344e98bbd096a2f7c4de825b07e230c40fc831105a60eb43e4835b154e168c0c88c1f07f625540ce807d030e00b60488833106a178422483e307f2121442d862b05b208fc2b282f3120221842b08b590399001e003883700620096220822b04ee015c39c83e8800f019c41b8031012220d44b98845103601340038837108a0c642094007800e199401a400787ba20dc0188091106a25cc41982d3103601341f88187106e20cc41a845100620f2c5238845012225cc40d804d0ea215145d58055000e00bc0e885e10892206440983f1008e00943fa874500be0ba2012c091106a25cc41982d308a21c0c40988190bc20a2c22481cb008e0df43fa805f119e180c2d7822b06b9001e1ee883700620f2c048883512e620cc25189d3137a295c12d8a470492211440d802f009a07442288703102620642f0828b0892172406681f906222b441cf87510322255430c8aa70a8a01f402a840d000e132c0e581830849001e41984a3137a20dc1e58a5704b609244aa8845012225cc0178c1f083a0fc4618831909da14ec20687e10ac615740f08a8f157a00b45de862909421ef432784c10f220bac003871712ba04743f1832307f20092033c3dd1079017e41a85e1012220cc29383d10f7a06d41a74055937a20dc01883cb03f20c4441985c9106a11441cf8ad10322128c4e98a5704b609244aa861900fa1d442a28aa7012225cc1698845103600bc60f804d083a178422480cd07e230c427686af0efe0d241ba8b5907f22ef4547831502be18a4327805480bb20fc3f580311066072c1aa88070c1208e446c405b8e2230c45ac883f09d22ea419680f1002a2ef45e0405784560ff202acbbd16b2024404d84e3055a00545e087e317561994221404d908a2104189878303be0db4167804901a5011e39f8090806300c41ee883c8063024442387fb1066151c018804d07ba011a026c841026e107c3ec8623045e1a0413b88810b1a184441a4047808e20d442388330b92151c2278541108a0c4c04887fb0a0612bc16e85e11022186c1fa872d057e156c0bd858307d6142c354404787ba211c41980ab0062003c0728373106d00c64238547106617245de80910ff6211427689bd107e2ea427482bd0cbe14640d08047102e20444208c210e5e1cb45ef833506de0c0c41a89d5110a1f9414983dd03f230c43e48ad10bd2255441b8237090a216c01880a1015a0f8c31582c9047e15f4179890110c215844ae8a4700362d6418a4031907e13a45d483dd15a208dc242885b108a04944de81f90bd225544198411108e1f6c334809116b201343b08a4701ce006c31581cd05921584018404d908a0c4c41f883303ea0d542e88281126221ec0464047908e20cc02385c90a8e22141ee82dc808f0f7441e40379082307c3d38036808b124c023402f8df204ac01740438f2e20f2020ca5715a2291c02f403b838e095200ac2c3002900d618c80670aae032c2d8402f86e6235a002c09b0009008e461828e803b2a9c5b68715033a1ea402e4003800601a44238683003a008c01788450626111c41e88470a8e0f341b78843072e14643fd819f08261cb4397883506161784230829b0a4e01ac1ba810707e500be422801d000601a44238683088e20f4420841f10860cac41b83e8804720fc0118787106d008e41f8841106e000c422801d1012015403488470d06111c41e841f10860cac1168094803b) (q (ReplayFast.packedGroup 6 0x18741888837148e016401086e1004622140d284d911021f241418aa709ce140410689550cd223b40758a8f16b21c5400e822501e215544308327003e308400a803f1882310c1f182fb109e1e1413d80190b8e20a423d4021937a0f3452b8a4700b220dc618800907ba2b4400581f9175220fc41985c9012218741888841183e107406c8b5909ce255407580150ff6040c40888170e3e167c1a985d7075a221200fc83f09b2122c1a687410e7624340868590802b001c274800516da26f418884e712aa236c2fb801397be15544898bdf05b208fc2b282f3120221845de8560801b00241e683dd15a226f452b800b03f220fc2748ba9000e2f7c0028b6d06220244419883513a6017c38480cd094625cc13d800d154e139c1fd83e316b2255411280eb0aaa20dc0ce87a9148e013c0788861064e18ac16c823f0aca0b2c1794009800e22842c68835002620cc2e48008802730c40028b6d0122211400388a1106a004c5ac858d15a2274c4198a57019a08ac13b8877066e017c07b87a90c3a1e641eb864912e61c2441b831908fa063c00388a1106a02444b9858d001a251460f89bd0622274c41984a303f20e741ca84e7000a2b444aa80eb16da2d6446d805f07c62a9c52b8bdf151e17cc52381bf11ea087408e81bb008900360028845012220cc0068547095d004e41b890680130d640c64007800e20fc0488013001221044198007107e1bc433283dd00ca20ec3708035106d004e423807910360f7441e400980120f7441e4009800e20fc41986650fd6059c00280910272233c17640079066001c22e83dd1079001e419800907ba001a004c84707ba02aa003c00501221e64419883d0b92007c0c48027106602ac026801f106602ac41e883701220744003845701b2050c0008020800f001400f800907ae2754419883d0b9202443cc81d101ea04e433c841d137a002c0c481f901562b444228837063218745b68aa70bd22554075802d039e0264202833f0a8a1a8401288ab06be05bc547855907d212e4082812b0462075c0ea80130c4a022c1708c1f0326132c5d5849118621fa414482f707f204742498007002900b6002801f00120f5c419883d0b9202443cc81d101ea04e40c480ab15a2211441b83190dfe187418d86af031607141db827716b20d0c0f0860500662eac09e8a8f137a295c00581f90bd200144aa80eb154e1c541128555000227540488799106e20cc0108c310e2e12ec096801d092600b460f874b046612e2016c091083a001c00a4027907614f43e482a509f6204c07a831b00a500962858511055d008619881710d110026419883d0b920014048879903a203d409c8679001220dc37f861d108a191c29f87370af61f444678405067e204c36683a9071200e40d4843d0c26072c28f85290fc2055200fc837120d001e5de8bc0800b00141ee883c800b00c44228833000a210400388a9004620da003c8330b9200844228031003e20fc002884107ba001c047875b106a0c4c20886e1106e1104011802703b2011c24a400590662114018801f004202440e88025107e1fac20885c9000a1adc41b8319088201540138293046a155c03388d8804b22a42278239106a0a4c1c84005906600845ac89bd107e2114018801f066a295c00583dd15a20b140fc800701220ec420884e917522f7c2e483110a06058c29c883b154e139c4aa8417106e0c641f884411862009414980270076000411a87d10a0e155c2da8881033609f41348bbd064a01bc13983c301fa06544ea848501d2017452384d50036086402b8004804b001c41a806d082500864228031003e20cc003874f0b1a228434a883500da082441b831904220c1200fc0211066007c20581d3108a20fc35b86f10cca0fdc485839b087600e41b881e110820142010c01f106611740188837004a00b200fc9bd106e00c41e581f9062220cc003802107ba0a9456881910bd225545ac84170b9220fc2088173108a00dc420818118422a9c04880b908ba1bc42e883e309d22ea418c83e90d7e00bc03680c3003e1dac41a89d5177a18c424283fb1176073402d8a8f008100de419800700420f74152883b008615142e4845d107e163c41b841102e60fdc33286f1108a0c640b387eb05ce1f44360809d055623f4134838d03b6085c12e81750b0e00f2010c021108a20dc18c8412804320dc1ee800710661174018806d004a20d2003c00707ba20f2003c837006220cc2208021000e22a42278235004e20d2003c007006220dc0108037107e0f7404f80bf012202b40b5883b108a110441985c908160c640318007006220dc0108037107e1adc422844110661724205831901221fac0e88055004e0a4c11a85fb00ce0fa2031c8410dc2018c04784d900d2009c0ec849504020aaa034c8330b92102c41a854300a9019e0f082ab0402075202ac83f017e027c0568833106a126c1f38527069500de419874f11421a5438783368043001c46888330b92102c010402d906620d42f082708043024436986db0dbe0e2409381190725001e003883700620f7441e8833108a0084420828f091e20ec04786e10b9220fc208806309b200b419085a705420534458402d806e20cc003883700620f2c1ee883d108a0084420806311522f7c56889bd03f20a3c24785e912aa0c440c8808f0dc230842e483f11862) (ReplayFast.packedGroup 5 0x13a45d489bd04b607e42c98005012612140038bdf10b62a9c41d895513aa003c0e4819308060bdc2b0806080032a3c41e8ad1137a07e400280910f32002441984590022001c5de8c31001a20fc2748ba917be18743f2834b00021c840b48c2101f6153c0144001801220f441987e50002003441f8459069620ec422800715a226f40fc800b0f06001404887990b92003c20884530c3a20dc011812b0b0224dc26c843f068e0354103813b0395002e4de800b000a02443cc80091066116422a8011000e30c4006883f082213a45d48b6d1082307c20e86af01b21c5c0e88b590bd21f941a58955010603ac46d86b70cc2004a00ac837120d003e4198009106a113c1ee883c801b003400a88350036210400780070032025c41e40159066002422783dd107900361ee883d1066002422a800f108e024422c838f003621040ef800708a61fec30e82a7054608bc1c5842d098e1e642cf800d07460f3c00a401b80360244007884710660024229800710de107a00dc3dd1079003e419800908a6001c4c4400980120f7441e400d908a0c4c04887990c3a03ba004c845012220cc2e48009108e1fec2a3800d0822197c33487db057a14644208811102e0c4c35f845f0aae0c2c00e800f0ebe006416d83dd123a0eb40f085d7086201c429183cf02a20d52007c00516da02440048847001a197c4208845000e151c22f800f16b20f7456889bd062207e428c872f03f6139c4aa88db14ae002c075883306261afc05789d5175230c4185801d184213a45ef8837148e016400d85f70f521554084885b01e221841e3884f177a2f02007c009108e003404888450cbe210418980070d7e117c185801d04ee003c440822d097220da00ec66901221fec41a805f11461c2a006c00d107e002400c8009108e20d441b8845063220cc2ac86ab041202ba00cc00704ee211c2a380910ff620cc2e48845110208bc20f88410626077c2ac855705b60e9448e8295009210141f084d305650036003883f04ee00340078881045a20dc25c400d907e20dc4228319000a20d438682770012211c2a388330b920244006884103be229c3cc805f04f60f5c45f870501fe072a00ac1df108a0c4c13b8091000a187432487050eca13d2006c8330012211c41a829f0122151c20f867f0b1a1842004c00907ba20cc2e48845000e003444287c9107620fc2088091106e0c64025844107d2156426c864505c204ac0c6883511020a0c10681c311da05c430a848a801b0054006883a802b0f7441985c90f922212006cc31001a00241e683dd15a226f452b800b000a02443cc81f9106620fc20884e91752211400385c917be))) (q (ReplayFast.packedGroup 3 0x21040e887e50696048449b804b106d001e4228001044e20da000c00d107e002400283dd0001001642386690fb6001c04888470ff620cc22a84590009001e1ee883c800b0e3c1f04001907a21140038ad1137a07e4005800900021c3c2c08023106d0006006883f09d220cc0048007108a2ef45d489bd002a096c0fc8a8f0b2600145688093090a255441e800b06261afc048879908b211540088c3117be18745b6800109d6200c26f85dd091a03e42c185ab0a4a0f8c0ab84330cae08e4099821b09b22d645528135002d00064198009177a26f400a81f9151e2b4441e800b0dc20244227801100020744610800d107e) (q (ReplayFast.packedGroup 2 0x2443cc8013100614e42ee80f90002012c41b40018122000400588450dc20b7c16d8313000e22143cc8009002220cc2e4800d107e1044229893706c2003c1b88781075e0d540874013907a20ec007804b106d003e048800100161b841708009002212540158836801700244198459001a20fc20884530122) (ReplayFast.packedGroup 0 0x83900060024006883f000a0f7441e8007110a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40000809000000090000000000004000004084024000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40000809000000090000000000004000004084024000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40000809000000090000000000004000004084024000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 74, 77, 86, 91, 98, 122, 172, 175, 204, 207, 215, 234] 0x40000809000000090000000000004000004084024000010000000000000 hsat ?_ (by rfl)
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
    exact (j5.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 49 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
    exact (j11.mp hpred)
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
    exact (j7.mp hpred)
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
