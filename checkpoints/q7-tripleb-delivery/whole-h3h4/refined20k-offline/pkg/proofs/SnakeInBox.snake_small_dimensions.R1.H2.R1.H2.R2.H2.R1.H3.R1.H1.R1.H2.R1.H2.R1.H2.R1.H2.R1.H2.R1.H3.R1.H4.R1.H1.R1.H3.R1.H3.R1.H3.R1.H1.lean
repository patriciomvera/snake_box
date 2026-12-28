import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ea1d439865) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xc611421803) (leaf 0xe35bf24e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x17e2dc4f897)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0x11562326a)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x640a813024043084)) (.fork (leaf 0x16228448889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xff5f73ec)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc658523e)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x133e6027c)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x15224444809) (leaf 0x149862))) (.fork (.fork (leaf 0xd214424809) (leaf 0xf15db256)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xb5d64234)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13a8c4)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b22644b889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x10ae0e41a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xd55a3246)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13de744e6)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 6 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 18 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 25 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 40 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ee1dc33857) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xe9dcc252)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1b235c6a8d3)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x11c63126e)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xda19416825)) (.fork (leaf 0x1aa2d44e895) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1318b2)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xcdd94242)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x1386694d0)) (leaf 0x1c237c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x5)) (.fork (leaf 0x19a2744680d) (leaf 0x160eba296))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xf95eb25a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x11d88a)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x12be50278)) (leaf 0x1ee35c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xda1ac32863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x110619430)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xdc5b1360)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x1438d6)) (leaf 0x1f23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(prev h 38 7 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 35 3 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 27 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e634c59873)) (.fork (leaf 0x1ea1d432835) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe65c5388)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x17e2ec578ab)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11862926c)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1322240c809)) (.fork (leaf 0x16a2644a893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1025fd3f8)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xc9d8c240)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13666527e)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1962ac45883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xf55e3258)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xb9d6c236)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x13b8c6)) (leaf 0x1ee3646b857)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xb215c2a853)) (.fork (leaf 0x13e2744d88b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10de14266)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xd8daa248)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x14167b284)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 15 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 2 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 26 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 41 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xeddd4254)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb1d5c2b6)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x139842)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e27c4b893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x108e0a264)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xd1d9c244)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13b66f280)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x6704e)) (.fork (leaf 0x15e27c4780f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xfcdf225c)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xc2d7e23c)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12fe5827a)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b62ec4d893) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1358ba)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xdfdb824c)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x146685286)) (leaf 0x1da3946686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 0 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 25 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 21 7 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 5 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 13 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 42 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63cc718d3)) (.fork (leaf 0xfa1d432855) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x128820)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da394568a5)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x116e2626c)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x12620c09803)) (.fork (leaf 0x1a625c49883) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x130830)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xc7d8830e)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x134e6227c)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2023e4748b9)) (.fork (leaf 0x1922a444809) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12c8a8)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb7d68236)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xd619431843) (leaf 0x125e44274)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xee19c2b847)) (.fork (leaf 0x1b22844c889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x10ce12266)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x124818)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13f6774ec)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 37 7 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 2 2 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 33 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 40 7 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14785e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x12a824)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63cc6d8d3)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11e635270)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x620bc1682b)) (.fork (leaf 0x1ae2644b893) (leaf 0x1518f2))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x106605262)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x122814)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x13a66d280)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x4e01c)) (.fork (leaf 0x15e27c4788b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xfb5ef3dc)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xc0d7a2f2)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12de54278)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023c440871)) (.fork (leaf 0x1b627c4d88b) (leaf 0x2b5))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x11161b434)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12681c)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x145683286)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 21 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 4 6 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 27 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xee1cc33837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xe7dc838e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da394668c5)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x11a62d26e)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xde13c1780f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1035ff3fc)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xcbd9031e)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1376674cc)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x2023f47d8bd)) (.fork (leaf 0x19a2b44688b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf75e725a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xbcd722e2)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x129e4c276)) (leaf 0x1ee37c6b857)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xee1cc2b853)) (.fork (leaf 0x1762744d893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x134838)) (leaf 0x1de344678c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12589a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x14267d284)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 23 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 7 7 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(prev h 3 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 34 6 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 41 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14624c41803) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xa212422809) (leaf 0x12b826)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x11a804)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x12263d272)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16e27c4b817) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x109e0c416)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x123816)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x141852)) (leaf 0x3bc3f8700df1b43586705e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x79072)) (.fork (leaf 0x1a224447889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfe5f525e)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xc4581300)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x13e84c)) (leaf 0x1c23646a859)))) (.fork (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1be33c4f88f)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11462126a)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x12781e)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x147e88288)) (leaf 0x2023c4748b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 32 5 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 111 [112, 109, 107, 103, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 22 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 5 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 43 3 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ea1d439835) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xe3dc037e)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x14227c4e89b)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x13683c)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1a22c448889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xe214427811) (leaf 0xffdf83ee)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xc758723e)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x13466127c)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15226444809) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf25dd256)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xb6d66234)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xce19431823) (leaf 0x125643274)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xba15426845)) (.fork (leaf 0x1722644a889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1338b6)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xd5da4346)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13ee76282)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 22 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 37 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 18 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 33 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 40 6 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x106a0b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xeadce252)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ea3cc6a8d3)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x1388c0)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e2644b893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x105e04262)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xced96242)) (leaf 0x1de2fc578ab)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1408d0)) (leaf 0x1c237c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x7)) (.fork (leaf 0x19e27c4888f) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xda14426845) (leaf 0xfadee25c)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbfd782ee)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x12ce52278)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xde1ac33863)) (.fork (leaf 0x1b627c4d893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x110e1a432)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xdd5b324a)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x144e82286)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 24 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [85, 95, 119] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 4 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 27 5 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfe1dc39837) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xe75c738c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f63cc5d8b3)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x13783e)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x19222424809)) (.fork (leaf 0x16a2744a893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x102dfe3fa)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xcad8e240)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x136e664ca)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15a2744688b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12d82a)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xbbd702de)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x128e4a276)) (leaf 0x1be35c69857)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1b627c4e89b) (leaf 0x15687c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10e615266)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd9dac248)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x141e7c284)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 15 6 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 7 5 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 34 4 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 26 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 41 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14622c41803) (leaf 0x148860))) (.fork (.fork (leaf 0xb212423809) (leaf 0xee5d53a8)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb2d5e2ba)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12163b272)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1528f4))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x10960b414)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xd259d338)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13be70280)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x72064)) (.fork (leaf 0x12223c46889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x12f82e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xc357f2fc)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x130e5a27a)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1da3345688d)) (.fork (leaf 0x1422744d895) (leaf 0x63e))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x113e2026a)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xe05b9370)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x144858)) (leaf 0x1fe3bc678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 32 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 25 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 9 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 5 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63cc69873)) (.fork (leaf 0xea1942a835) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xca13422843) (leaf 0xe5dc4250)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1622bc568ab)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x11762744c)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x18620c21803)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x101dfc260)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x120810)) (leaf 0x10f1ab)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x13f84e)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa3ec798db)) (.fork (leaf 0x13623445883) (leaf 0x14a864))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xf45e1258)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xb8d6a236)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xe619431843) (leaf 0x126e46274)) (leaf 0x1b235c63857)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xde1ac2784b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x10d613266)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xd7da8248)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1428d4)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 23 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(pinD h 7 0 (by decide))⟩,(bitC h 20 1 1 (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 2 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 33 7 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 26 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021f43685d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xecdd2254)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb0d5a2b2)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11f637270)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xea15429845) (leaf 0x107607262)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xd0d9a244)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x13ae6e280)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x5b036)) (.fork (leaf 0x19e2bc4788b) (leaf 0x14c868))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xfbdf03de)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x11e80c)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13d8ca)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023f44087d)) (.fork (leaf 0x17627c4d81b) (leaf 0x2b9))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x111e1c436)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xdedb624c)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x145e84286)) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 0 2 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 9 3 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 21 5 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 27 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 42 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xfe1dc2b837) (leaf 0x14685c))) (.fork (.fork (leaf 0x105145) (leaf 0x1298a2)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1be35c678c7)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11b62f26e)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xee15c1b817)) (.fork (leaf 0x1aa2744c895) (leaf 0x150870))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x103e003fe)) (leaf 0x38c3986b0ce19031c43046))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x121892)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x137e684ce)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2023fc7b8df)) (.fork (leaf 0x19a2744888d) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf85e925a)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xbdd742e6)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13c848)) (leaf 0x1ee35c63857)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x20238440861)) (.fork (leaf 0x1762744d88b) (leaf 0x15787e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10fe18268)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xdbdb035e)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x142e7e284)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 23 7 (by decide))⟩,(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 3 7 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 27 3 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 12 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x18628c41803) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd212422809) (leaf 0xf05d9256)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xb4d62234)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12363f272)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1422644b889) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x10a60d418)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xd45a1246)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13d673282)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x610a212422843084)) (.fork (leaf 0x16224446889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xc214427849) (leaf 0xfedf63ea)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x11f80e)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xde19c23827) (leaf 0x13365f27c)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x17a2d44e895)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x114e2226a)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0xe2dbe24e)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x148689510)) (leaf 0x1f63dc798e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 18 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 32 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 25 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 40 3 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 22 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 14 4 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 43 4 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee3cc718d3)) (.fork (leaf 0xea1cc2a835) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xe3dc024e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be35c4f897)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x115623444)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1a228448889) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc214427811) (leaf 0xffdf825e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xc6d8623e)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x133e604be)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1161f7)) (.fork (leaf 0x19224444809) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xf1ddc256)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb6565234)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xce19431843) (leaf 0x124e42274)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x20230440841)) (.fork (leaf 0x1422644a889) (leaf 0x154878))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x133836)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xd5da4246)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x13e675282)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 14 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 6 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 37 5 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 18 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 33 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 40 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xea5cd252)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ba36c6a8d3)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x138840)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x15a29416825)) (.fork (leaf 0x1aa2744a815) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x105603262)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xce595242)) (leaf 0x15e2ac5382f)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x140850)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x85)) (.fork (leaf 0x15e27c4888f) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xba14426845) (leaf 0x12e8ac)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xbf57723a)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x12c651278)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xea1cc32863)) (.fork (leaf 0x17627c4d893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x110e1a268)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xdcdb2362)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x144681286)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 24 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 4 3 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 35 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 27 5 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21dc33857) (leaf 0x14c691520))) (.fork (.fork (leaf 0xca15424845) (leaf 0xe6dc6250)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ee3cc5b8b3)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x118e2a26c)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x15222414809)) (.fork (leaf 0x1aa2644a893) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x102dfe260)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xca58d240)) (leaf 0x17a2b45582d)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x136e6627e)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xf5de4258)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xba56d236)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x128649276)) (leaf 0x1b235c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xba16c2a853)) (.fork (leaf 0x17627c4e89b) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x10de14426)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xd95ab248)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x14167b4f4)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 15 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 7 4 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 2 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 34 3 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 26 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 41 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x12622c41803) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xee5d5254)) (leaf 0x1f62ec598ab))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb255d2b8)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1398c2)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1622b41882d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x152874))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x10960b264)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xd1d9c336)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13b66f4dc)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x6a054)) (.fork (leaf 0x19e27c4780f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xfcdf23e2)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xc357f23c)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x13065927a)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11361f26a)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe05b924c)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x146685508)) (leaf 0x1e23bc678af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 0 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 25 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 9 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 21 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 5 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 28 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [120, 103, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f63cc71873)) (.fork (leaf 0xfa1d42a835) (leaf 0x1458da))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1288a0)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x17e2dc578a7)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11762726c)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x14620c11803)) (.fork (leaf 0x1a626c49883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1308b0)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xc8589310)) (leaf 0x3543a8570ac1562884502a)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x134e624c2)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x11e23445883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf3de0258)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb8569236)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xd619431823) (leaf 0x126645274)) (leaf 0x1be3646b857)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1b22e44c889) (leaf 0x15587a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10ce12422)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x124898)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x142854)) (leaf 0x1ca31452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(prev h 6 7 (by decide))⟩,(low h 85 [86, 87, 81, 69, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 37 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 2 3 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 33 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 26 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 114 [98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x104a07) (leaf 0x1478de))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x12a8a4)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3cc728e3)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x11ee36270)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e27c4c897) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x106e06262)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x122894)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13a66d4d8)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x5702e)) (.fork (leaf 0x19e27c4788b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xfbdf025c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xc157b2f4)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x13d84a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x2023e440879)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x2b7))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x111e1c268)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12689c)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x145683504)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 21 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(prev h 4 7 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 27 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 42 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xee1cc2b837) (leaf 0x14d693524))) (.fork (.fork (leaf 0x103145) (leaf 0x129822)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ea3946a8c5)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x11ae2e26e)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xea1541a815)) (.fork (leaf 0x16a2744c895) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x103e00260)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x121812)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x137e6827e)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15a2744888d) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xf7de825a)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xbd5732e4)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x12a64d276)) (leaf 0x1ee35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1b23542c855)) (.fork (leaf 0x1b62744d893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1348b8)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xdb5af24a)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x14267d4f8)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 23 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 3 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 34 7 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 12 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x18624c41803) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb212422809) (leaf 0x12b8a6)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xb4561234)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x122e3e272)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xea1cc1a833)) (.fork (leaf 0x13225c4a889) (leaf 0x153876))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x10a60d264)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x123896)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1418d2)) (leaf 0x1101df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2102202402803004)) (.fork (leaf 0x14224446889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfedf625e)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0xc4d82302)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x132e5e27c)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1de33c5788f)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x114621440)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xe25bd24e)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x148689288)) (leaf 0x3c4770ec1d034058070))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 32 6 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 40 1 (by decide))⟩,(bitC h 46 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 22 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(prev h 5 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 14 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 43 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf21d42a835) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe45c124e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x17a2ec4e89b)) (leaf 0x17a2744a88d)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1368bc)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x11620c05803)) (.fork (leaf 0x340580a012223846010) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1005f93f0)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xc758730c)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1346614c0)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x2023e47b8d9)) (.fork (leaf 0x19226444809) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x12c828)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x11b806)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x125643484)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xea1942a845)) (.fork (leaf 0x1b22644a889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10c611266)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xd65a5348)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13f677282)) (leaf 0x1ca38c62865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 22 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 37 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 33 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 40 7 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021e43a859) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xeb5cf252)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3cc6b8d3)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x10615d) (leaf 0x11de34270)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2644b893) (leaf 0x151872))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x105e04406)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xcf597242)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x139e6c280)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x87)) (.fork (leaf 0x19e2bc4888f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xfb5ef25c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xc05792f0)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12d653278)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xee1cc33863)) (.fork (leaf 0x17627c4d88b) (leaf 0x2b3))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x11161b268)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xdd5b3364)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x144e82502)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 39 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 27 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xee1cc33857) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xe7dc8250)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ba354668c5)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1378be)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xda1341680d)) (.fork (leaf 0x1aa2744a893) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1035ff260)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xcb58f240)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x13766727e)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x110a1f)) (.fork (leaf 0x19a2744688b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12d8aa)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xbc5712e0)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12964b276)) (leaf 0x1ae34c4b857)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xbe16c2b853)) (.fork (leaf 0x13e2744d81b) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10e615428)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x12581a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x141e7c4f6)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 23 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 7 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 3 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 34 5 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 41 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x18622c41803) (leaf 0x1488e0))) (.fork (.fork (leaf 0xd212423809) (leaf 0xeedd63aa)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb355f2bc)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x121e3c272)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x720dc1a833)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x109e0c264)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xd2d9e33a)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13be704de)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x7506a)) (.fork (leaf 0x14224447889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12f8ae)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xc3d802fe)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x13165b27a)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x17e2bc4f88f)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x113e2043e)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xe0dba24c)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1448d8)) (leaf 0x1de33c5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 17 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 32 4 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 9 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e638c69873)) (.fork (leaf 0x1ea1d432855) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xca15422843) (leaf 0xe65c5250)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x17a2ec568ab)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x117e2826c)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x12222408809)) (.fork (leaf 0x13a2644a893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1025fd260)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x120890)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13f8ce)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x15623445883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xf4de2258)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xb956b236)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13b846)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a233c2884f)) (.fork (leaf 0x13e2744d893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10d613424)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xd85a9248)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x140e7a284)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 2 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 26 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 41 3 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xed5d3254)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb155b2b4)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11fe38270)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1328b4)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xd159b244)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x13ae6e4da)) (leaf 0x1fe37c6d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x5d03a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xfc5f13e0)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x11e88c)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12f65727a)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b627c4d81b) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x13583a)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xdf5b736c)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x145e84506)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 0 3 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 31 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 21 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xee19c2b837) (leaf 0x1468dc))) (.fork (.fork (leaf 0xae12423843) (leaf 0xe95cb252)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1a233c668cb)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11be3026e)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x131832)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xcd593242)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x13866927e)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xf8dea25a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x11d80a)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x13c8c8)) (leaf 0x1ae31c4b857)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xd219c32863)) (.fork (leaf 0x1b62744d88b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x110619268)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xdc5b124a)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x142e7e4fa)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 24 0 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(inc h 38 7 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 27 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13224444809) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xb214424809) (leaf 0xf0dda256)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xb5563234)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13a844)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1722d41c835)) (.fork (leaf 0x1722644b889) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x10ae0e264)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd4da2246)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13de74282)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x2402803004003004)) (.fork (leaf 0x1a224446889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xff5f725e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x11f88e)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13365f4bc)) (leaf 0x1f23646a859)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1ba3544e895)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x114e22442)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xe2dbe37a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x148e8a288)) (leaf 0x1f63dc798d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 18 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 25 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 40 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 22 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 14 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 43 5 (by decide))⟩,(up h 121 [123, 125, 105] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x231c166439198da0e44637440f9966103c65a44298db61b843674427829a0fda212c6cd123e1b2a20accc303c23312209c46f07ad10262f785ed03990e76393839c87cb18f448a864287c7147c482852087af1994269851e878717ac2f481cc870b0e14434439f90d21934269850a873b1c940e64125824a21aa1c5c6f70df222121c2c50b120a14221bec837107622121bcc8710dd6247c374436190d219341b0436d8d22209c3e7430b861621ca1b2c38511920e1a1b1c72b03990d86434879309c2142a1afc86b015e0f4c08d433d87a60f542d7433b90da20fc2ff433983ae17742a8854c866702bc1bf433185d20b940e7411f823e21aa193c6fb0dea0742192c34107ed0c662878868860f1d9c18342a7854e0aa40e5430b82f21d0c183c76b03a10c16289886885ff21b420d8065034d0bf645f85f08547106c1f642a185460a840e542fb8dde21c20bcc8730e7e05e43a14213842609e614b82930395084e126821284ef09dc13c81ce85e7339467a41f183e22cf2176c1f116750b460f88b38858707c459b42bb83e22cd205dc0bb14a50abe05d8a50855b02ec527429181762932137c0bb149502ce0598a4484db02cc521426b81662902128c0b3147d093e0598a3c83d707ac513424383d62892120c1eb144508fe0f58a20847b07ac50f423b840a274a11cc20513a108de10289ce846b08144e64233817226c20ffc1ff134108c60ff899e840308044c94209840226420f9c983041207cc4ba421f841225c210ec8670d39086e41684a10be1086612383b084270c7c188421190d616e447d85b684070a740e541fd90e20f440fdc22d04e107d629d853d110907c659880011665046e08d886a83db26a44d5805d8946017443940678972019c43641eb9436075c50e40b3947228ec058c0b10aca02cc43640b1816221aa0f2ca29114628aa05dca4703b62922005c00b13f2281a005c211017608144ea81f7138e080c4db81ff134e07b40f581f103ea07ec0f2800b19e633c449b400b801625120f2c1e512a507ee0fd895c83eb07d44b541f183e225ea0f5c1eb131507b60fe8998817708140fb80b903fe08044f289e713b2274c4e189c5137626cc4d08993042607cc0f6897312ea25bc4b180bb12c1084e4c1851d12fd08464f489f6841308244af81d312c108260f68962840b27240ec89ca83ef02e410189b48173081410481f703e607b44c2898712fe25cc4ba896f12c602e44b0420984022652102c1ff1345080e101820103fa265a101c1ff134908064c68003131d07fe4cd81d5133907f60f581f7131107ae0f881eb12f107c60fa81f112d107d60fd81f512b507ee0fd81fd19e233bc49a41fd8016250a0fdc1e512a107de0f581f312ed07ae0f881eb12cd07c60fa81f112b107d60fa81f719de33b449941f7801625020fac1e5129d07ce0f581ed12c907ae0f881eb12ad07c60f881f319da33ac49841f3801624fa0f8c1e5129907b60f5895503da07c46748ce7125907c6005893a83db07944a441eb83d607b46758ce9125d07b6005893c83d7252c0f2c865128d002e430893880130024477800a83c70024476800a83c30024475800a83bf0024474800a83bb002446e800a800f0024461800a800b001444a800683b70014449800683b30014448800680070014447800680030004446800283af0004445800283ab0004444800283a70004443800283a3219c4318880839f2194430887e839b218c433887c83972184432887a8393217400541c790b2002a0e2c8490015070e423800a837b211400541a58ff2002a0d1c6b3000d06863588006833f1abc003418b8d5a001a0bcc6ab000d05c6354800682db1a94003416b8d46001a0b4c6a1000d059e33e800282c319ec001415f8cee000a0aec6750005055e338800a82ab15dc00341538aea001a0a8c573000d051e2b88006828315bc003413d8ada001a09cc56b000d04b62b480068253159c00341198a96000a08bc549000504562a380028227132c00341118992001a087c4c7000d0436262800681ff130c00340f98982001a07bc4bf000d03ce25e800681db12ec00340e98916000a073c48900050386242800681bb120c00340d78902001a06ac47f000d034e23e8006819f11ec00340c988f2001a063c477000d030623a8006817f114400140bd889e000a05dc44d000502e62258002816f001c2248004816b001c22380048143001c2228004813f001c22180048133001c2208004811b001c21f80048117000c21e80008113000c21d8000810b000c21c80008107000c21b80008103000c21a800080ff000c219800080fb090c002407b8482001203bc23f000901d611e800480e708dc002407184660012037c231000901b6102800080d7080c000406984020002030c0bf0009015e05e800480a302e4002404f816e0012026c0850001012e0418000809301dc002404780e20012022c06d0009010e0358004808301a4002403f80a2000201ec04f000100d6026800080670124000402d808e0012015c045000900a60218004804f0104002402580520002011c027000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x21d2355c1d7010d0b16162887285930b2443942cb859621ca167c2cf10e50b3616688728d5307540294121824221aa1b3c36710e90dae1b588748187076c061411d823a21aa1d7c3af10ed0ea61d48876875b0eb443b43ab875621da2a6c1d70a9906ae0d5886c835b06b443641a9835221b20d7c1af10d91a9e1d888768d4b1f5443a46a38fae21d2350c1e310b509ce139887084e309c4438469f902e21e234ec81b10f11a5640988788c83190443746818f9a21d233ec81d10f119ee40c88788cf3205443c43ef87de21e233bc1d50919190e321886e8c7b18f443744318c7221ba120c0090861080612088690402284c5048535141508064fc820089932fd42648bf68ceb21bc31d89110c7d13be437864d09dd097612a825d039519c620f80af03c919b6434864b09420c6221ec86908be10f2334c855061d16fe54485bf15150db61b6887486970d2c0e5445383a61aec23684528cbb0ebc43b46198c322602100c201140110162028cb88cab101465b41ed83da26b22eac5d51379194606880d9040518de1dd833f075116c62d8886a8b6b1a443a3427b974609ec5d2429783aa0a5c2da461395b2184c56d463590ee0eec1ea833f075d18be5fa876d17ed185e56c861715b518b6369846110d118ae2e5814303a200140e74621962e08cc58a45ff95ce2ba456c8adb159a230456245a597461bf45d2456f8ef2221228bc5ff10d913d63328638888313ac31c4389845a0e221d3c0af070d0cee19385a503a1048e091886a86570ebc46583a6863721d410a840d06d10be63b4876511090a1e43681b3035d090e18d832b062d08e643684b7067508ce334886e840b12dc28f41f7888221e20f5c2f90eda21ca0f2c3dd0add02ee0e9845280d7013403581ca81730b9c171888281672e8c1438ba48017079412180bb016607fc51b81eb047208cc00580b903ee081450b8a1913d2145c4ec8a0b135613d443445179362271431089d91416145c4dd462193a627044e889e313e627e450142338466277c4f489f0847327a411c89f3140a002c50c424381b629820f2ca7314e2090c0f28a62848707fc519826d055e08de06d8a5e83ff090c11b8201140a07fc11c89f4846f285410089f9140108060ff89e913e107fe0f9823313c107ce11b86210c5607fc100861903e518ae0f689ae8c4317544df46198c3225f4239897e8c3321c430c897f08e225f230cc86b12fe00ec4be46159646001c592460796ba00145af460196d618045b5825b16d9180643886bd16d917f661483371855103e207887519161fc4644440f99120ef46454405881e32d42028cb2881f21d42078cb5080232ca207c40f10f117ee66a81e319ad08ee66e800919bd08e611989e3047617540fb89c2846708e42fd81ed046517ee2ea89c083db07b443440db94aa295c06d88768beb2d441178b4e834f069c43645e9814a049c09145d59372019c4dd45b7973a2ec45d98ba3174a2e5c4678b8c8b6b016402945af8d821e4c22b86cc8b5b0d24107836e8b571e4c22f86bf0d99169634586d484930004124820d040d168638f8497091916663de869e894b12740ea871f094a10ca1cacc6d072a31ba070c86b0b6604b407081d08b2f21cc2c189250e89164e43a87d312361f522c1c73d10e504b643584fb025a16ca2bec86b0cd6158c27d404f90da013c2bbc063039d15d65fa8bf708f21dfc439457382860402101c299040506c60d8886c843321dc1e88218880310042b8c40510e90fc61f888788adf08b41bf456d8b0621ba094c86b025204f42d844059056101443c456b8a4603cc2b4c52f03a1159e0a4814b0395159641388748abf21dc1e080d10751144628888688a97226c0c34549836a02540c4454790ea0eec1a4836886bb0e341c781ce86b70d741ad81ca8a8b0ed41df88828a8721c419b82728a7b1c1c38681d08a7721cc3a1891b0e8903ce29180f30a3d148639f88728a3b1f3c43a404f834e06b40278513836e073a287c77d0f020742280c77d0ef21e040e885c711090ef61de887689f716bc43544f98f3e1eac44244278836109a27bc4970a150d8e396836289df21bc2bf85ed0c7513a641f835f10d9137e35f81cc898f21bc32684c6881f32cc65a840f105e21ca26dc6190c2a221225dc3d10975133e43786610bca18fa266c3d10759132e326863a89931ddc3b981d0898f21bc2bd84d30cca0f92262c40d058d130e452812089832a3c55244bf95b206ec56d44bd8f5a1e2a25dc22d04e910ee27f84f9087612e647c8528895f21bc2bd8642894721dc1a8848b87a211f2244c74710e5110e1a08442890b21dc1a8848387a611f20afc15f02ce1b32240c57f0aa6153223fc877074e23841d5447d874e21da0efcc9d03be327a23dc34707e911e65fa82eb17ed11de40b8915103911d618988d3061d119e5e38bdc83bb30d40ee8c36888b32fc22244558d2221d2228c7ad089f0a6c187444d86a20fb2225c60710d911261a383ee888f21bc27088550c7d10e627c84ff087210ea20ac4151991111620a8cc6885710ac43943378f6e0cdc438444387fa0fd2220c3f511760fb221fc18b03421b2a21ec8690c9a134c286443991ee149a10bc217087110ee27c84ff0a4910e634a8874886f13ec2808524886b1edc23783e28867133c246442d880605341f8442b8596) (ReplayFast.packedGroup 6 0xd2c43588638b120ea2430c0d103951a0e033851e885f1a0c34b867e82d710bc356816b01c1217e2c0857f0399116622c80ba90b3072c2b3885890bb019c28f485b811e02ac3554859811e0314355485790da06dc03181aa90a313ac434864b0a5a126c3c983188feb21cc34887f4909b21a424e852d0631212e43a86a30d4a1a342ac81d083171a940c5851c90931a1c33f413587720d2a098c131026a0cc2423c357067e0d4443a88290cf1017602e8868898708cc31f41b190da06bc44e81b0823f21ac261811e86970ea445886a686930d241a5484583de07e4441483b90ea026c1e282150636237c1b3420b8416081a418c22b040d110e2218878885b10b443c482f8cc221b2415c87908360fb440fc16502c6072a40ec20f040d206e093812b0661040608088a902052066093812b039d205e2718676902b097c13081ca902723cc43448038f821f0c0e647fb8f821a6c33f47f99806301423c8be917962f523fac8730f1e14823ebc86f0b0e13cc21847d5877221dc19f82188fa7314463042c3988a308416147d197f630323e7c5f517d51f365e88bea8f972f445f247bb97522efa3dcc23117251c6e5be8b928c2b2df45cc46018c2a1802388cadf15e91c3656f8afa8e0b09bc564470395662b22379cab3159d093e1278aa481b7036c54046f194ce2a02377c0db14f51bb65338a7a8c57188438d8c0e8c43181c3888bfc8c0f17d43868be68beb17d43828bd28beb0aec3818bc0857709443108baa84a308c43038b94846317d4118825105762d1a2fac5f516fd08c630c82310de62c3230cc5fb0de22bda2fdc5d50dde2b822eac26f0dda2b2a137c26f0c322ad2137c24f0bf62a9a127c23d04de2a4211ec0db049e29f206dc23d01b629a2240c3370f7110ce2e2813b0c55103e43785870cca139c31c44058e4e12540ea85df096610ca0ebc1d70f8617b4240420990ae1eea0f9c1f313fa08242ea8a10847b07cc11e840f13fd077e0ef84048e6b077c39a47298e521cd23e4cc6b18f51f166348c7a8f7f31ac63c47bd98d231e23dbcc4b18b91eae6258c5a8f3f3064176478997e630223c3cbf118111e0e5f98c068eff2fc46034777978e2f7a3bacbc917b91dce5cf8bb48ee32e845da476f973e2eda3b6cba1176d1d961568b8883e32c040f8475d960607c23a3cad715d51d1656a8aea8e872b5c5764741955a2afa005c00b15391cfe0058a9a83e71cfc0f989dc8e7f276c4f7423b999a08ea157cccb047509b66668cd0846f332c66841ff83fe2a1210fc1ff1505002e0ff800b150d080610f8a6a83ff1cfc11b82af04da08040ff8a348e7f087c537473d843e29b211dcccf047510566608414880b32c42024735995e101232accad0ca91cce655865483bf321c0ef4729990a077a2d0cc830b4117f664085a08adf31fc2b742ed984e0bb2168cc2505a1077661181dd0bfa30ba0eec1dd18751c6e5fc871197c61c365e78705977a1c0e5d386219722181e2fa8b7a855b2d34156429196960a42135cb4904d518065a282508beb0aec3008607168617d45a946078c0e2d82300c60116dd07c658981f0847f2c4411f4235961e08d230acb0b04610aee37982bb0c2a2c243108b188c2b185459346f395e61bc656e86ef958e1bb65588619954617ee546826f94f2093e06d8a64847b283c10440db8baa036c137824f145a283411e40db81b629622eac9fb081f276c4f641ed92de07b2179c96d03d908ee179823b0bf6336a11dc23b19c50bce179840f0bf63362207c23b19c1077e0ef8c9b081e32420efc1df194916862d08c99081e323a2d0c1df194515be2b78c97081e32322b7c1df19410bb617685fd18650bb60ee8c3e85a30b442fe8c3085a3077461e42c3858617f461642c383ba30e2156c2ad058617d45ad42c38c0e2da2156c60116ed0a4614882ad0bea2d62156c60716cd0a463008b7484d709ac14885f516ad0a463038b6484d718045b9425184a209ac2fa8b5484d7181c5b142518c022dc20f8c1f104a2188459042518c2a2cba11fc2ed047e188458f423f8c2a2cb211ac2d1046a188458e42358c2a2caa118c2c30462188458d42318c2a2ca210fc21f055a0804518826a843f036c52e420984120a44128823f145d082606d8a5a83db08d42ea81ed0462082410f86188a03324c1ea8c9489271f0c2aa85dd0a9902a63bf8500810f075c06f80a9010d12365fa8bf70aea15ba220c1d5092612321c4c86f0cca11021a2c417071102460eb83450122021a2b9c86f10aa11022a5c1d50b4115260da80950a96152223dc87907fa11ea018c0310ae5014e0ea806500a513de43484d909ed114619b8450854b075421942a390f20a9415146eb9416282429a886886570cac43b466f85b6232416e450d90d2143447f8304820f041444f8106801319bc00487f50f6a217a1f9c3f310f10f961f2886e80f3076403c45b38b6621aa2dcc5b910d519ce1f9887887db0fb443c43f587ea21e2302c60510d9180e301886c800f001c33942c7858e21ca33fc0010cfd1ba63e8887483c3078442546b5800a1ad2217c6e910e1078e0f1842e8a17142c43445098a1221a2370c50d10d118fe31f886e8c7718ec43746db8e8221ca103c001040d1b663a18872890f000c24346b38de621c2358c6f110e11abe37588708d5b1bb4438436986d2))) (q (ReplayFast.packedGroup 6 0x242648488748db321cc36c84409333192c250850a932f1fa400181ce8faf1f5c43749958c92217c31d49098dd22424351499380060bc40e7499190e61a24413848890931f0435f8848928f21d40e68803128d0d86434845f06c11f5e32f87d6812f025c1c7836e920321c42d28bac8ad31b5406a819f03a11396272889482871e5c3ce887305120c5a09dca89151604ec0a181ce8a4f14b42b444738a462404293438381620e0a224c46f0a45082e145822b041501f603e81ce87fb21e41fe8448807700ec2398870923727e40f9445987fe246a163c4e70b0211ac22c42c590e60b1446882c6931f076c0e8479b900621223cac7950f36221249dc873105a24ea4adc87311fe1b6a45dc86f09c2215433a42f385e6319c3e4896f117522fe26986428c230bcc4ad88bf17662f145d686108403140453b886b14c623d41008a7f1525234e17988d2931b0bcc45d479f92b61e7a161c8bf12b60b0a2b7c2f30add07764ad81dc8e7b140439e460190861802118c501108607b41188b9884d7210c13545fb8a0207b42fd8afa8523210c148476590861d9210fc501043d262e280820081b707b428080da83ff14040ff45f583da210c28085f517c90946280884303da09423dcc1ed0a02210c3dc47058a0207b438245d58a0207b42ea460783da210c2808606857707b4280884305762efa377c1ed0a021bba30cc50103da18624c4c1ed0a0217ec57a424f8a0207b4127423d8a0207b411e41f38a0207b40f9426f8a0207b41378ace8e83002c3a047cf8a02210c0f687ce8e530bcc39441df85e6077a39ac2f30e69168617985a08bfb0bcc2fe47b7917e1eda3d5c8bf0f550b464ad82d085db256c60d82ec930f22fc6234985917e31224c1c4d909ba0732349c79b0d41085e349821710e5260605686aa8213072c101822b05a900ae081802b021113d627a886e835f02bc0d7497f90e607344bc86850a4125f625f8ae68c4b027c231856a8c47189431181d092f70cb418749798e3a1c7c0e6497790ee0f6c071847c92eb2b640e08ada92e721e42f2883f0d2925c650585351411243e4eb89d909ae21a2486c873179a11e4486463990de179443784cf0cc2243c31c45b990d619942dc496f98ee317c631496d98da1fa4637496b875223941d549698d8a259e3d3878a844709dc111827292cb21dc1e080cb0759258e057812292c32e3c4388bb1176609ec5cb895f96f22e024aecbad175e09ec5bc871a834b1adc35d81cc81530694054473f865a0a2416a400b8a021cfc00588f514e9002e10f800a917f21dc620835718851406514809d14550bce280887683db07b4434846105e5210e42188bf10e5256e60f8c1d0f3a21a24acccd30475255e27284b10ced25562df8a6292a708b4074c3d106fd039e07480e70a3d1fa63f487e703a1254627284b10a51253e43882fb025a0c9a4a6c067096e0b624a5c3370f520b7a4a4c8750ab2251e343851c928b08b419682de928721d40e8884b0d1a068436a4941907e108416f48fd90d214bc22e851111fa1b8249fc5310a662212288c51110d124f629684ab0a5124ee43986930942148247fc8ff091124e60cf81710db524de0e884650ad524d629684ab0a4924ce1e983b28fe31b4c36a8461077a040a152c4b105490e16434865308be0e121dec7f1077a21d2498c20f125f08a41034539896e0f8a09cc1390b610d961ae83648a6f14e429b8884925b0eec1d448c3864e230c0e8438786fe0e1c1128061039d24a643585bb0ac20842308cbc317b62fb43084925864e074434686d4919b233436a491f87aa1ab248ec281039d246e20c83f6922f16ec0e8491195b2186c56d490d97aa242e5f48bfe83e727a40f948fb97022e5a2e6ca890b9a2a2a47bcc6d0fd231ba47aca89025e2a2a478cbf505ee2fda477cc5318c523b611b82ae91d72a242e58a8a91d32abc55b48e787fe0fda470cad90c3a2b6a287cbf50a1e2fda36cc0f901da1b62086c113021a1b6246ec6030272145a087c489021e148233fc6850cfd0f861f0886a91af096412981ca91ab2a242e28a8a91a7317c1c887bd18ca31d445d48bf967e085c5a04843967e1a4c5a04239907e12dc11c81390c0518463c487f90f3e30543d582d1117d182e30586108b33166442148cd91ea1b4a0e3c871066e11bc356415782ae071c442454d8a9a0732308c6111109232e5f68c029193300c60a48c7813e023406480e0918b0f4435348c38d1a1b4245fc7bd189222ec45ecc5718ca31d20f5c1eb039d22ee39485fd082a1ccc11b8445055d183e30781d091731b3c48b86d0893f127c3a448b18f6212dc237851e915f125433b48ab8a3a051c35148a790da15843068604914714a4481852281ab1b3406a86d48a2311742978510914314b42568524912f21cc34888350a41225625986768ae321a43cb845f10d21284329850a882310442b840dd81ba0354370489390d214b424d83188333065c0cc811a9123192425741ad835622940d6488f839a219405d488d82ca058c40a4845908a048a445c41708421a520dec1bd1109041608288a10215120e065848291131624218442d90f2106c2164401904e21e4200814d07e1221e218890f0c7d22060ad8159102921fe255852d0a5521f622b80ba90f707a431f486790da06d405181b090cb161c2c281cc8697) (q (ReplayFast.packedGroup 6 0x227416f4093877a0eaa043c093010d281e3c9879d062d281648789f912e208f248dc90f1235280e55c8acd13b128062e48b9a93ff21cc3cb84a10b05248e0e5806505a9238e1a3829b11cd1e6647183f08bb3175c2ec81cc8db721cc2c189230db50c4e4398313061e1e6414f848893fb115c369499b87820eaa29dc87312b6266c29d489181b20344153431d863a224248fc2f10efa247a4fdc86f0c9619d2468c86f0bb619d21c1c23515c62be21aec9e706b9015e02b81ce85af0b5446882d686bb0d741c14939805e072a156c90d122d02b61758748812302b404841dd910e0774280884303da18846094235910e08d211fc887055907c6443874315a607c4573876515fa1dcc11f84670b921dfc5cd879f17621ef45e2893913191806443860093ef221c11f475d910e1d7246fc88703e1094644382508f73221c3dc42bb910e0aea1b3c875081a026c1b388df06d126c626a89b093eb13543c9878a931f107c436491f931e073a1bfc3d1123d0146116834500a20dfa249c5630925252e19b894b13ce26ba4f9c86f0b0a0e224f8c4e7031605540e849ef90ee0cfc4f6c3bb075927ae019803d034d00fe019803f05a9279e16f804505a9279643c882d0e261a7a4f1c257117b0f6c23f477597022e742db876d178a1dd45ec877f17da1e7c60187bd09f622f44c645b7973a16da4f0c4d30c9619124accbd517de1e243cf87bd0e5210544ac84450e6617f463a8c65134613ec60187f90c5e2f82474cae70bfe184c474483d90f21794429883d0cf5277e2088829030127761cc839b039d0d5e1ab887688d311a44e649db90da197c2f081cd0ac6112a2e7ca890b9e2a2a096c86b08de1994096470197461c045d249d9897e2b8a4ebcc4d18a5275643b83c10695265e1cd8996916319ac45843fb87f6078a48ecba3174a02cc48e46a590ee1a9445684a286170c2c43949d3800a07424cbc399132d2676259851e8617267c18548c590de1794462489b90e61d9c44d45df815e26720dcc1b90366220a2eec5dd0bbe07324e8cba30a7a2e92443cb0703d22c120ffc88703fe22d453f41ff83fe2a5a45aca89151629dc45a8a74939f2eec14f8bb8939b137443e49bb89a621a24c8c14906aa2602409c6d110261b52462c86f0cbe1624218433388320cca352c3511189139e43a86e912321a92271c4e309ce07324c3c4970ced261619b87a7062d07960f283dd045a237c1c0493997b231d45f68c651263300c27d89a2908b0a241968844925f298c3788a93152a23d453a86ec908b091442249138cc2134c29248ff89a61912460cbff180218bc5f087ca82bb05744398991104e05b44cf8520917f196c298852891371a3c4ad48918646220a422c31f062d14e63d88538830f061c44d81888e8f1c5c3a3413783b6149a099c133026e0cc2167cad9037e2b6a166c873059a226c1674747904e206a3a1c7470e862b6456d8ad1158a2304561422790ea20a428e41c98f1e1c5c3c540ff8dc203fc28541bd839206f200ac011002a080c113832d05a9206e43c8679122619f23dbcba30e162e923d5c86b05ce0b8c40d884485db0bb43db426b85da1eaa11ac23504d5087e10f8a96910f07fc54c47b7930a1eda42dc98518b118ae0ee8bfb18250ab6161884303da140431542918522210c1568b8a8fef0a445c345c985222e120eec1dd130d0b4660b82d087c311e4439850f0b92171c24643df87be21c43fb83e08f3702243cd40a982a602a2129c253052624c2424c79713751fee4378665117d189604c86248e4721dc3fb833f0d4d08e611c886c838f0cb40e34483890621da272c89110dd0d2e1a5887689331c943fd44918bb2126440b40c5818a216a1d8c3430456207209ac877049a04d21d3c3d50761095620c83a684970954497420b84960d4c10543978e4613921cac72b10910a666368c6f072a0e5a0cfc5d30922129c33b417182e221cc0cf88ff127109261a182990456092203dc88710dd01c6038807b07011f563ea88768de31cf437849cb85120cb411682dc93930a244a249c78d121d224e2c82d0cf5270e41f867a93830d4c1aa81ca937f033c0e849bb894226ea4dec45d0da526ee34888350e9124be1a9892e89f73054168434f88de13ea0b5c86b0cbe05aa1a6c34d069e072a3cfc79f0f5511c611e824f098223d453a403b807611c443549b997fe245e4c38c1103b91f7e3ef8c6e835b06b443645bd8b7a245a2f0c5e30bc207324dbc97110d11f266268c5318ce1f24394841512b21114399896f92de17f2464cbed11920b4246cc5a510e1233e5d188cf17491f463e882c289bf1b0426f467390f20fbc46c8672936b11bc356465790de195c323863e93671eb428f49b18f5a1e443c5464190de10c448386408d7b174c25a88ae84b7096c35e8870935f01dc0e7496190da2b0c3098acd15c522f64c288bc8b6f16dc4b045e98bd221aa289c1b50a2526b614a89ab88060fda30fc8750aae147230bcad915b6185c30f888489e321bc42a81cd081213c421845ff95d217fc5618acc93530dc41b982d490630d4c41849a7922223840e84397872e220a311cad90c462b6a4d2cc0318ea305463282d11347261462b49a187b6046a4cfc49d03a126761e9837e89e721bc27989949337125c34481cc899721bc42f84ca932b020c03f899510dd) (ReplayFast.packedGroup 6 0x2b8c38643ed87da280a2fdc09f139d08d62fd82349333266443449038a4e240c2b54a9789821bca549c70314ba1302388c705097e1c423ccc5fd0ade1e62485c90b05a108061008a22925f24bc5114a27975e289a548c4d30cc212e2547c65f0c8129ee4d18a2887db0fb45714a4f90d629dc47a8250805b00b416f494d845a293a32ac655128a0b7c53d82d8886b019c21a48db8cd610d21f1c2df129a0cdc1f14655912e236c424444583be15bc20a865504da111411d48c18f762302248c4b109212a362d28a5a950f076c48e4a83927e0c121f6c6131589042e5418600820b0414085809d0a3905964f4886914c627e44b882c280d721e414d83ed1056059403549d993b221b2542c85b18c92a0e535871088e7119423940cf819e142a4dfc50b137e0c6252bc86b14ee23d42ea490194c621ac53b88f514ad233e51388cf12012a065cb84a694fb285425f8ae285eb237c3b28a5a85df2fd45fb82ef05ea220a52cc871171a169452c40d790f2105c06b438f86ee0dd41c7807c83df21b40f7828694f7019c4f3c43510e127766018bd509f62fa417689b905e526be57e89f6923f31b44ee8c6e89731744325863e85ef0bdc48f43fb926a149c25c432386460fea016c9e7005a26ba53cca93144529ce47589a69247080c4914a71811e2602219c4331515129e5d68a268883129c2204a578dda130245cc15902b6072a280c5c9046a140245bc7971171178e2f18a32822304443a4489f916e06a20c2cbb10efe28843cf8bd90f7a2fb452b41838306227c0c24a6f89822ae2536c9f912e209ba535c4c10e0529a61448221866208823dbcba3174a1edc384888494cf285457184c112ea04ea532cbf517ee23c448f48f9895623e2530c6550889247e3c0891e831f1c0c506418d831a063c16a428197460a045d2495d92ba289a518c8271461297e4eb8005134d29765448a8b027607642e24a5b97c22b444748afd13ee17245668ae30ee22e6c57c8bb1046a28845c0877714b32e5c3084a159572285252bc9a51319295611a8ab915f228565618961159a28522bbcbe91371088616f82db044215da529caf9046901f616f89e700f929464f4886913f225c4382462190d2192c3104a4f93ce09da1fdc1e707f50d3643a83ff01360f141a683688c33186430048b9864e22e2526c45d0d9d24a6435865f1251292e3488827021d29266368a1718dd291e5eb8be91182210c5ff40bb89c6073423580ba9437286c43a4a458e361eea0b4c16d02d21222152c3c30549290e3d884b70a4907b60f6860717c218bc3e8404f90ce013a22dc45b0a5e143251cc5270a1912d62f184b4930f29d451c886a819f033c18c44b5896a261a520c337126928fe0f4864294731bbc51c48978942225a0dec7a5037928f619b866e8f33077c32a8798947723c40e782f197ea0bc45fb497d82b225f251cc4c112aa0b0a4aecb8f10e22e0c5cb895c926b24d449b4a37813e24da27cc4f90f1528d60ec881893272fd45fb88f11326143a519c497054928c63488520945f226c18545c58b8a172c0e84991811e2642516c665057523e605a80a10a4e14a447c893493af2b640df8ada939f149c31284631207240c294497d811e1aaa06bc29b03ed031e06380d70b6522e645c845d06751dd60ec81d082a3026c3ba413982a204e24bdc203061d256614f871712f5243e3cb897e8f731ee43dd46b390e20bec47c86b291db11740e848d388d621f22e9c5d30549221e3e881ed108711e45e54799882a111447647338e6611123bac411104e0da2310c4a10ae2287c0814207840e00fc0e54501939e25f43ba447192fa2562179c97d10b60bcc46989d685871e64487847083bb273c3cc890f03b908fe4e7890f0f3208fa0f6c9cf121e1e6444382c3108607b42808621181907c64e7897d03e11f264be87c8945725f41794611939e25f43084a2992fa234a4c6c97d13191eee4e787ba84631e644878887046117ee48787990bf51dde4e7877688cf273c23340db921e036a2fac9cf121e1e6444385f48f73243c3cc87b88e0b243c3cc87048bab243c3cc85d48c0f273c3cc890f110e181a377c90f0ddd186648787990c31262648787991311093e4878799049d08f6487823c83e7243c0f944c18f321302137c799121e09ba3a0c7990e81002e3cc800b155a2b023e7c9cf0f32243c44387ce882b25f420a444592fa1112513c9cf178528963cc8aaa94471e645544a21939e2f1218ec31d11060ca418b4a1f8f2e118428548978f2e225a50ec6610a4e183e25c85248a2b134c29385148c1b18343074a1b81360ffc1b442bb89a61ec4450893684a31e644e7890f04a21eec50882ba943312fc5614a1793ba07643f44a1595ca2abc38145df883e177a113c555044d1c36386823494271eb42244335866a09020d8c86d015e06c2508cb8d119e2e3a4beccbb084232f2099cad30bfd04c6193853d10e20f4412b822d065a09ca05cc131026602e2322c8650cca1912182c31911e60c120e0c0670a5106fe0e081bf039d1e6654f814f1541179e4368ac515a225f20a7c86f0bce053c43643ed90f20a6c20d83ec852b21e414a83fc87db21e43cc83ec93fb1e5c4fe4a0f8836238a362c9a318c91b0e36186c50399218606c8860941b1c443004a098f961f420c4c513039e016c0c4489d85ba)))) (q (q (ReplayFast.packedGroup 6 0x19ec32b864f107213e41c587eb102516764b686108a472f842d28a63131629d453f891b0dda252c4368ac303fe2af456888e900161d0c3b2877317621ddc23c877f094e28945f68c0304d6317c27d861105e631b4637891706ee0dd41cd83990e220fcc522438f981621541c784e110f600aa1f9caaf14ea298c48d86ed10d221ac436865f158611bc1f983e30f361a5c1988a5d000613044d3818e86f721c42d28b8d17362ec43bb86910f2e2de42c2858710da21e4413883d0bca329c5618bcb12b628545078a23092e2fb40d2886510061e1c3cd86970cf2171442a884f09822bbc605870314a62e045cb89dd094e2fd45ea87f90ef22fa427d861705da0bcc50689170e362302136c86d1586298c4c581ff157a2b44474800b0e8621dc47284ab16f21d941e888710b4a161443c8c5f10d2197c5c68ca706860dec2918c6d0abe31342ce826d0981167655c856990da184c5618aef152a302c52d455f8776026c206836e8a470d0c144837706ea1952290c4d307c913c6401881a892321e42f2865f10aa1d1c3eb87c30f8213c21c7c30906060e3a231c9a70006275a225c86b0cbe112c231426d91aa21b42488a8b11d609b2255c24d13a9112e435846f025a0f842d9426d90da179432f859d10ca1e6c34b81d10c1a12ac225423b84da08ea231c9311451034e435865f118e118c2be85b301a61b4c34284e3111d11b642a84bc88a326345f789a480a7014c43a83470776286a200c25b0751014e43b83d310ee239402943f38bc6219216dc4b10a3d05a60a689ac821f19942c2886509c62672070c46d139902a643083a880a7038414d841b08021a4443b83d507a221a43cb814d01ae278c213899112b6043c290805d092e014c418886f10d60f44438846f08021a443cb8521021e256c1ea866509a602a419b83790a4618940b484fd03a211541a5812c8153134c435866507a221c423784970f2e100434883d507e61adc35d81a510ca1024401833d0b66190c21881150c9e10ec42984e700ce1d4c05482da87e721ac332887108de11a41f98803045e1d345568ab31245014e438886b04b620540328053060221bc237866507e608bc3a682d487e721ac3cd8865129d0f0e435846f0d6e2b221d1c10f0ad212221bdc4910349081e04c85fa81c321a43cb886d10d61a4443b83d507a221c4070825b049a0e8c1308881040e105c06b88e3135a283c290849710de197c237846910062a9c19386b30da605a447642078822209c15783f306f60a9a070c87707a221c4434879710da21ac34883d5082e035c14d8827078621bc32f80e1104e1e5c34880d102b20ea44d68455141e1224290845715962ab2070c53908de134c2f18469127a200c356833708a2081c37a80e10dae2ac2103c41707a20f54359822f040e00fc06c855e8d5b21ac32f86ad02d604c443183bb154d2b2e24b8802878721ac35b86bb078621bc2378a3315930694432857c897b13ac25e4ac797fe0b42488c71105a118860b786208c2f244447086170fd622da560c64706312afe3fb8b9a955730041684a87950e27422afc8e50752157c5554ab585ee0b6a24fc76b093d1536432854c956703641d44ab18f362192556c3bd07820eec351851d028e15a2555c3bd0da916be1de83c10b5d2aa624e876b0e9126460688990954f21ac552c561025216c40a984e6884f100c1468426888321b408980f90882276a551cb8f10e22e0c5188b9716f209ec2534aa180ce0b72339c411104e19ca2afc3c111ca0ea42af80d9054220c40e54a9f8ba218342f842af8822209c1f74237846e0aba54ac86f0bb6192c45d4a9190de174432f864292c3125c29040c7818e0742366c96114a5170e3cb84b50d9a115c0e645c18b82170c442499990d21e5c22b899894e7192c3fd4a6783e61bb2530cb9b12fb2ec4511456f94fa299c57184c1000a29ca0efcc5518c631dc2fe81df046e15bc157437b86f625f24eecb9b17621ddc3bf89dc944f283430a4623894e289c380871b0c46283229cc46f0cd614e24eecb971446129c5f689dc8fa731546318c770bfa077c136823b0adf29842b78c7118e60e4462687d294e32de45184a4b955e2adc3798a7c948f2fbc601413f951204fc5454a318c2a129c51385a5171e1c6a222cc710889288655785d5141a28644c449978356019c20944b589b212d2219c4331511234e636899718dd1d7626085c595121714545444f865a113a152c08900fe0a920a1c7930285134635d84d111a50a463ae829091bf237c14847658eba1d9220ac8df0ec909b620a826c846f105411b477794421dda512ca2117b5288e5108bd8843f087c51241ff83fe28924fbcaff13ed252e54a8a228a031404436431388ea0c4a0b0c7a9129505760b0815c897312e44374a1f829229c250aca3110e5116e22d8868941f292c4394a03943e21a24f1c14d141d11a62c3846888ab0f041de83bb08aa1092499c9e310ed225e174841f05120cb4031822d05c11d1e3a388788f37020c3cd45d3867e032c1dd8932878f2a444374323878e0c8a1d8c4950ba50d0e44b8872860b0c1443442538686094a163c6bb058d0a2e14583b0843b08bc10e43ed87da2852388ca471219180638886008a032b142f38a0315fa2be44fb8500953b0ffc1f74a9b8cc20aea4c4c9890c012a6602d8078939f) (q (ReplayFast.packedGroup 6 0x21542ce444f91722a7219ac2570b3a113c276835110d2193448a825707b613e432186610ce221b2132c7370e620e7a037c8690c9a28e2034c25700d20cfc3064069865a01a4436860d06ae124443c821707b621d4413890910d21934269845b0342107c11680af070201bc1cd8a17002e185a131c41d066901a6330849110f217943068357067e21d44138265092221e4306833f10ea209c1aa822d065a19842f2806906ae085c1ed88550e021a7c434864d09a6116c0d0884512b6098c13a803700720bdc101894084cb1c0433c426384ca098c1d586ad062d068643481a108be1432380c71f0e3a217c4348648810f072c2b38086805b018401646d78f2e117c21244f190f2209c27846ad853a114a319c64d11fd18361ed80cb08f9159643c86330c1a159434f468b90f217944e146818d8626c22bbcbd70aed01d622981cb00720d7a037c07500dd195e119864880df01bc1c0461f8c3e21d232ac8790bb6271230fc5570d02054c2cd41a188be1e5c43a88270fde242430f86cb0342149a324c64d09a60f9230bc1cf04ee00dc13a4611819627b2306c56d08fd180e43484a106c117ee2b6893288a7038c22940c582b203122fcc8f514f1014620b80508bc71c2c44245d98fbe31b22cec35101ad12461a8849101ad147e01d851e8adf032c4cd456982b2056c12e455f90da106405781a6835f21b420c81ae8a4719242ec863a8a43053c0a6882f00f50816330820489f315b423e449186a2095c434864d07b611f42b684d307ca1984338886c88a7037c0e544518a2606b205fc0bf022e25e2225cb8d10e21dcc3b78ba3174a1c045cd86ff0b92269c220cae313ed06fe30d89d3037d10ee2e48a60886b2e6c18544018132156454f43f390d2117429786e086172f8418543e390d213744cc43df896e180a1eac3d510ed00c601883d310ed0f0e49089fe871f2ec43bb437b93d221a44fc8a5112e20dd6506861314410dae2fa888686bb2de451882ab144a1c445f689170f121fe4629879f09f6268c515433d94421c143098a0c861721c45bc85a517022ec43bb8a5885e72e344388ac310da2de454642ab90e22e342d28a4484db23840cfc975086500c60cf803104da0aac20b81f711ca21da0cfc86d00620f7c437886b0e3e1c7443b83d110e2067c432846f0afa25e4234886884db09b443883d110ed0af648e81d913a109b6436803107be21bc43c819f0e3e21ac38e886508de15f405d897908ae21a20cfc71f078505ae3cb8457084903e607c830a82a317ec0e8411390e22e3c13d8a80806321a443b803110da21ac1e8853910e103e6345895a81a72f5c3de8450812f260c4fd4031806221ba029c46f136500c6435887707a221c4436865f10d2239404b88750776014c43c809b06d20dac1bb837501a62f2c0a8883d189e298c4c58a7514fe246c376894b18fa329c1ea8be10b4a00c443b83d110e221b432f886911ca21d41dd809b06d20dac1bb837501a631f41a5887711ca12ac5bc85850b0e16241e888710b4a21d41dd886901360dac0a88c4f171a21b45618a63131607fc55e8ad111d2002c3a187650ee62f2c2338c5f01360e442f2865f17c22bbc4d785c9173603e43cb886d094215a44bf8179157213640cf875c81f32abc55b8acd0ade294c5c08b97071e1842018c0f9077621ac32f83d110e223941ea824d0a4209241d481e9120e218432881d511f211bc1e1816b0b660cf419b803106b903e65bc886910da1794435865f15de190442a884f18162e34531898b14ea29fc48d86ed129621b456181ff157a2b44474800b0e8626bc148877308ce21c42e48b9b1762288c5f687870f3e112a069c289057a0b7c21a82d8812f025c43b805311ca0f441ea80f9051221b4435887110d2197c24880d3049a0f04105831f09a60ea418b8861066e23e40ea846f078605aa069c86d10f21794413886901a621aa07cc86910ee014c43c8797142a125c436886b07a221c404b88270bca197c29089070a0e114c401869f087611bc2fc833c81a711bc2be8a3309a20f0c0e688030f361a7c11784210d221e5c41385e510d6197c237812d0afa28cc26883c301a60f8c0e682eb0f361a5c4cf8748812f21ac5f0887700a60f4463e886914ea298c48d86ed11ca12ac43885a5171a262c53f894b10da2b0c0ff8abd15a223a4005874316f21d943b9826d155e2adc566856f13ee17241bd828917362ec43bb86910f2e161c43c85e518be209c6538aef14a62e045cb80f910d62f8443b805307a231f44348a7514c6246c37688e5095621c42d28b8d131629fc4a5886d158607fc55e8ad111d2002c3a18b790eca1dcc1368aaf156e2b342b789f70b920dec23c8b9b1762294c5c08b97094e28945f68c030eee1dfc144858910f2179432f8ca70776026c206855f0696100404b838d06ee0dd41f9871b0f761c4416882ed05e60e3c48b40f9989a178c1de845508ba13e435c86b71816167424e874901f2044c22084d913b513e6577869110d21e5c5bc886d10f217944138ca710d6148c36a8c0b0df2215445d84e10cf6195c327883909f1178e5bc886d14ea298c48d86ed10d6262c53f894b15862abc55b8acd0ade2bbc5298b81172e0a240ff8abd15a223a44fb85c917361a4443487970b1221e4413883d0bca31f465384010a46302c42a88bb09c2) (ReplayFast.packedGroup 6 0x17e27381550436292c4fb82f50b9210d45c0862f107e16dc5cb8777094e28945778783031e1e7c15580d2800b0c9c0e889fd0c5a001421781cd020e04ac40c89d7136e017c41f8147107e0934531898b03fe21ac47a8a7714fe29e455e891b12022ae456985ff0be617dc1f28aef022e26bc4fc821b0615051e1798aee813b0504088843f122a21ac18c8855122a10fc254811114c621ac53b88f510ee032c4f4891b1202132c0a080dd10e216945c68ca7131607fc53f8a79157a2ae456985ff10d21e5c43a8691189a002c3a187fd013a21a43cb88770196117422a83d3075502764b6809d07a621aa04ec56f07562de41de84550eca1474351816b18be1dcc04e814709ee24940e886b7000a068c4ad88490e92292c02e849709fa27dc0e68a0b022e0cec41f886d015e0f9411985e909d2048c09580f10a2606240bf856705620b040118310867721546058c7d086a27e411a43198d3e0d5c241430b846a10d202fc86d0ace144c02f42f594a62bba0f0c51d0d46051c19d41c590ee0f4c62f86910f2e096c12684c112da2de42d280cb18fa0d5c3e087c30cba0ef40b5833b100602dc0ea8815143e21b45618aef0b86269c17a40dd90d21e5c43a869110d621dc06583db04ae15bc23e83ab06ae0ef434f851d0d46051c0e280dd03c10716435887704ae0f6c43486910fd207440d1842112b6071441f886d015e08b41c041e188ba1b2a0e2c9c9065a0a2415c83168283298c4358a7711ea21dc065843f095227a448d89010222132c653898b03fe29fc53c8abd15722b4c2ff88690f2e21d43488c4d10aa302c63e891510a6213c005874310121c4c3ff8be113f229b41f9897112da0c6443a88690f2e0fcc4b6871317c2298c4c581ff10d623d453b8a7f14f22af448d890115722b4c2ff8691189a032c005874304b6095c1268871171a2de42d287650ee60714434879710ea1a4422b89fd0a161b8437c83270e5e24fc3f1814103c107164bc8a7d13ee17245cd8bb10eee0714434879710ea1be4193854f09ce0db43f186c909f1071636a862d077a1fac0e2809d0aaa045c0818451147e2e043308aef031e0d720e2c86912e21e5c4f48c4d09ce317c18582350cda071410d43198a120f6c2b783ab16f20ef43b2851d0d46051c62f813103a2143c36a87db0fc22bbc05f893f07ca0c64330873917961402284c87512da1c4c531898b03fe21ac47a8a7714fe29e455e89e91236240455c8ad30bfe21a43488c4d10ee032c63e800b0e8621c45c685a507a615bc1d58b79077a1d940b58c5f0ee625e453e89f7086a14742aa8234886b2e343fb8434838b071449f44f9927e1b820a0c1410dd113de43b83530905132e4348797109a134c434411190d21e5c25488750d2210fc40684cb09a60442265c80b10d212a421f886b10ee032c43a869110ee12141e9835104b6095c126865d10e20ef428e86a3028e22da260c6fb137912a6435887701960eec213411190d2127408883188923027c22e851488b72b144c4445194a62bba21fc86b10ee032c41388750776109a1a4c8690f2e13da043c349010d109e43b833f07a60eba211cb7905550fbe39a8733046d0cd6254867685ef016435442a383d2026c08142a1825600dc08f429d955e21b456284bf0be9063e557886d158a12fc0c7423592361cf453f8a790dda13045258aaf0baa08d450c870c80d3095c034427590d21e5c22f850884cb0cb401b8039040601f20afc879104e099206fc4df13e901be38485e280d301bc19f867102be037c43c806910da18e2132c8030cf1057e269886881bf01bc49980df01c60a84037815f07fe053c1a383ef0bca278c436415f80de01a42fd88690c6619844f1886c80df0cb40af887910ea209c132835700d20a7433e881b10da108c33c85ef029e21a403783db045a0d541a980af0702215c13a865710be1a2448483990736185a13ac85710da219c0d3827700ca09d401c81ca853b099443484d302be21e40378069053e1c4c38f871d10be0a0c43681ad0cae219c19683db045a0d541a9841f1246253401c8274850719842f2863284cb21a4269864d02be21e4034867110da133a0d6c14f099506860a68ac282e31e9c361878a82bf0d44434806909a61934338859d10da133a037c8750fde1a44434879708be1b2c32684f709a603fc0d0835100d221a4269852102be21d43f786910f2e117c365864d07b613e4339861f035a01bc436842702e1068643c882703421f04098885f0c3d057e43484d30f2e193422f84f710ea1fbc348815f04ca217c30f806f087e24241ab880f035a0a8c43641ad89a6193403486610c79017e02f81ac8503144c14181b884d317342e781d081670194228406d894e2a8c14080b313ae2832034c06900da24cc07180df040501b619a887900d20bdc0368355053a080c22983db04ae0eac1968039045a09d41ab88690c9a134c13481a085ef01a412b83db12ee11f406f820284cf131c53b406989220d5c12b886909a6193419a887910aa01a41ed833f049621d4413845b03422114196822d061e0c5c3ce850d0c921c042b685810afe15941d5853b0842099c3a8894504ea00dc17b450d846619844c7886d015e0d544f584c700e9068643a869103411246434833510f22454326825709a60f6c27c86430cc219c44364335866a))) (q (q (ReplayFast.packedGroup 6 0x21404585ed03690b6616f82d9066e1a0a236c6b908d91a7606c89ee8d1726440e5468987aa0f441a78870895f21bc33284ae8cff2b4457345cf8fba1f8c442425d90e22e342d28a808047008c13841fd90e20d544e0825d004607f2141c85f0505073e2e781ce80d70a240354679955e12fc30c450d811a143202bc05710d5157e327884f0d25143604c8a36824f049c43b423594ee21ac5318234889b149c33941af84ae050a093c3db048e0e92092c4171355048e22688788147028c093812481571c6451940578156048c07786aa808721b4057850d035e157c02180568ce7192c18246538fb6212a324c68d096911f643b83d108f9190e43b8257094511f612b847c8c6721b433084b711b903d607a8a628a4b14cc3d185248c5b21e442a8721108d188e38284bf0e1901164358125008a206211ac8f50469126e1968a68869f0d3c435430589360c12285c4950a15187e393889482870cb40a1412d865a290443840c7825a031a029c0670cca13ac029461d839a0694070410588ba11840e88a350209185e48c86ce8a031cac396886f10be14022dbc4a70b6e2e92308c91b1201181619f865c828f31943df814680c301841c0438790d602bc1e9818f00c6114c1c344cd86ae1332084c41f021117363d88204868b0f441a88344864b105c192444d882e113207bc60501ee145a172c32d13cd09d643485710ca612844828274844b21dc12e847c824b21ac09188990249073e2e687750275000e264800303d5029611282e505b1015e02b80a5039d10fe35183bd087d18363d686b913e917fe1de83d5075d17d62fa88788bf721e438e815e8bef21e4389815e8beb200c41483a08be7246436944278776109a2f1c1a501a90d9619f83648bbb21dc12b86a48447088c0e745c3834a19fa228cbd517de1e243cf87bd08a226320d3c89f034d16de25386230dfe2e8a2cec0631531166e05880af0a2d01e629a80788b171e5c41987ed0c9e1a822b7c87707a60d441d744c38bb6192c261456d883e248a2aec87706aa11f20e4c7ad0391153643c835101ad151e12683a48a43125418244bd90d60f4c4b144b58a421b52120c32f0481115e2a3845689231aec43e448f897e2384436421f843e2a240ff898b14c622cc54540cd90d603342c541e18842210206ac0d503c103e6439879701f101d603a886a88b323343f8424f829a11620b4c35102d1071612781c48713093c1c4415582aa21ba23bc099092101b60368870889f113c43c4401816e100214bc29710d106261dd818885830b0443b42a1854221aa151c64d054510b6308887687e3192443740e18b0e03821daca7310dd0e962b7887682c70d640b18980874321e434e89270cf10d8623b887886b71cb41da41bf8c3a06fa186c715096907ae0f58bf4861326d4438401b8036005c09d401d8042007409d4303846619840d342978a622b020bec875189e29ea0bdc85508d2123a035c331113900ae43b824d04ae21c4130825f06060c24186825b10de00ac43b825710e221bc14b871704b621543c784bc805721e4415806b083622341d283a106b621d41f880650d52104402e842d02fa05ec43987f510d20d84015878f0d221c3c2608ab50db50a5e4398877061a098412f85671322205403282968a37177445784950a360c12247c36313e900a6139802904e10c6e43a809b06350f162458870866b123c19a431b878a0c6a291c87708fa22b4353448b90ee19e41ab848a898b22e4473441983b6132202bc1230a1a015a158c873042a1312107c86f10be148a0dac55d0a9e15320d4c875081a06a204bc86f0bb6025a0d4c875041e0ac2024c05902960602023c6fb090d010602380410351011602480450351030e0da8127018505fe0db817e82d310640b441eb97ee23c40f545658bb620a434e454784ae21c229dc8fd03a105fe02d817e8a4323cc368451583a214f4526450d8246009c08d411d91520472274c4e910f1142643a855b1052062a280c86f10aa176c279852289f321e442a872109d31a2c49589728997176c414869e8223209c08844a990aa211222bc871065a07f2228cc7518ca268c27d8479180510fe06583aa87df023404c853c87db21bc26989fa879b162443743b58bd6255a1d6c8690f2623f21c3c35f0246009c1c34389838a294a162cc01122d09f610b82c4837309f40dc435d85e60c46435831106610cee117869b05ad0c66065888910d50c4605187aa86170ef41d642f590de21941c442f390d6032c1ed82a085830f4c4b242b190ea026c2a341c98d720722155cab70bce2b4c474426f807611bc0fe4035806600d418741c592361cf453f8a79157209bc1f68234831f08ac1a985de83130ef41b6415590ca2a3a0a3cc75028317f41f7411190f2215438b867881bb117c3f7859a81a724fc489409d90ee032c1e6805f876a0eaa002c86909a610fc254811109962154605891510a6213c0a080dd013a2e3443885a514c6262c0ff886b11ea29dc53f8a79157a27a448d890115722b4c2ff800b0e8621dc1268b790eca1dcc43a869110d21e5c12d84c112da097c1308ca7189a032c63e8c5f07a6071434f842103c20ef43f5865d06aa20540ea800516f221c42d28b8d10d21e5c43a8691189a017c0ea887110d215642a78a4b13ee0bd421a8499106e073422b893f0dc1) (ReplayFast.packedGroup 6 0x29d443585bf0dde1cba3d1c5bf0f4329d443589f910d227a44b886ef0dd5042e4368ac5097e042a001c00318a51e6e4d281408f1f2b34238c4bf0705051e62f86f108e22fb423c878318061e7c27d81468f1b2abc38d4789822629c2381cb790c2a28c438184508a43192c290477d82122abc155477990ee0f6c291477787fe0c944408325000222e43bac3bb01b225aa3b8c57b1251198e43785db07691136226886886431e4c19044b98cc612e23b7c33d08450cae1ab832b07a621da24cc9b70d390f36343849881cb03941e6886a8edb1f6c0e840c788de031c224456b89a615aa3aec79714291bae4fc86eb0e5d1d3663687e518dd0ece1e083b28e8f2f843884741923a2362379c38f05ee1bca39ec4d3019621ac3328318883318e420c8a628b7f29d42df473992fa1c0c17bca11172d0a3e032828f05ed1cde439871f12c11cc619f83d104ae148a397ca6f12aa1a22249c58509251b9643b881509091b7629488a315410a8e1dd82a28dab1b9436e86d48c7318e453c894b116a1b22238cbcb10e6317c238411b823621aa38dca9707061af4386c4bf0e19000e48b800317fd1c664fc89710ddd144e5418868850b1e843c6878a845323d453540e986a608a40744281851a105c45c8402837306e41428512837306e414047158d76179a387c4fb1346245c0f3470d958629aa054c877078202a2385c86d158a12fc0b1cacd0881023e04781628e13243c43941f383e629e44a588b514cd16fe2188a7f129610645318a6687870f0c43945938d1229bc53185bf0b250f0e348883507860d0a0bcc74102f1153e35a86bb0e86179c2a740db8862036a381cbb314451c065d98a248de72ecc3bb46f197622892350c7f70d411bb63fb8b9c8b93172435046db95ca27da35ecae514a5087e10f8abc8017087c00541ff83fe2aea35dc1ff15791ad60ff800a85870b0c379469d85861c0a344c2c3157118e648d86f08c47246c39e41f383e61bc20e2c1c50c450e1e03283868447088c438445b88b621da2ebc5d70dd9170e04585c28403080443745d58baa21ba2bcc63910ed0ce62bc83388b7b13542de405f80be21da1f4c3e910d5181630288768c37186c43b467387a61a22308c69d10ed044608888788acb159443c45fb8ce621a22a3c0890bf5132e2a388768683132c43c424f8682093a2f5c71f0bd5004e11980670a5100460088012836b1f0c0da40e18d760382063c0f3018d0c8635c8966840313744ca40f794ee087c10080f715de237c4d78611064116e639386bc82f31d0c0bc454f935e237a0bcc17911bd134614f846c88ab21b456284bf0e8910c60f9873c86432af455c813283cb21b456284bf0cfd04f605781e4821321b456186130cfd03de0058abd0e8502f64c8810880871b6c4378805101e204440680bd0086134c434404390ee0d4407b887706a204f411986610cca21ac0658483111a010a09ec13d10ee0c840c48117086104f6435858509e903de43686610e0221b4330887706a2096c126813d10ee093412d835107a60c8431c8189077a21d408a854f01ee22dc434413d90d6161423788890ac615f42dc80f70c6a17fc09e88b710d102f643b86db10de25e42688587017a21ac19086b508a9134626888688e03120c291886b07aa16142b1834e8db7177443845d58b0a13d21bac5d506e916de5c68b9710e216dc0898b7882fb313c3c1879f119205f222dc3c10db50dd61ba845a8be70c9c2f986aa8a3721a428d81cc8dff21bc43283b4874b21dc1e983a48cbb21e4389883f06c113ae275885503910c9614d83248c730eec065865c8b9721bc269863881ff21a422f80fe8b3b2a24545801b1492172c2c9c8f510d5044e08988cf094d10f60db82e90b39054e4348a07087904f609e81530b250e8e45583a287eb21e414d83f48df7108420b869e8d17063c345460587a6181237cc5890cb9100e20183f786a20fda376c58513c11ba6439871312750d3643c872709d1083643784c700d221aa009c875002608341a645eb8bd628ca260c79709811ad63cb886888171a3435a877d05d621ca190c877019615ba0f3cc4d18a628aa0f1c40b03ce0c840f1461b819622f21d9c24d07650a2e12f828a8a5727044a9404390d621b41e9804289db13b421843398ac60ce20ddc61b037621b2092cbf50ef22fda08ec28d0249046e08e811a879721dc12386a4828f268c0a3405f8796017a13fc27f037107ee438832d03f50f7e237852a837f06fc41f83de8d830d5c24144698d8211a2370c5ef102d16f633585bc85eb21bc20482f48db721841d546d380ce108428b45bd88de1eb443f441990d629d42df84e282f30aac4d7410d82f204342de43e9819626821acc9870e05028e051886a86670d5c21083e906c10956323864f1109089e43488750f2e1a4442683f311560742011c025004507ae113887480e710640f5404390d609541998073008503161ac80c48d431db43b88a11173505964fc81f3125e059435041a195ce068456846d190ee0f6c11246c992361bb22b4c5690d491b0e25b852b8f6214aa356c64b094220d420046ab864e293449241858b921dcc5cd84670309185e4ec8a5282df130437d845d0c2d040e0b78173020504060b9816f0201138e53f8a7885b7138c16d81cc8d5326bc57746a1829a2bbc52a41b58102)) (q (ReplayFast.packedGroup 6 0x1b242f489f903e629442a58431037618045e686a1171a2e0c2db8467157e1c04486877f09f6245c176885b0af205a46538c7d0f91015e0b3886d015e107c43b80cb11ea0504144847907a60eb42ed8c0b10d2192c57780a105a220a402b857909962de4150887707a605041d6805709962de42bc816710da0b4447a847910d2176c605864b15de095c17f814118160eb42bc8c4d08f22f8443b825710e2169457789e914c618e4311854f0e2a26bc1e984cb16f217245c68a01071e1dfc3cf825f04c2096c63e884f10a623d443484d30c96022c1408ca7140a10c45c0825d0e0213ec4d181e7122e243425087970cda0f8462f853708690bfe37f808d02d2329a150c09d07561b0427b855d012612141df8ca701460a8437f808d0f562512150c68712921adc09884b48147107c4388457045a0cb401c8922811b31345f088710b4a298c31c86230a9e1c544d785c9171a28041c7877f0f3e31f453b80050d922f34218897d17022fb412e8c03121a1c3a02bc16710da2bbc4f4862314c618e438a89af083e153c5628877019623d40a0847910d225c426983ad0bb6302c3258be10cea0a8453b80a30d9221c45c6843113f229442d28773157e18041c78b830b6e1dfc38084fb05da023443b814110da107c06583ad0bb621a4269864b0cea0a8405180af07a6302c5f0824d04c2097c2118711122e216c2bc8c7d0f92329c1a8856f103e0bfc02b8814811b15e4626835d13460ecc6538c7d0f92245c046890c86bb2f842118711122e216c63e87b90f910b462bc887482cf27a431186b514c618e435d874310ee032c47a8141051211e4434897109a60f4c1d685db18162bbc5f08613078e1984226884f18fa15e42658875189a2de441480a1082a27e43448133135e172425c84850d82024c6538167066e0cb44388b8d0b4a04b4286884b18be10d40f88389179a29dc250879705a21bfc0d187a682cf21dc0658869078e12e44b583bf090a329c1e98093090602741d686c115de27a431186b514c618e435d87430282132c5bc841512e227e43448133135e1724050857910ea20a46268c7d11ea0a2426985db1816192c3348a0707e625b462f835d1292250c35b816710e207f437d822d007d0d7637f8a77000a0e245e6843508ce08b4228835d113912e643b8869078e02842bc8875075a192c269866107ca176c12d825710e213cc00282d108de12e2279c141181621a42bc887707a60f1c265825710e22bbc4fc83ad109e134c144887501421134330812d04be098463e8613189a11e45f08b7913d2188c53186390d7621a44b88689171a21c42d28bcd0d6a21dc1408ca718be07c225cc6ff0b520bea107c8690f3a083a17dc6f50d2e0bea051c289065a0bcc0518220890f14bc243444d90a612e21d6c54d10ed0b46434864b09421e5c35689be828321a443b84e102820b4442a85db0a0213bc2798847078e21b433887bb10e10b4643b814110f20d4420b860310e60a340fb41418282215443c887706a2105c14d81f682831134626887513d2188c53186390d7621dc06588f518be21a42708aef17c21d0454a8a7701ee1b245378133135e1e6c4388b8d0b4a1dcc4fc8971078e0eb442884eb071221b4562896d10e62f34261802b0c02294423c846717da2e0c2db8c7d0efe300c486826b05a21ef44d18c6518ea05043dcc485194d1e6e43487410bb6192c2238233152a21dc06583d3045a17a41e3886d0ce2107c057835f06aa09941c047418a9a21da226c8770776032c30240a190d2134c050844c8e032f843fc82f717d91a165f087870efe2fb423c8bcb0f1d0bde37882f70e0107062ba8125038111de561886d12ba26dc19e43e18f2e1a1406741478bb21d34442408d97c22e0c5cb81130e022fb43c38c4d0ff209ac26984a118be192c43a808d028e1e5c23b889312d902366268875003202345248740838317041f0412d98da31bc2ec88f711a625b43f387e5127e0ba4232812d038219ba3a0ca650f35130e5c68871157e204a150c4d3098506ee19683dd045a0a82089cb83172e044a05bc5a50f71026656d81bb15b10086010801f0e810236046809913a102d605a80b713a1006600b80190e8104d619f8134902716944be481190061972407c8790bb60d342fa457990ee0f4c19f8578900b200c1d1461596f229c430a87008edf108c3e547478e8e245a354c873179a11e450440c98d76068435440c181920304365453798da31bc2ec896d0fca14da1d9c3d306a20eca382cb7903091c0e531876e88a331f447a8ac310da2f344398705067a2e0c376850b0e06114409385b68fd31fa442543b381960eca342c4c10d0a260a3fec32d0ff90a86150806a8ffb095c23a4739952e11c2226c0b5089910c6562873910d907ce4fc81f3140a10c438a88f50fed061638a854f135e06123fbca6f0e151e566368c6f0bb21f943ca47f584ae1de2349c64b109e2094349432189c22154190478f9702142a0bec9af0b922804233817d12fa2e8c37e8ba48e7329bc3c7413d883e04f2285c6ed0e71083e22f850b041d1fc614584528fc7156c41487ef0802230c05a8a9e8f371ef43cd445190e62f3422847df90ee0d1c49647dd8ab603723ddc79306c611b21e6c6b707991d3e2a584970e9e1d22190c72106411e9e38e8827138d1cbe33284488b7f) (ReplayFast.packedGroup 6 0x21dc43a8879068e0ff40ad83bb0352218422780250751003e007887510e6103441d400f90ee21a443784af10e606a453a89e914c61b245e68623155e07fc20c8aef02f20aac4d7843508ce2adc435800f0a9627e40068971034e11c463e8536895f06ec437886b10d2135c32684ae88e311c413641bb837621cc43a840d107506ee43a8877037621e41a3887303520a3422780d904c21f7a0ddc54710ee21cc0dd854b835226440e58875102a07d22a3c877001f2f343118aaf03fe10641558aef135e21ac434886f10e216945c68b7905f61d943b98467156e29d4007886b098e21a2007ca630d9209b443a8873035231f429b800d001e20540fa4537979a01fc5ea8b7917022e34500808d189e21cc29b8c5f10ea0e44627887310e20c8460584790502113229bcbe10d0a1c0423c828117d209ac56384f28a431144439451b88f21132136cac3159a21b41c1826d0e35106631184188a3321e441f89e4843f087c2f3438598c608ec63b838489e7317c27945018bfa318c63b44f390ea313c1c883b689df2e345bc8a0100fe138a1d6c77f0759138e5c086850e020f1a267ca85075d0eb63cf84c3075912e6563826b076d12564778c76890b09ac21341df8f8a077a222c6c518ea17f43c189b90f3e314c1b28c630889001e32d8006890329143e6406f80de1b3a147c5a1051d0d766388c4d11dd0a86626835c851f0a84147447b8b4a1bc222ac5a5071d000e62f8c7518ee31b463788f718c60e6c001445188f210ae3c18a4704d610aa213c7bd084d11363c18a47078d10ee47a84e2851f0a3c11b40db91ea036a1d7c7c5075d0e1e1688386875b1ef446582d109f61b141d6435d8bfa31d4629835c886b2e3443885a50ee510ae3de84fb084f0b4420ec6c50476100663a838487c3232c1e3c79f09f60ede3de86c5075f0b441d6cc75070f08dc1c2c5fd058507763038c0103b90de65ff862a86cb216c3df435f90b6319a1aec9a318cd0cae5f78c0485ff2fb43c342fd8d6a1d1217dc6b50e850b4665387288587329c39942a199521cd2147cca90e6509fe02e8676820b117c082425d87c221a2063c0c710d5055e298853302ae14bc29685cf0ed909063f48874817302e443740cd883a03320b1c16310dd083e226886e84130bec43842018196109a0fcc7f510ed07d63ba887683e71d7443941b984fe06e20f8c6650bad079e04485c283c71dc443541bb82960a3a0d8c96b10ed069e0be82c2830b0efc0f140838106151a0bec6390d11042633084d30211036e06d8a7880ff2de403f416794e22f520b1c8530cce18fa0a1c8710f620de20a0c4050dfd04d63c986aa823321e42ed85f48213119429786c2820321b4561861302c503de434896d0f2a23f2073c3bd075d03360fc82408017002c22a40b990ca13d2047c5d90e9a07d429b408d96f221c45c685a50875021e01c819880ff2e0412e407b807611bc1af4057941a1dba020c879051a11ea013c02710e609d41d6802710e620b4434879700821cdc348857910e901061d6802710e620b443484a109a6176c325887707c6280c384808b0dfe001431d863f099e046408b823303120bf408081b0804f21a41d681411816188c577847900ae131c53b8c7d14fe17e4013804100f621a40ea8c7d09a621dc1e9833f05161fc423e847f04ea148412d8261179a14bc03f8877026a21c422f81d50c461ad453b8a7f0bf21aec3a18b79082a2e34145849508f2192c5f082a50fc620346538087021205f203fc08710d901ee434864b0bb6125443a88290ab617c4626884f10a6134c311887717c2028413a8521070a1fbc0658bcd0a5e14dc0d789f110e22e3440588090656317c2d28ca707621c12020c3ad10d2015c263864b10ee15e443a88290ab6032c02083f10fba08cc330812f097a21b2020c8750fde15fc2c08946804f21a43258057075a176c10084d300fe0224107849510ee032c267886d098e01ec119835f097a009c057841f014209d4290852f011a21dc1e9886d083e090405780cb051218141db80b9085601041b2408d90ea20a42ad87ef034e17c41c3835713e101fe434864b075a134c2ed863b00ae13bc10085790b2a16441688829128d015e4348057011201fc0ea808514c618e443b80cb11ea11e426983d3075a176c0a08c0b0c46192c5778be10142148429785310a6603dc429884f099631f42bc8b7910ea3134414896d011a0eb40a080f70af221d4414887707a6132c427885310d2134c02b85210a6614bc05084950bb6192c57786130bd6198415284b108022f341f2880d0ffe20242938ca7011e168c304860b0fd6194a047c57910ea27444b68c4d16f231f403f80850c46298c31c86bb019623d423c83d318161ad45f08a77019a1b242c68a6f0412023c0b382570286024c4a186e70dc6039a0b3cb8d18be07c2047c4570902147a046c86d083e02bc0b385a5011a21d441480a110ee0f4c116847d04ae0e041ab80930fd102365c6808f194e02343fd85a70b520614057826104be270442c41858d82024c3f4884b0702173c62f822f0262149c0c283790d66062c5e680bf0a35059e43b887108ae00e4295408f8196023c37240f790d2134c02b852113d2298c31c8877019623d423c897107a60eb42ed81411816192c5778be10cea18fc2678a7701ee08cc28c886d158a))))) (q (q (q (ReplayFast.packedGroup 6 0x302c62f83c682e321ac43488710f62104c25987130c5e2e344f48419156e2b344b889f906b2273c55f862303fe0aac17d8291086a11542698c5f0856302c3c8896902e2022c17a423b97c221dc434887110de09345c68aaf13d2106455b862303fe0aac385886d097e2b14566897113f20d644e78abf05f60a4421a845510d619942698a7507822bbc2638a0d14c62e0c089847b0e020bfc1fe8c5f0a0608ec42a8853109e245460581b101ca0f9451f8647094a0bb45778877049a12fc63e8aaf13d20f1c1d78c4d150a0cfc124809b058a02a45e5840d009108ee5c68aaf13d2106455b862303fe0aac385886d097e2b14566886912e227e41ac89cf157e21c4007886f15de28345c181130e022f8417d8291086a115423d82ff0a060bb462f83fd10d6131c5318877132231f453a82a30bde17b42578c0b0a6e21a4438800f10de21ac43b8c7d10da26441fe8c5f155e2b1425f89f9171a27a420c8ab7159a25c41ac89cf15de2834089862303fe0aac3858abf17061c042818be105f60a4421a845508f60bfc17682a30bda17bc2578c0b098e298c1e08a7507220cfc04d87bd05a208ec16185fd18ea2a141628bcb08f2085420689b906de2fa41c68bd7016e038430e81a514ba25e414a4537989a1b143e282d104760b0c2fe8c7518ee31b463788f70b3a318c1cd80b718a6264c2bb44a5811e051c3d2872e858b2f845ea8be913720b1447882f10f9604ec05b42a3904e199426985d50e7a19d420780830c8e193c4bc81cd0cf6075425282a3037a3134213450390d621a443884fb069a302a0decc6f0bb225b40de850c8547092449c82a287fb2e3455789e908322adc31181ff05561c2c43684bf158a2b34434897113f20d644e78abf05f60a4421a887108aa21bc5778a0d022611ec5c1886b18fa21d4627839118be06241a68c0a874717b42f782a9879a18720b8c4e10f2205c2127c24f055221dc4c883bb112220540d841a9955e26e41628bf517ee23c43e58781086606a20c4cbe10e020bfc1e341178d221e5c41383bd077605ac4018189022e06944bc83a2833f0ff40cf44b997d212e2257c7170d0103e618380f8895b313424ccc5306be077c168823712de0b0a200c23706be1002242c70112221212247cc5f078d067e53a819f10d5112634887ef0dad003e43b854d001e21da0dbc4d30cca06da1efc9e9093105ee3d686b902f5003e437800f10d221c4435834d81c221543dd85ed13e50b361de81b0856306d432285030be506de256852d07bd01e64b8825080b31794274872500b1016e62a835f18be077c3e94059869a055202bc86d097e2b1455789e909322832007cc0b10de003c5e6887310e22abc4f48419156e188c0ff82ab14ea21ac434847905120b345f08057049a0c7c26989f9062e11bc4b88665066e1bbc577862501e605e44d7896d086a09b423384c30efe232c1e08873041631f40d880d910c20a0402c8c5f0562148202bc2cd17c221cc23c8c0b179a2e344388aaf13d2106455b862303fe0aac17d8a7510d621a45bc85a50eca1dcc63e84670efe015c437886b0cbe21cc23c82cd17c22f344f48623155e07fc20c82ab05f62de43b28b8d10e216943b984670efe31f41448c0b156e29d443489f908de25c4269893d0dde123c5618aef098e26bc1368a63011a01fc4658bd509f62fa417689b905a61f443e5842306ea006c00e8433066206dc02d806300f21124337405790da2b1438584bf159a023446584fb05da27e44b886ef095e273c03f8bd517d226e416987d115de015a290cc4d078d12be53589550d39112619b8448891f29d44f489f910d225c4377886f10d6197c269887108de24f44398479059a2f845e68623155e07fc20c82ab05f62de43b28b8d0b4a1dcc233877f18fa302c55b8acd15de131c4d7847114c6023403f869d11962f5427d8be905da26e416987d10f96108c0cfc37b033e2832227caaf0b3a25b453583fd891e2832169cc5506be0092166c873051211e4605886f001e2f345c68871155e27a420c8ab70c4607fc15582fb14ea21ac434844f049a0c7c26989f90a720c5c4c2846f12e21994263886d158a1c2c1698aef0dde298c25f8169159a0a4421a82cd093211c41c38467042a28342618c7d016e313408987830f3e0ff2227c87310e221ac434844f02d214e4436444f90d221ac438800f10de21cc5e689e90c462abc0ff841905560bec5bc8765171a16943b9846718fa11e46058ab714ea2bbc4d7808d0f06113c434886b0a7221c2227c86d158a12fc566838300fe2f5452384fb05da27e4237897109a6131c3d88a6318be0a843e78665070d0ff65ea8a470f9a13ec1d4c9b900050e1e45180f30a6a10f421942a19372000c5428c4d07220eba001cc5306be077c001838685330a841614295900610ba136c26d08e21ce44aa81a6816f2e3405b887083bf317c3e241bb98be0a641db41a98216108a012cc5f03bd003e43b887310ea003c0a78295004a21cc43a840d10750096007886f0bda21c4435886901c21eec434800f10de17bc43885ed10d6187443b8bcd155e106455b862303fe0aac2f2870b05f60a4421a8467158a2b34436891510ea302c3bb8869097e27a44fc8971098e2f340468aaf14c61a744e7807f17aa31f4627887518be0e44290400f8376003c43c8873051a) (q (ReplayFast.packedGroup 6 0x2bbc4d78a01071e2f8443580090cbe11bc2f2864110a6009402a87fb0c8e02c43bf84d3147e13ac605897114ea11245318c7d00fe2e0438084fb05da01244dc8be917aa2f5c5e58423081a27e449e8375003623ac2198a5f02fe283456183de815331344fc84a504da13ba02ac84f0b150126256839118be133a012ca7513d221ac43484c714c61b24008800f10de21c42758c0b12e2313c43a85a5171a188c55781ff08320aac17d8b790eca1dcc57789af14020e3c63e8ab718be0e4427789f904d90046004886b10d221c429c80108027209c408401190d621dc4348871001e21bc00980090bd60d442558c5f12e211bc2698be1049a179432f8c7d171a2abc4f48419156e188c0ff82ab14ea2bbc2638179135e298c21a83c10d920044018885510a6213c60589f9127a09b455f845503620e9c06c87fb0afa16cc32380250382129423d877f119613ec17687bd0092105c14d82490989012662686c518ea1e646388c6318a626e45f48bd500922f2a008c877049a21d400883ff068e02a40ad83248093082c14040318bca21dc18c81b0802721a443784d312e221ac438846f0026317c5f08877001e093400485e50cbe31f45c68aaf13d2106455b862303fe0aac53a83c103622bbc26380e50e7a0364068865102f226bc53185730ff628fc429884f086a1b24605864713f224f41368abf08aa01545c689e90c462abc0ff8419055621dc4348871001e21bc1268aef135e21ac55b8a75098e298c36489710012197c62f85e5078206c439e80e50ae6214c4278179086a27e41368abf08aa11bc269893d181628fc2f58be118fa0e44124833f0e46026c05486a70afa16cc0e0877f004a11ec46584fb05da0ebc54289b917d22f545e58215081a01240184055989a1294058877f078e232c261847b1796044c18f8213030a082c1ba831710c22a24545813f08660cbc1948055007a05140758883080e060205bc083017102c6435848d03821fcc2d94025971a21c453a886b13d221a408983750b8a0694104861c802721bc43480090bca21dc43a83b910e2003c12681b10e7a2154605886b10a6213c391865f08de0cfc25585b3038225c41c88c4f18be2f8463e8aaf13d2106455b862303fe0aac53a8aef098e05e44d78a63086a0c6c3648bcb13f209b423383ac801321dc4348871001e21bc435886d09a619940b8804301c21e5c00482070f62104c25981690026209c1e680b1145d004e12788748013003c4378871001213ac605886d097e2abc4f48419156e2b14566886912e227e41ac89cf16f22e043cb807f10ee05c40218b8d0c4607fc155870b157e31f438089e309f621d4626844914c6317c0b486c51796283c5778be110da12fc5578419156e2b145668359139e01fc5ea8be9171a188c0ff82ab0e162afc5bc8b810e020bec148843510e2115434284fb05da169453a86ef10d628340d48423004a1f2c1b580130fa102c60da81cc802723c4219400990ee05c4007804310d621bc332886909a621b4438824d047621d441380090f620d440b484ab1136031c1ea8522801321bc00488551816213c429886d02e2106c4348871001e0a6c5f0823b189a21dc126814d171a2abc4f48419156e188c0ff82ab0e1612fc5628acd12e227e41ac89cf157e0bec148843508aa21ac332846f18fa29d457784c7141a298c5c1811307820c8c23d870105fe140c1358c5f06a205a41fb86c50956148c1d38bcb07f216cc1e483cf058a070418e8025027e1f4405b87ca801321b40b8841b10d221c4007886f05362f8411d8c4d10ea21dc126814d171a2abc4f48419156e188c0ff82ab0e1612fc5628acd12e227e41ac89cf157e0bec148843508aa21ac33284d308de31f45778a0d1706044c1e0832308f61c042818c5f06a205a41fb81b10956148c5e583f90e7a0f941ea83c9079e19cc5ea85ef0bda201c32785b301622fa425780090382302c18e844503660a1c0478013035508ee4f1887682e321ac437866510d2134c438846f001e038411d871311461ec42988533082612cc0b888270746057c401884f0d3e0df43ad87f3028505c60b8823b18be21a4438886f001e18bc2758c0b171a2abc4f48419156e188c0ff82ab0e1621b425f8ac5159a25c44fc8359139e2afc03f847b05f60a4421a845518fa21d46278391089a2f5c2118a0d15dd08ee577886910e2003c0b8823b0892298c4378b8d155e27a420c8ab70c4607fc155870b10da12fc5628acd12e227e41ac89cf157e01fc5bc8b810e020bec148843508aa1a142758c0b09f60bb45f0886b0b4a29d43778c7d141a108c5eb8be903520b4c1b5859d06ca0b4411b82c30bfa31d462f8a84847721bc5c68aaf13d2106455b862303fe0aac385886d097e2b14566886912e227e41ac89cf157e05c403f8b7917021c0417d8291086a21c422a8685001e13ac60584fb05da31f427941a997c206a442189b882e321a4438886f10d608ec3d8841309a6199423788a3001e1c4c43b824d078205c441381b101ca0f9428284ff0f6221ac33287610ea60d843a483570d1e0e9c0634171971a2abc4f48419156e188c0ff82ab0e1621b425f8ac5159a21a44b889f906b2273c55f82fb052210d44388455001e08ec317886f15de2834089847b0f0621dc63e8875189e0cfc1c8831b17962f54523817110aa) (ReplayFast.packedGroup 6 0x2b6413869112f2125c39b80ad139100665bc86bd1702039c3cf80190992026447b8a0d02ce146a00ccb8f03562f54523844d09f6292422782a100321202213cc0b148e13ec3c1879f18be113415088d30f9a225c5e5441d89f6106e1768407950a0eba201c21307fb291400e88d505790b0e3a382d118a608dc28082c287f30b0c2fe82ad09290fde43c88270e261d4424443d9865a25ea1e7ca7510d225c44fc89e90c0210f421943c997aa09ac1578426875b09ac03f87bd17aa0b44157841c854f2e3c15341d5958a27a44fc817d03a90a9e5cb82a6874f27a44348539140a10c21d1c01b003a01aa1c6cbd5071201fa1b7c86910e62f2c25087970a22044a173c87312f20d0a171c8770512251412b82e705c615140d843678646146a0a3c14709dd0d6623380e707c109d64fc862314ea10643d086bb026604043668b7917022e34500807f0e0213ec62688710b4a21b430989e90c462b0c17e84150b920e3c342879f10d225c45f0887509de1b142ce81df05a208dc16185fd18ee318c62982ad0e8e09d4381433b845a0f741c0432f81ce2f5462f811d078d0c3e19682570ffa0c3c14f834280fb31b46378371073601f2194c8690c9615c4002415190d2028433281508537028429d420987b610fa0e3c02710d621b424988710ba221a41d886ff034a071a091c85f09220732062c29b082e21dc1a8820910d20314091841710ee0a6c201831c8413239c43a41c790e211bc2698687096a17fc0e386b304120cec0338a1c864b21a43258a9b09a60c14324432390e227a44348bd517ae2f342118449141a298c34e430590d21bd4193852706090c7643984a106390c7e43484d30a25048e14d812310ed0abe5f0847912150a9e25380b513d211dc253802114b90756566861682d721bc2f080b8824b14f43248514823b11e452340e788f21e0a061c0950185031643b85dd0012032c06286e503aa0d442418261054e05e41e980e70af2096c4388869024a21dc1a8811c824b21cc348879702d60abc09280d6803f21cc3b5801e824b21cc34880431009001e434879709a604942ba848d0382095449f800707e6136c287416f82de2bba01bc03710d50c76439804303e50c6e2248a62818316ec2ab857b01b900de09580370241027e04f80c11205036e434897113f227a455b80db0f45013e531817d155e09b411a401f893a160a00bc01710da007c42b88a5009d08f60a28228842b21b425f8ac5155e08f434e8a27042903361ec80cc8227143c3bf8c4f10ea0e444e8811286332abc4368ac5097e0c620c8c191032e061a18cc22914190a9626982a4859f28c40bf42c98a5e011a162c38309dd0afe2978472854b198447c42a38e5a1832023c465008d0a165e68bd510f20a14226885518150a1e16388550f7602141414285979a2f543c1887302fe0c8460584508503293c5eb425990da107c42b417982f215e443a41fb90e20f7401c825903f5099e31188690c7210ec1338a6284f721dc49980e510de094633083f0849f1c9c1524249955e1c6c0d58b8102fd08ee3d4872101bd085655784a70f12008409d810a842727e45c7837b02dd06ae5c786bd11f601b2012caaf152e00920d4c1ff05f5060610b805d0e760b220b7c9e902dd05fe5f08bd50e0212e20bcc87710ea002419f83d104ae148a0b8c33f07a2095c2914169955e29c42538021016a05a20b7caaf148a008400c89d702dd003e4f4800f10d101e64f4886913f201e20b7c9b704a105a652e810a828b27a438c8868827f13843d7828504a902c623c80b110e5044e4be83e081d7298c561819f10d903561c786f304f6257a058c099059e264a054c021016a2a4a024c4bf155e273c4fc83de801f27e44b88358801300242a68876801321c44358869001214e4007402588821c3436d4011857e0d9a007c869001e00443cb886b10de21c407080090cbe21dc012804308de134c2f5893d06a201242c48585015221940d288270d22200c3bb842f098203540e885ff15490126008800f10de21c42758c0b10ee002401288690bd6317c53a89e913f225c4377886b09a611bc5f085a5171a188c55781ff08320aac17d8b790eca1dcc2f2865f18fa2adc57784c70ff619044d78a630c8e193c4298a0104da02c41c7807f17021a1438084fb05da03ac438886b082e11bc3bb88e307761874440804881d721d462684a50d8a1ef463a879918e2318c62989b917d22f545eb8bcb084605a456183df033d02a6435858910ee21d41ff87df11020c92024c7230af9009643880110b4a2e343118aaf03fe106415582fb16f21d943b98869001e1e5c435886f01c200242f2865f18fa2adc53a8aef135e28041c78025104e112453186c900aa11bc26985eb09d6200c60580490b1216144328979034a020c41e836102de10bc62f8629107221344b681d10b8a158438d84ef189a18d42d885c10f4a1bdc184404990e221bc004886b10d2004400784eb1816134c4b8802500aa29d44f4844914c61b242d28b8d0c462abc0ff841905560bec5bc87650ee62bbc4d78a01071e179432f8c7d156e1fec3208c5f0c8e214c054887110d621a4008800f12e229d44f480250892298c3648aef155e106455b804913f209b2024c869001e21bc04d8871002216945c689e90c462abc0ff841905560bec5bc87650ee6))) (q (ReplayFast.packedGroup 6 0xd04455884b06fa1f6c0a8401789a61994451853110f203841e687b10812043c20986830ff613b43ab87610ebe12cc170864f10a60d841548821036a0e2c0ab840b1459000e5bc89f90042298c4f4886912e221ac47a8ac510da29dc0e28b810c72188c35d817d026628143fb86ed05f61d942e486f310de134c60580c510f2107c1e980af00060f0c0508c7d0af231340df887100fe11ec47a8ac510da071403f8479002e234c577860108462f5c62f844c800721b420f8b7913f2008453189e910d225c443588f5158a29dc0e28b810c72188c35d817d026628143fb86ed05f61d942e486f31816031443c8aaf0cf212fc00b8a710c2a06ec4388b8d084616945eb8aef0f9e0cac27d801f18162de44fc802114c627a4434897110d623d4562886d14ee07145c086390c461aec0be8133140a1fdc37686790c2a29c40dd842317ae2abc43885a5171a12fc57787cf065613ec17d87650b921bcc062847901ce26e41768c7d0af2000a00fc8730f2e209c348862f003e1e0c4dc8c5f11a60bb463e8406837f20a4065886904ae06bc360809311fa090419d41bb96f227e40108a6313d221a44b8886b11ea2b144368a77038a2e0431c86230d7605f40998a050fee1bb433c861514e212fc4c88aaf015e0f4c20f82fb0eca172437980cb10de134c062887904ae2bbc36085d3012601e45eb81bf10d6095c2e98c4d10da02bc20f81ef18160a24073811d04861e7c27d818510d6095c2e98c4d019a31f40dd41bf813e08cc181818f00ca01d20c8c879061a004a0c3c879104e19720c0c87118da29241b9832d0051054e40a833f03ea0eec04d840d0a46072c13c881d06ee16b209ec4050bb60f3437f412384a618440e540fd9196123a078c3fd00f103be43c87130652195206ec4b70cc2183c29885250b9a11ac08482a510f220fc2f283cd0756024c07880ef01ba20a42dc85650d26212c0e688530b9e15540c582ba81bb06440df81868043008443480c510f2131a02ec57b0c9a0304438846f036e28b43d8805d064e1a6435781d70aa6167c06e406990e61c4c41380f880bb134c23783cd0f620f5c2598122804301745f0862310d629dc21d86bb05f62de4577841510de009c55782ab135e172407e887100d22f34233887308f21dfc1448b8f14020cb412b8ab710d2193460580c510f205142698021119604f42f285cb04f6058c63e884f189a054c0478c5f078d04f607e886b10de0174438806910e60a24016886c81870a2419680c310d503fe3e880fa81fb01745f0862310d629dc21d86bb05f62de4577841510de009c55782ab135e17244348449179a119c43984790efe2adc326845f1816031443c814509a603f433082a518fa0f9447a858f0e360b243c7896d119613ec17680ff10f221a463e827b189a317c1db40ff80fe0ab41b282d10af20a6411b40fd90d229dc0a2805d17c2188c435843b0d760bec5bc8aef082a21bc0138aaf055626bc2e48449179a119c43984790efe2adc605886d158a12fc5668229070628345c0878f14e2232c15684fb05da03f4144802c81fb108c3e587d101f731f416940c3845a02bc44e806b0f560e4c06140e38f961f44169402d865a21ac1ed82570ce2063c11680af083e0d542b6838101c600e408f802d097501764f4862310d629dc21d86bb05f62de457784150fde21a4437864d08be031443c89f9028a25c42698593026626bc2e4805d10e22e342d28449079a0b1c3d88a0110e62f34204838f12fa11e41448c7d01f620fc33084b702120a942e683e512da15fc42f8405049e10dc21284290d1a03f413487c70f1a317c6268b8100fe0a1207dc869018a21e4437805d10e20b1c1e6844910e611e45e685a516f22bbc4f4862310d629dc21d86bb12e227e40a28593026626bc5c68a0112fa0bec20a85c9071e23d4218807f17aa21b463e88790812134c4358c0b18be04bc0578579039a0e74626833501f6113207ec8730f6221e40e6839d0966187c13f869f0ec61044175818105961e7421240fb84b2234a059c11d01ce13ec17682a080bb21a443784d310d6193422f80c510f2095c1ed80cb0166179441f866107ca1b040d783ab0afe16041cf80fd01f60e7402e89df0d3d02ce435886d05e602cc43480c510f221bc26983cd058e102463e864d02c621ac0348bcd16f22bbc4f4862314ee10ec35d897113f205142c98133135e23d4218878f170221b417d84150b92119c4398479181604bc44b80af083e073407f840517aa2abc0858a30816721b419683db04ae08b4057841f03f609cc038c86d07b614ac03880b281ff21a4269864d18be04f419d8c4d089a31bc47b88d30fce0aec07f86590f2904be43580cb0c9a15fc2a9865701ba04bc25e42938fde1a1c2d5424b925619ea0e7c2930495000e626800280431e3c4be878d004202d40e743f990e6209c2da406f904201ba153c4fb05da2f841e386c50b3a1f1451082d114e20fe411b41ed94c627a43118aaf03fe106415589af13f221a44b88ab710d629d40a2826d16f22e3c50081a9082a17245c086f30d0a1e7c0bc8ac3054e003c38084e301d613ec6368c6f0b3a23dc469840307360af44ba874703da0b4a201ca7510d62de45c78402860f31b463788f70fce14520b3c91f09f60ab420d409f90e61e5c38988270d221224455809f060d) (q (ReplayFast.packedGroup 6 0x31341568a71141a25d446983c681a70d9463e857905a231346298400813b302c27d82ed18be19842698879054a31f42bc841d189a011c427805e808f31b463788f7025a1f9c3da8934804721bc0018023004e21ac434809d10e2038406288791052192c269804710e60b9c3cb80550d2212840f887c3036a155414d89ff10a61dec0d1831f0fd61f62047c8d312da018c1748a3d0c49011e62f8b7913f2008453189e9000621bc011802714ea21a44b88ac510da21ac050808f0f2e134c3368535087a10cc0e28b81013a2e3431c86230e2a1e843858a0100fe1c045f0847910e2169435d82fb0eca1dcc1c7877f018a302c023874708460f3c577408f98be11e40018be1013a008453186390c461c544378023004e1e843858bcd011a232c43885a5171a2de435d82fb0eca1dcc500838f0efe21a44358971018a302c02382ad00fe0754577404789f60bb4050886909a621e463e85db0c96101c1f6816312da03dc427808f08ba171c023409d865a095c001886f0046009c53a886b018a21e42ed88690c962de44f486230042298c31c86bb05f61c543b28ac510da27e44b884d3014206bc47e8aef135e07543fd85c917021bb42c285870b121bcc173868505120c5c144847912da31f4196825716f2107c1e8822d13de25141d18c4d057218045e68c5f059d017e629835f03be0b4462f83848047000c4f4802114c618e43118715155e2adc385886d097e2b1456689f910d225c434e89cf16f22e0437686bb05f61d942e486f30d0a302c062802300fe002438084fb05da31f425f8c0b040231345778a0d08461d1c24c402390d206bc196825700be21bc269886d0006031443c899107a208b404e803f10e6209c34880c30a460d5c19f83530ada036401180930626256435188ab141e07cc0d18131044e141c36540cd93f227a443489710d3a28345bc80f0818721cc34888270e6e0f4412b866501c2200c291833f06a615b406c80930362109436a836d1156045c22e834f022a18744bc815d03cd00fe11683d1083e0cb412b82890ffa272418b803f056e0ad41598183039e06cc0c6886104c60b8a04ec22d07a221b44c8841f065a095c06580cd015e07bc04982e3036213dc43983bf014615b4348803909761bf40dc84b50dc6265a02fcb7910da12fc56289e90042298c31c8aaf156e2b344fc886912e21a744e78b810006188c38a870b0dda21ac47a8a770c3228c438086bb05f61d942e486f30d0a302c27d82ed17c2107c05781ef013a21b420f84bf158a27a431c8aaf156e2b344fc886912e21a744e78b810c461c5438586ed0e021aec17d87650b921bcc3428c0b09f60bb406688f501962f8412b8aef05c6017c0d8807917960efc3a387cb05de03fa04ec871171a108c2d2874701f60dac5774073830a21ac1e980cb05e6030a01bc7cd0165000e434800310de134c01b88b110e206bc12b8b8f096e19841728207018a21e441f8b7913d2188c0108a630c721aec17d89f912e205f40998765181609bc0b8801f07a208b463e8523040a22fc6268aaf00520d5c0c087b30eaa1d2c0d38a5f030e13a41b083f908822f3442788210b9228043db8aef08ce25f41c18b81172e129c197403790d6032c434886f0006198426984b70a4a031443c883f0bca0f4c2cd803710520f0c2dc857900e621ac2bc80a110d20f0c43c88290cc212dc41f85e50b360f4c2698257037e07e40a8833308ae1d5428f407390e20f342e687b1148600ec23585310242046c4078803039a04ac429884f01ba155412d84e70b9e0c941fd87eb01a500de435886f0006198425b80c510f220fc2f2859b07a6008447a80cb16f227a43118a630c721aec17d89f910d225c40be81330eca134c5028235004a2e042e486ed0de601cc5bc886912e200844fc89e9046a2e043118a630c721aec0be8133140a21ac47a80250dda0bec3b285c90de621bc0018661096e031443c883f0bca166c1e980cb14ee134c6058257065a08b401b85d30d82024c6268c7d030e027c5e68479051206143fe878f15de039c510879f14e22f5408e84fb07521f340fc809d02a2084c0fe8ac300ca107c18882e080e721c403f82a50b9a042423d896d007611ac0908191025631f42bc8073189a317c14240d38fc2034a0a8c87910d61b042e980cb07a6198425b883f0bca166c01b84d30b9a00ec09080dd07d1000e43780c510d2000c0a8810f003e21c20a8cb7900062b1443688690042298c4f489f912e205f456680491702188c31c86bb02661c2c37682fb0eca172437984bf155e21bc2698665040e302c0628c7d02a221a4062886f00061994269887904ae0cb41e8852304de0d5c19f88a30a6614c40ab886910de134c001866504ae0cb413788a30a5a03141e880210a460cfc6268357045a31f4436841f16f22b1453189e9140a27e44b8817d159a01245c086230c721aec099870b0dda0bec3b285c90de62abc23c8289112e1ff42198a8715de042c10a8615002e2e3c5228bd7084d055e439809f00aa209c38987eb06fa0d820a8c87100fe00240db87b118be11ec2bc896d08263134577875306462fdc226410f90f2101407087b11006104c3ab87610681007e050886910f220a42ed864b09a619941038257065a0f44137852311a2198c0a088a306ae0cfc42785890e4a1a1c29985310126) (ReplayFast.packedGroup 6 0x21e443a8023006a009c53a800b0832087c3b287730f421c2c500838f158a2b3463e8c4f18160e44577861718be13ba01ac3bb0c96134c332833f040200d41ea86f907c9031e1a583e4806b21c4237866509a610143d881430d321a6c43280c6804721ac001857910e90086001873110e9001e1e8833f0a45000e43480c510de008c01a887310f21e5c01080030062001c4388009179616945bc89e90c46298c31c86bb05f62abc1558765171a1dcc23388f5156e281407e802518be15e462688f518fa302c277878d15dd03f643484d3054a1d342ec896d057e0fcc3d287b504a900c6439882710d21e5c3488737004e12841f1886b09261c22003c869004621bc082865f09a6095c196826f127a031401a887318fa008453189e913f22abc4b881a7000e00d4439869110d2031443c886f0042008c4138797020a197c08a817104ae032c1e880931156313447a8b7913d2188c53186390d760bec55782ab0eca2adc1968bcb00062f846058a0509a609bc0128c7d127a1724577813108ce1c6c365878f0d0a11744b6850f01f9001e53a86c9045a0f445bc86230c721aec17d82ab0eca2adc5e5887901ba000c5f08c0b02e2148c626835706a60d5405f83bd0fd6024c01880d901ca214c577856d07ca001c4d784710c8e17243c784670f06232c62f886910de134c062887901ba07b425283c6817f21cc34888270f2e147435188ab02621b2c25a845d03a2068c1fc8597017e141c1f2410590d6045462f886b004221a4062886f006a21cc2bc8c4d18fa27a43118a630c721aec55782ab156e29dc36488f5004a25c44fc823516f22e0437684d3045a2f2c17d87650b92119c1ed80cb04ae1a4443c88270f2e000c605847d0126157410488ab15de288451884e318da0e643f383710736089c13281e908ae0414212411584ae1b02078cc7d181624cc29040e394c629d4364886b0c7229bc0508432806b008c001886f018a21e443484d3006a009c435849301c621c407080f10f2e1ab42f58979022a0a6a078c0e3171a2de44f486230042298c31c86bb05f627e4434897102fa04cc3b288710b4a1dcc0018023051221bc2698661006a0284062887901ba011c23c8be1179a119c3bf811718be03c208bc101011a232c62f80fe822b07340d2829481ff27a44fc886912e205f463e8c0b083a0ab403f86cd15dd03c60018be108f2038c5c68b7913d2188c0108a630c721aec17d89f910d225c40be81330eca21c42d28773179a119c3bf8023051221bc2698661006a0284062887901ba011c013886b18fa29d46058aef135e0234465841d055a01fc1c480eb89a6006c00e84330662018c21e866f0a6a0cdc39740e390d221bc01a80c510f2000c013886b18fa008c2498a7509a61984050882916f227a4311802114c618e435d82fb13f225c40be81330eca0a2423c85e517c2302c12b832d07a208b40b8826f062e148c57783b5189a03dc1ab89af0b0e172462f803f17021bb4379877f078e232c3c78bcd057225e437d82d8807f05f436683a3071100d65bc89e90c46008453186390d760bec4fc886912e205f4099876510de008c33084d3140a0a24062887901ba000c6058aaf034e03c407180eb10f217ac413866109a60a242f28257065a0f44116826f010619a401f83170a460ae41ab89cb05b2250403380350df6145c0fe871d0ac61872075c871171a002422585a5054a011c47a857918fa00946268a01071e317c277878d15dd038e0108a6313d227e44348971155e069c5bc86230c721aec17d817d02661d9443780230cc2134c502828908f2031443c80dd00062f846058bcd022a2f34078802114c627a44fc886912e22abc0d38b790c4618e435d82fb02fa04cc3b2886f004619842698a05051211e4062800317c2302c12b832d045a09bc577893d135e013c63e85c90f1e119c465877f09f60bb401f8ac307be03dc0718869051221bc26980230cc20cb411680f104ae09bc49e80f70042298c4f48a05155e27e40628003179a188c31c86bb12e205f40998aef135e013c5bc82fb0eca1724233803f15860f7c5f084790efe1e3c4658b8118fa302c07f80eb14620ab462f841c81c706ac15680d301d6100c071411590e2002422582a5008e23d42bc846718fa0094626877f011a1e7c46584fb18be0eda041c40f010605aa07fc4d30cc20cb412b826f127a027207bc8d312da0ba429786dc81e3008453189e913f221a44b88aaf034e2de431186390d760bec0be81330eca21ac11a8a5717021b6c37685c90de603dc0018be108f227a4311802114c618e435d89f910d225c40be8133155e069c52b86db046a2de45c086ed05f61d942e486f30efe21ac47a8a77018a008c605807315de2b0c19e86151462232c27d82ed01fe00844358869004611e40018be113d2188c53186390d7627e44b8817d02662abc0d38a570db608d45bc8b810dda01cc5618a7711ea2bbc19e861511960bec3b285c90de61dfc60584fb05da28c46368c6f11ee0e641cd87e718be0af423180f1149e2e3c3a3836b01f503fe06987470426317c07840f790e201fc17b8c5f01e311e40018be111961dfc60584fb05da031443c886910de008c33084d3051203741528579008e31343628c7d075d037641187ed0abd027662f8be108f21dfc4658c7d15de0a246058579013a)))) (q (q (ReplayFast.packedGroup 6 0x374605814f13f205144b884d304522834518861500be21c4211832310ee205463e806718fa017c43885a510da12fc5628aef155e05e44fc886912e22de443589e90c4629dc21d8ab7159a0e0c5c0814504522834518832308462e340ff81e5135e1bb430a81a9082a17243798c0b000618bc2248c5f14c623d43e780b280cf21cc5e580670f2e18bc389882708921f340028a0f18be1e0c52389b90d82191c313841d037a1a7a001cc0b18fa317c001405f90ee21b4435805f000205240a588d700d901be0fd868a80db1de40fd89c080bf017c43b406790f221cc3cb87130d220fdc01b405f90d6032c63e886b07b61ec4000886d0292052c46b8b7915de12fc5628aaf13d2188c53b843b156e2b341c18b8103fe07944d786ed13f221a44b881450452283430a8a3110de134c0d484150b921bcc60581790da224cc1d583531382313403a80390466047c450850d12da03d402f8bcd0c5e317c140844c80bf000443681490296235c43583db0da2302c4998c4d0c462abc0d48b7915de10540ff81e5135e172425f8ac514ee10ec55b8acd07062e0437686f310d205141148a0d0c2a21e40bc8357012621bc269835300ea08cc04f87b1114214344b68c7d14622f5462f851a806f21e412586948003000443b4003979a11e401b400190d221bc00180c510f200040bc805f10ea1cc4438885503e205ea000c869018a000c43c886f00be01bc06288790006017c434886f08d2000442a85e5009221cc270866510f6095c033806b10060cb4144873d0f260f44116826f005209cc49e807301161afc395868701be222c0b081db012a01b2039c86910de0314001800110f2215402f846904ae019c03582f480df21c41a6406d82621162035c32d04ae21e442a85e50e7a199423480dd09c21e4c04280890e5a0d6c25883d1045a09bc139895105b622fc27e87850f5e122c049806e80cf21542f2873d0d7205ec2de81b5059a04d2024c8790e2e02ac278402b883e0f4411680290441000643480c510de000c02f886d08d221e442a802b0002176c41481f10e7a05ec1b183c4804721c420f83d104de1cfc0148067093604dc29440018006031443c806b0e5621bc42a808910d2022c06f87af00be05ec3e0839500da1e4c039886d10d20314437800300be01b4035800110f2022c0bd8991014629d41ca822f0e56215404480df066e00ac43883d100521cc4626826f083e2de44f48623155e06a40ff8ac5097e19fc3b280db0e1617241498a63159a01245c78a0101aa2e045f0866512e227e427084790e7e0e8c24d80670cf2076c2948615146205bc577852d17ae274463e802280e721cc1fc882702da0d8410e81c30b320782035c869018a21bc001805f08d221e442a82f510d20314437800300be21b4036887910aa13843328469081221ec0158793054621c41968085083e0f4411680ad005221cc2a4806a80db11a443c88550e421ea44fa86bf08120bd443c87a90cca138430f84b30872111a02fc86b10de017c01380c5000621a443c832110e2176c1e9862d04ae21e40138855080a08ec0408119085a21d202fc06d0006017c5c68b7913d2188c4358a7708761aec17d8aaf05561d9443885a50ee623d40bc886f018a13e45f08ab718be21a4270887910aa1e4c4fc814501fa25c423681c9004a1cac4398bcd011a31f42bc828708f2119c07388cb189a08d41d6406d90de017c06288790bca05e44358003020a05e443780c50006017c27c832d04ae21e443484e110aa19844b889f9045a21ac1e98c5f16f227a4144806d02f221bc06284f908f22de44f4862310d629dc21d86bb05f62abc1558765156e23d40a280250b9221a44b889f917c2138443c88550f2611b415180fd03921cac1418bcd14c608d42338b810d0a1e3c4658c7d00e215e4075406d84e200ec49e80f700da21542e5406d94c608d42bc8c4d17c211e4311886b14ee10ec35d82fb155e0aac3b28ab711ea051401285c9171e280406a877f17022e5c0398ac30452317c63e8aef00da084c242410590e6045408840eb946231341e4407190d225c44fc8a7713d22884577405f90d60f4c001886d00be21b44c8886900061e4c43780c510f20244434886d10d60bcc4378003018a21e41908257083e21b405783d3045a0cb40fd807104e5017e015805f189a0cfc216405f90d2031443c886f10e20c845f0885509c221ac0e4887308f221b425f862314ee10ec5578ab7158a2b340a28229139e2de435d82ab0e162f343c788cb0b4a0bec3b285c9171a28041c7868500fe2f5415782ed17d231f402f83790f96108c5778318812321ac0c7802d09a2028a011c29d0efe232c5f4826b15560de402f402190d221cc250882d0f2e197c07085db0c96117c2bd834912fe158c19c855104222024086821a801721cc250882d0bb627ec32084d90b0a1c22001c00310ea008443488710af216945c68b7913d2188c20c86bb05f627e44b885bf02661d943b9800b135e2bba005ca01071e317c062887910de000c43a886902f2192c269800b0cc2008443880a10af221ac6058c4f18fa0eec19f80c704c20e4429c8be113d2188c20c86bb13f225c42df813314ea2e345bc8aef1522131c4d7858914c6280427786cd0712024446a820301d60dba005c02110e216945c68b79000605e44378869018a) (q (ReplayFast.packedGroup 6 0x26bc500838f09a605e406e8c0b17c221cc5e6828908f2011c4be877f11960f1c1008c4c803b003c004854d07a62de45c68aef13d2188c55781ff0012099c15589af1402000c55b8ac5159a21b425f8383170201fc38085a5035210543b9838f0d0a302c27d82ed000205240a58815029a21a462f818f08a6007453b88b5098e31f423f8a63189a2814362810b0f8a108c161401d98be2de45c68aef13d2188c55781ff0012099c15589af1402000c55b8ac5159a21b425f8383170201fc38085a5035210543b9838f0d0a302c27d82ed00020534434897113f22f840bc823d141a108c3a38c7d080e0b4c2ce806d06360daa00dc41f03360b52007cc5f18fa095c0018869035e08b419685a50a9a27a43118aaf03522de4577841510de302c5f081ff02f200044fc8971001e21a443784d318be095c1e88003035e0cb42d2854d13d2188c55781a916f22bbc20a8be103fe05e40008267156e0aac4d785c900f20a9407e866100f6006c23784c714c6186c47a848301961b04502878d012602fc5c0828908f21ff437686f3062e1dfc01e80f11382232c01c897d09762f3437e8691057212d4040866e8037000c5778623155e07fc2a68267055626bc55b800100f2006c0a58149032e063c03a401b95862b344348a77047a1af45bc81a9082a17245c086ed0de61a1443781af02f203f462f801b019611240788a630e0223d41bd8a7080372de45c082a510e62f343c7809c801f21ac53a84190b7e131c0a282ab14c609b44d78073000e2e042e48c4d0dda1bcc342805701fa138c1e38a7106ea006c00e88eb14be28ec50688cb001e25f456183a31795015e0018aef13d2188c55781ff08320aac4d7886912e216fc2a6886b098e09b45bc81a9082a17245c086ed0de61a14000825707a2148c0268007189a01cc5318a7518fa06bc116832d10de302c5f0817910da015c20f80c30c2a2724144847911960c5c15c82a681031b8c42e407b84ae1a9203cc9e90c462abc0d48b7915de10540ff80030a9a099c15589af0b922adc434886f09a6317c63e825707a206bc116832d02f20374605800110da2b140a6814b029212fc20f80af031e177c3988acd067614ac2298357189a0e0c01c8093170212ec37686f300f211bc263866514c623d4502810b0c2a28c40c48c6f11ee1f9c2b585270dc61ed43078307094a03b414b40798e6206bc0168075053e0a241198a0f017d01b65f086a8800700040bc886f000601b443684f900e601a400440738ad221da036c869000621bc000814d10f2053c039806d11761e1442a86bf09c202e42598439072d01ce000817910de000c0a6886910f2053c42a8721006e13843c987590f1501b6036800110d605640ad887701961b92036c06d10e221dc435886f000605e400084f910da107c0a58149015e03a40fd81ca80db21ac434886f00060c8443c806990ee00040ad815901961b92001c001000621dc440805f90ee0d442ee84830011005e55784a7015206aa001c869002e017c438853910ee21bc02f8009019623d443885a5171a27a43118aaf03522de457784150ee607fc53b843b055626bc500838f156e21e40bc83cd002e21a4000814f13f205144b884d30cc212dc3d8878d0b9a2e0403f846b05ee06444398bcd17aa000c211837514c6117c3f783f10afe217c1ce86e1086e10943468a1d0472065c03d405f90d2017c00b8539000205e4437887704ae0f442918357030e21cc033c32d0ffa00f40fe405f90ee21ac02f886f002e198443484d307ba21e40bc800104ae032c2e986c10126027c3bc81fb0ffa00f44e0405f90d621a4000817910de005c1ee805d90d621e441f814f10ee134c33084b70f62095c06585cd0a3e066436f86e70c662a6c34680930969005e4378179000221a4436814b0292017c43b8815002e21c400483d300ce317c5bc8aef13d2188c55781ff03ca26bc00b8b8d140206a420a85c910e216941c7887902f221a4437805f10ee002463e886d097e00040a4814b158a302c4fc805d12e2134c33281b704ce298c34e820702a623d41d38a0d12da31345c0807f0c2a0d9a033c87910e61a443cb88270e6e1c4c5078877055206d403483270a461174365835310c2024a00cc8790f2e1c4c41386910bee00dc26c874e802f00044368149029621dc40a8c7d00be27a43118aaf03522de4577841503fe07944d785c910f2302c437817910d227e44b884d3098e19941038a63140a013c02b8b8114621bb437982f7002e21cc5e580690c5e2f5447b8c5f089a001c626401795de27a43118aaf03fe07944d7886912e2017c43c84c713f2298c502804f16f22e04376805714620bdc0d484150b921bcc0d38ac50d3a21bc33284d3040e00044368149029621dc40a8c7d097e302c0bc8c5f07a2048c626801910ee01bc23786c1045a0cb4144841f002e1ff200cca7500322bbc4f48623155e07fc0f289af10d225c402f8879098e27e45318a05009e2de45c086ed00ae28c417b81a9082a1724379886f0cca134c1038c7d10da12fc5628c0b02f206dc23787b112da146c5eb838700f100665c780cd17ae00645e687970c5e1c4c4138691089a2aa44b6405f8c462abc0d48b7915de10540ff81e5135e172443684bf158a21ac53b843b156e2b341c18b810dda1bcc0008149029621a4437817910f2) (ReplayFast.packedGroup 6 0x95c0018001029e005443780170c5a0f4429140178006009c4358879000621a454a4015802e08b41968873051211e45f089e90c46005420c86bb05f62de443c886b15de10541e8886f10d2000c53a8c0b04ae2f3400084d318fa001c2918c4d00ce27e43d1846f12e2028433284c7026603dc53189af007e317c2e4878f06b1005e00a886b10de007c0014015802a21bc4348003004e21e441f83db1052095c4398001029e1de4360869f0e4a050402e8066802b000412b8873002a019c241401590d2000c000886d10de032c1ed802704ae27bc0578149029621e426984f7027a01d40508195037d000e43b80030a99003e01c819e800721bc00a8003001e13ac43840038006003c00a887110de21a4000814f02f2215427086b90f261994236846f0f5a05ec1518a1301e61cac1584003800621cc23c8be1179a005443885a5171a2de44f48623155e06a40ff800914ee10ec15587650ee6119c3bf8ab7001e21bc42a886909c21e4c0bc89f9028a25c423682a30e5623d40128a97011a232c63e801701fa0a0c531823500fe2f541578be905da2bbc1ba84230f960de400a800900d2034a00bc00317c2232c00488f510e216945c68b7913d2188c55781a903fe29dc21d82ab0eca1dcc233877f000221a44368ac5097e06b4577838314c6293c03f823f17ae24445f482ed03ba016a00ac00f02f200040a78877002a21bc12b86a510ee095c088835707a2148a00ac877001e21bc42a886909aa0054000814f02f2000c2ea8675069a21cc39e801710d20054007886f10aa00040a7817900060d3426a84690baa0d8c12b832d10e6199443d873d029a00dc210828909aa1e4c11683d1005609bc01182730e7e0254341868d0e0e1e1422c40178c8621b414488550f261354234836304ae0cb401b806b1072037c26f813f045a0f443f5886d0cd609cc0148271007624f409281db0ac20cc416e86d305bd005643b8869001e05e400a869110d600040a783db0196005c43788550222095c1ab84cd0ce216bc024886c802f05640ad83eb0449005643b886b000200541f581f8802b095c439800305120cb423c8be1179a2de43118aaf035207fc4358a7708760aac3b28ab7028a23d401285c908ce1dfc0168b8f14022a5c1ed8001008a0054561801718fa186c3bc8c4d045a00a403e8aef18be0922022c00310d2003c000886f0f2621b40a48090805b21dc4358001005a0fac0fc402d800621cc23c8be1179a2de44f48623155e06a40ff886b14ee10ec1558765156e05144348179001e1e4c43788f5004a1724233877f04ae11b4395897113f200b407e828714c608d42e98c7d00e22e046268a310dda317c0bf402d800621cc144802d10d900e64f4886913f225c434e401794ee08f4435401590d60f6c0a5819d0336005422980870acd003e43b800f08ae00ec2a6886f02f2000443484d30072199400b893d10e2095c1e880070a460d5c026835300ce02fc04980d910c200f41ec4017807200040a78869000615344378aef13d2188c55781ff002e003c438820d01b604cc4d789f912e2298c502804f16f206a420a85c9171e28045c086f30d0a2e5c2698179104e1a443cb832d07a2095c116802904e6115c01d80dd18162f844368ac502d205340a584bf0e0213ec176806f14ea03343a3804510da12fc562866510d2134c4b889f910e2095c116832d171e302c5f08aaf13d20e8c01180b506d603ea022cbcb0e6e1f2c05b885301f61f4453281c108ba0fbc243403980062bbc4f48623155e07fc2a6801710d2003c438820d01b604cc4d789f912e2298c502804f16f206a420a85c9171e28045c086f30d0a069c43784d3065a0f4412b822d005209cc22b803b181605e4000886b14ee295c0fd80cb11ea06ac38084fb05da00e4330893d003a2b0c10987470946032c348879704ae0f4406980450aba080a022c22d065a095c47b896d00fa04c422e830b0d9500e6435832d10da052c0a4841f015e02f41018945032601dc022401d8296066c05e401790d221bc269897113f2000c439847905122f340078871065a0f4412b822d0052115c01d8b8f0a9a27a43118aaf03522de4577841518162f840ff81790002317c00e84c70cca298c06d8a05034e31f40998471135e2e043c785c914021bcc5cb82ff119600e400d893d158603dc00b82ad00e6107201cc873181621b40b4814d112e059a00ec86910de134c00188730512003c22b803b10e20f44116832d0a9a05e4000886b14ee00b44368ac30cc224f407b801d02b20d4420b834500a2099200ecb79171e2bbc3118aaf03fe099c15589af1402000c55b8acd028a08a435e8b8103561c045e681a9082a17242338be10f1e0bfc6058c5f055a31f420e400f8002003c440805e801f2abc437800f0012000c2a68267156e2bbc43489e9008e131c5318a0511ea1e340bc8579189a31f462f801d0b4a188c0d48b79082a2e343b981ff055626bc500838f181600e4277879701f9011e62f800100ae31f400e85a513d2188c55781a916f22bbc20a800f171a1dcc0ff886f0012000c2a68267055626bc500838f10d225c44fc8c0b02f200e43cb844901fa08d42bc804680af220402f4047989a13ba01ccc7d10de00743308869054a16943118aaf03522de45778415001e2e343b981ff0012000c2a682670556))) (q (q (ReplayFast.packedGroup 6 0xb9a008cc5f000621bc013886b0016235404c887913d2188c20c86bb05f6001c438886914ea192c2d28b8d16f221d462680c111ee298c63e86c914de04cc3b2877315de2a544d78c0b14020e3c2778a6d0705002e43c800310d221bc013886b0002053c005825b10ee0044018887507760cfc1a583b48023001c43888770d6e096c43c800310d221bc013886b0c9626ec00d801107760cfc33280c6802321d4626801d189a21d4001886910de009c43582890c96001c438800103362a4400a886505d20044337401b90de096c43c800310d2009c4358a951376001c63e887718be2bbc605864b10da2a442c481b1077609d2008c4b111b5002e62f800710e216945c68623000621bc01384190d760bec5bc8aef082a1dcc43c886914ea2f840008877001621a4001886f10ee004400080210022000c434886f004e21ac003887101c2192c000814f00360cdc05084d30cca1fec2378305061224dc2c285890d6218d434b8c4d05b6007200dc879000621a4437802710d62a54008800110ee008c00d887710d2004400084d7007a007462683bb051621840d882610acd008e23a826104be159a010c87507760cfc01580250059002e4398bcb08ce00c443a8c4f0722008c43480010006001c438886f006221d41dd802710d6038432f800b0042134c01b4023843e26bc04682ff09a6000c43484a10f2e21e4437802710d62a546058be10c96033c63e8022806f000c4348873094221bc32580011522280c2c48102806321cc013886b029e0d0c38f871d0dfd00ae001886f004e21ac434864b000e21c4000814f066e134c3fd846f060a00aa016c879004e21ac54a847510ea0a2c1308566804b000401e887707760a2c43081b104c2159a00ec00710e216945c68623000621bc01384190d760bec5bc8aef082a1dcc53a821f135e28041c78ac510d621e463e8869152a0a2462f8c0b0f4202843328acd011e185c277401b800621bc013886b10f221dc4348a9500220004012886905120004008819b0cde0ba400d822b10ee135c01e8861002a31341dd81b104c20072012c47504c2007200ac00310de009c000814f10d6197c27280e3083e0a240cd80a50276001c43885a5171a27a4311800310de009c20c86bb05f62de457784150ee604cc4d78a01071e00040a7886b0cbe1394531861310f231f44348a950512317c6058a75054a023c53682c48023317c00388710b4a2e34311800310de009c20c86bb05f62de457784150ee621e4434886b152a302c0708be110da1df432f89af18fa28041c7801110f2000c437802710d621a463e800710e221dc62f8a9518162bbc3258001029e0cdc13a84d30ff611bc18283bb067e00aa008c02d17c2001c43885a5171a188c001886f004e106435d82fb16f22bbc20a87730efa26bc500838f08f21dfc43c886910d62a54144802518fa21dc62f8c0b062a0044434886f09a621a40128879000621bc013886b152a21b443b8289062a1e7432f864b0002053c2728a91002a16241dd800310d221bc003887100020a942f984610205004643a8c4f07760e441e38017011a00445e6402d979600c4005808d10ea313c01082ff072213bc1e386cd119623c4071402b86fe1be2012c00710e216945c68623000621bc01384190d760bec5bc8aef082a1dcc3be89af14020e3c43c886b10d221b463e887718be2a5460580e117c2192c000814f09ae2a442c28025005621e4001886910de009c4358a950002053c436865f09ae1394531800710e216945c6862308321aec17d8b7915de10543b9877d135e28041c78c7d18be302c0168be1000e21c42d28b8d0c46000c437802708321aec17d8b7915de10543b9877d135e28041c784790efe21a4144800109ae00f443b8037102a012c00a8391077621bc001802710d621a4325886d09ae2a442c48001029e197c2728a6316f2001c5c68aef0832188c35d877d135e280443c8c5f152a2f843d086cd170201fc380862101fd00de4378003004e21ac434864b10da2a442c488790002053c33a884f041e197c272800710e216945c6862308321aec17d8b7915de10543b9877d135e28041c78c7d10ee317c54a8c0b0362281c1de83bb0d5631340ec85fb01c6150429f86cd028d00b643a8c4f072213bc00f86cc805721cc5e580310f2e1284416825d12f2044c36c897e804b21bc001802710d621a4325886d09ae2a442c4887918fa317c54a8c0b15de001c180863704e9005643c800310d221bc013886b152a001c5778c7d18be302c13a4007800e01cc0004007802a21dc12b8006802b005401288790e26000c416886f07c621a432584a10f2e00040a788750d22006402a8849093e134c42987670ed20ca406781d102820c7c3e087eb12910096012887704ae1a92012c8770e6200b443c802b004a000401e801510ea1a44001882d10ee095c196886f004e21ac1f188690c961e5c0a783d1083e148c05087fb06ae07f40728585012602b42f1402d805621dc12b886f10da001c00a800310f220b443b802710d60f8c434864b10ea0094249803109ae25e4548884901ca0bac23e8333139100ae001886910de009c4358a950bba21e2012c00310d221d418788768047143c1f04015802a21da00fc9e90c7221a450286ea802b177400a401797c211e4465401584ae00540038874802b) (ReplayFast.packedGroup 6 0xc43c886900b10036000812710d5002e434887910de192c2ed800110ee0934003886b07a6132a003c87710d200043fd8589002100164388245045a0cb444b80290445000e43b8001000a21a443c83c110de002c001886d00020f041e8824704320eac1aa835301b2001a005c24d0019001e116832d0ad9000e437800b000a21e443485e50bd6000c54a871710aa05e43eb815e800721e4002886918fa21bc2f289e90c46131c53186390d76007c09982fb15de26bc1488a0500020f044b889f900262f2c62f8c0b049a06c41d2858901b203443288a75076a2abc0048007045a1f54196821907b21a8462683531382119c2b68033158626a40078c6d1706000a009c00510f20004434801310ea05e41dc833f10de192c2698665049a031a009c0010026005c43c8005001621a4263886f00022154126801510da00644c8841f000209341e0866510d2134c105822d07a20cb413782d700c60194341805310c2072c2a1802f04ee041c053806080330e940044017849a005c4228000802f0e94004401590de134c43c85eb0bca020a009c00510f20004434886f0cc616241268011878206c2005c00510f20004434886f001621dc12683c1001b0e940d880090b12198a005c00b000221cc43688771322091c1e8820b045a0cb42b6800d08b5002e002886910f20004439886f095221dc12384d3118a0f040d84007955e21a44b889f913d209b2002c86b000221dc1e984ca80071bb42858be105fe0f1c0c488cb0f1223c417880b1027608c2000c0010022053443b886f000600140098869000e002c01a88788027004c002886f0006001c4388869001621e443a81b5080a0aa2002c8690016000c4358017000a0804435400590f2002c434800310de192c00388710002053c43a8015179a0f8c2248005003100560008011002a098412f8566802f0f0c1008874802b001c43885a5171a2de44f4862310d629dc21d86bb05f621a4000800310de002c008887910ea23d40a28a6f02661d943b98467080a25c44fc80cb1052004c2ac88f7189a31f41e98c5f0642302c27b80930ace2bbc0e989af128e0234097851b14c60e32009c011000205340098869001621bc003887910ee000c01a801310ea21a40038871001621bc0878002802721e4435857910ee032c1e9801304b6024c360801a802721ac43b80cb07a60044000801706a6004c04982610acd004e003886b10d20004001887110de002c0088879002600542bc88750c9600140bb81750142134c18286ab096a1e7413e401b800621d4414800b10de001c438886909a610140d2855503d6062c363829a802f0004008886b10ee120c130825f0acd0056435857910ea21dc3f7801506ae142422f83cd0576101409786310175005643588770906098412f8566802721e4001886b001615e443a882910ee0044000814f07421b04130825f0acd0046434800710e2002c436853910d2002c43b800300220f0c43a820110d5004643b886d10d2001c438800b0a7200441a88013051a105c0fb40138002004443583eb1102120a008c86d001621a40018001029e21e4008887307861e5c28c887510ee1ba41ab83bb02ee05cc1b4401190d221b40038871001614e443b800710e216945c68b79000621b4309862315860bf44358a7708761aec3be87650ee6004453186c911ea29bc0808a01071e2bbc3668017040221a4005886f10da31f426e84d9000e01fc5bc8b8105ee039c43888790642302c43a8c4d00262f345ea811d18be00541e3401790d608045bc8007171a188c4358a7708761aec3be80030022298c36488f514de04045008aef0d9a01fc5c082f710de002c4368879107e03bc5e68bd510e216943098ac305fa1d943b9838f10d20c846058c7d10ea313400a8c5f0a350056436800b10de001c438800310d20284084896c802321dc4358011040221d2008c869000621bc43c800710e221b400584d3079a16e442f825080170004005814d000621a45bc8001000e21bc0058623004e10640088099019221c42d286bb05f606843b285c9171a28041c7886d03c605940a7886b0cbe229c03f868517021c0400b88750036108400a8877068e0ffc1fa401b8842009c435801b029e200443b877702aa021404b401b808221da00bc86d0d5a21cc5e68bd5055e0bb447b8c5f0f7a21b43568873051a23dc0a7802710d6197c453842117c2192c00b8c0b055a2a1463a801b029e20044dd86748037110c1ae828e802f009c435887706a22a5406b4011801621a40008003002200542a68876802b21cc3cb83e707d60c7402188751276026c1b483bb10ed00460058011051a105c43b835103ed00460088001029a002a008c00b082e21a4001800710e221bc013886b10ee00040a7864b10da0fac26987fb07da0c142c4880d038e0ec443a87770dfd002e005887910de001c43888690006009c43580e10002053c00a88690006001c438886f004e21ac43c887700222a5414585a5171a188c20c86bb05f62de457784150ee60cfc1dd8c0b00160e4423c8c5f11aa29d45f0864b0002053c26986650ff6131c23780c70b1231f431a8a630252098409c86c9043629bc5e6813308ce26bc3bf808d002e1074156807f0ace1b3200ac8730f2e20b40bb8173002a21d443b83bb067e0da410b893b0e6e1c7437f4015836a)) (q (ReplayFast.packedGroup 3 0xe944354003801600044378879000a000c43b824d074a12a40044003801621a443c800310e61c4c0bc882710de134c3328207000a000443b824d109e214c48a83a50782001c00482190c8e1f541ab80f90d2222ac4ad87eb05f10016005800506ae000443b824d07820b0410c8008800b000c002800b02f221a443c8873104e1c4c33e86910f2e0fda002c87700160004002800907a6132a002c00d001e002c43c886f10da199443484d307a20044009814f0bde17b431e81e90a92002c0bc886f000621e4000886905520012009c01110de003443484d309e90046437800d00020f0412685890361003e005817910de) (ReplayFast.packedGroup 1 0x2153443b4001800621dc00083b3000a000443b8003076621ac12683c106a221a443788630cc500161e580088007000443b824d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44000002000000000008000000004000080088000000420200050000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44000002000000000008000000004000080088000000420200050000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000002000000000008000000004000080088000000420200050000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [28, 30, 45, 53, 58, 87, 91, 103, 122, 159, 205, 230, 234] 0x44000002000000000008000000004000080088000000420200050000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 14 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j12.mp hpred)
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
