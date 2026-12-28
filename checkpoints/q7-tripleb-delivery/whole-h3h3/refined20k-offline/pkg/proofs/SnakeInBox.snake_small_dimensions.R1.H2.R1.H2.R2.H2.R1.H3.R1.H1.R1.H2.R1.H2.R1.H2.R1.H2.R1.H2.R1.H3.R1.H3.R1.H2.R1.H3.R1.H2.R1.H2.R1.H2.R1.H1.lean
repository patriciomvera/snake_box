import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xc05792f0)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x13c8c8)) (leaf 0x1ea3746a895))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xf7de825a)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x15d6b3564)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x12681c)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x144681286)) (leaf 0x1d239462865))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x10fe18268)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1548f8)) (leaf 0xde1ac1782b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xcf597242)) (leaf 0x19e27c4888f)) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1386694d0)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1035ff3fc)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1696cb29a)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x129822)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x14ee9628c)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11be3026e)) (leaf 0x1a233c66891)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1be36c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 4 5 (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 20 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 49 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 42 3 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 27 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 8 7 (by decide))⟩,(up h 71 [72, 79, 103] (by decide))⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 23 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 52 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 45 3 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xc758730c)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x13365f4bc)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xfe5f525e)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1626bd296)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xe35bf24e)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x14968b288)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x114e22442)) (leaf 0x1da3446684d)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x18ff1862e)) (leaf 0x2023e440879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x124818)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xa212422809) (leaf 0x13de744e6)) (leaf 0x1fe37c6789f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x10a60d264)) (leaf 0x17a2b44e83d)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x173ee02a0)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x12b8a6)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1566a5290)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x13a844)) (leaf 0x1b635469853)) (.fork (leaf 0xee1cc33857) (leaf 0x11b806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 6 5 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 22 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 50 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 14 5 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 43 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(prev h 28 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 40 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 25 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 47 4 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xc3d802fe)) (leaf 0x14624c41803)) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x12f65727a)) (leaf 0x1ee35c4b857))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xfb5ef3dc)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x14b8e6)) (leaf 0x2023e47b8f5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xe05b9370)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x146685508)) (leaf 0x1ee3a4738c7))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x13583a)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x15687c)) (leaf 0xee19c2b847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x123816)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xce15c27847) (leaf 0x13b66f280)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x106e06262)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x14f8ee)) (leaf 0x15222414809)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x12a8a4)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x15269d28e)) (leaf 0x1de39c6786f))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x11fe38270)) (leaf 0x1a233c48851)) (.fork (leaf 0x1ea1d439835) (leaf 0xb355f2bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 5 5 (by decide))⟩,(up h 65 [73, 81, 1] (by decide))⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 36 3 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(prev h 21 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 124 [123, 122, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 13 6 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 42 7 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [35, 43, 51, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 24 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 46 3 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 31 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xcb58f240)) (leaf 0x15a2744888d)) (.fork (.fork (leaf 0x9611421803) (leaf 0x13666527e)) (leaf 0x3e86f0dc1b63484d05a))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x130830)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1656c3584)) (leaf 0x72064)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xe65c5250)) (leaf 0x1be2fc4f81f)) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x14c69128a)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x117e2826c)) (leaf 0x1be33c6588f)) (.fork (.fork (leaf 0xee1cc31853) (leaf 0x63e)) (leaf 0x17a2ec568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xdb5af24a)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x14167b4f4)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x10d613266)) (leaf 0x1c632c61883)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1528f4)) (leaf 0x14227c1081f)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xf3de0258)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x159eac556)) (leaf 0x1fa3d4798d5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x13b846)) (leaf 0x1e636c69893)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 7 6 (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 38 3 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(inc h 15 4 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 44 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 29 5 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(finish h)⟩,(cycle h [85, 86, 93, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 12 3 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 41 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 26 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 19 3 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 48 4 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x11e88c)) (leaf 0x20220438861)) (.fork (.fork (leaf 0x820f41681d) (leaf 0x12d653278)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x12e82c)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x15e6b5568)) (leaf 0x1fe3dc798e7)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xdf5b736c)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x19e14427847) (leaf 0x145683504)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x11161b268)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1558fa)) (leaf 0x17e2ec1f83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xd159b244)) (leaf 0x10d18f)) (.fork (.fork (leaf 0xae13c24847) (leaf 0x13a66d280)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x105603262)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x16bed029c)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xea5cd252)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x15069928c)) (leaf 0x1da3946686d))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11de34270)) (leaf 0x1c234467891)) (.fork (leaf 0xfa1d439865) (leaf 0xb155b2b4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 64 [56, 48, 128] (by decide))⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 35 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 49 6 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 13 4 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 42 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 27 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [29, 31, 93, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 9 4 (by decide))⟩,(bitC h 6 1 0 (by decide))⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 39 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 24 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 53 5 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 16 5 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 45 6 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x120890)) (leaf 0x3285509a11c2304580a)) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1346614c0)) (leaf 0x1be3746d8cb))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xff5f73ec)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1646c1580)) (leaf 0x4f01e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xe45c1380)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x14585a)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1368bc)) (leaf 0x1a233c6584f)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x2b9)) (leaf 0x1be33c4f88f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xd8daa248)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0xd214424809) (leaf 0x13f6774ec)) (leaf 0x202384688a1))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1338b6)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x176ee65ca)) (leaf 0xee15c1b817)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xf1ddc256)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x149862)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x125643484)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xee19c2b837) (leaf 0xb956b236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 69 [70, 71, 77, 85, 101, 5] (by decide))⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 37 6 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 22 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 51 4 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 14 7 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(start h 4 (by decide))⟩,(cycle h [71, 79, 103, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 11 5 (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 40 7 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 18 6 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 48 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 33 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x11f88e)) (leaf 0x15224444809)) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x13165b27a)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xfcdf225c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1616bb296)) (leaf 0x2023fc7b8bf)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x12789e)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xc214426849) (leaf 0x148689288)) (leaf 0x1ce38c63867))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x113e2043e)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x15787e)) (leaf 0x20238440861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xd55a3246)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x141852)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x10960b264)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0x150870)) (leaf 0x13a2340e80d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xee5d5254)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x1546a128e)) (leaf 0x1ee3cc69873))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x121e3c272)) (leaf 0x1ae35469893)) (.fork (leaf 0xf21dc39857) (leaf 0xb5563234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 68 [72, 84, 4] (by decide))⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 21 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 50 5 (by decide))⟩,(up h 127 [128, 123, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 43 4 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(prev h 28 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 10 5 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 25 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 17 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 46 7 (by decide))⟩,(up h 121 [123, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0xcd593242)) (leaf 0x19a2744680d)) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1376674cc)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1025fd3f8)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1686c929a)) (leaf 0x2102202402803004)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xe75c7250)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x14d69328a)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1378be)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1ba36c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xdc5b1360)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xda14426845) (leaf 0x14267d4f8)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x10e615266)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1538f6)) (leaf 0x7e0dc17827)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xf5de4258)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xd619431823) (leaf 0x14a864)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x12964b276)) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 8 3 (by decide))⟩,(up h 70 [78, 102, 6] (by decide))⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 23 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 52 5 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 15 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 44 7 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 12 5 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 41 6 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 26 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 19 7 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 34 5 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xc157b2f4)) (leaf 0x2022043e871)) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x12c651278)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xf8dea25a)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x15deb4566)) (leaf 0x1f23dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xdedb624c)) (leaf 0x32c3585b09812e24843016)) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x144e82502)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x110619430)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x181efc2a8)) (leaf 0x1622b41882d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x122894)) (leaf 0x19e27c4780f)) (.fork (.fork (leaf 0x103145) (leaf 0x1408d0)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x103e003fe)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x14e86c)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xe95cb252)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x14f69752c)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x138840)) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21d439865) (leaf 0x1ee3cc738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 4 7 (by decide))⟩,(up h 64 [62, 56, 128] (by decide))⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 35 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 20 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 49 5 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 13 3 (by decide))⟩,(low h 75 [76, 73, 67, 91, 107, 11] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 42 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 27 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 71 [79, 103, 7] (by decide))⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 39 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 23 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(inc h 16 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 45 4 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xc8589310)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x133e604be)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xfedf63ea)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x14c868)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xe3dc037e)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x149e8c288)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x115623444)) (leaf 0x1a233c658c7)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x2b5)) (leaf 0x2023fc4087f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xd7da8248)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0xd212422809) (leaf 0x13ee76282)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x10ae0e264)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x1518f2)) (leaf 0xbe15c0f817)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xf0dda256)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1576a7290)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x124e42274)) (leaf 0x1e635469893)) (.fork (leaf 0xee1cc2b837) (leaf 0xb8569236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 6 7 (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 22 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 51 0 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 14 6 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 43 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(prev h 28 7 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(start h 2 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 11 3 (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 40 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 25 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 18 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 47 6 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 33 3 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xc4d82302)) (leaf 0x18628c41803)) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x13065927a)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xfbdf03de)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xea19431845) (leaf 0x160eba296)) (leaf 0x2023f46e8bd)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xe0dba372)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1448d8)) (leaf 0x1ee3a473867))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x11361f26a)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1887092ac)) (leaf 0x1a233c2884f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xd45a1246)) (leaf 0x14224446889)) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x13be70280)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1328b4)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x16fed829e)) (leaf 0x7a0b40e80d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xed5d3254)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x15369f28e)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1398c2)) (leaf 0x1ae354698c3)) (.fork (leaf 0xfa1d432835) (leaf 0xb4561234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 5 7 (by decide))⟩,(up h 65 [81, 97, 1] (by decide))⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 21 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 50 4 (by decide))⟩,(up h 126 [128, 110, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 13 7 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 28 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 10 3 (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 17 4 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 46 5 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x121812)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0xc611421803) (leaf 0x136e664ca)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x101dfc260)) (leaf 0x17e2f45d8b3)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x165ec4586)) (leaf 0x7506a)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xe6dc6250)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x14ce9228a)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x118e2a26c)) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61ec39863) (leaf 0x1de39c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xdbdb035e)) (leaf 0x1aa25449815)) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x141e7c4f6)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x10de14266)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x17aeee2a4)) (leaf 0x15a29416825)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xf4de2258)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x15aeae292)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x128649276)) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfa1ec3583b) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 38 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 23 3 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 52 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 15 5 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 44 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 29 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 12 4 (by decide))⟩,(up h 74 [73, 106, 10] (by decide))⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(prev h 41 5 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 26 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 19 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 34 3 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xc357f23c)) (leaf 0x14622c41803)) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x13d84a)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xfadee25c)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x15eeb656a)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xdfdb836e)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x145e84506)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x111e1c268)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1857032aa)) (leaf 0xda19426845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0xd259d338)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xae13c23843) (leaf 0x13ae6e280)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x105e04406)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x16ced229c)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xeb5cf252)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x14785e)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x11ee36270)) (leaf 0x1e234467891)) (.fork (leaf 0xea1cc32835) (leaf 0xb255d2b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 5 4 (by decide))⟩,(up h 65 [69, 81, 1] (by decide))⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 21 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 49 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 13 5 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 42 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 27 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(prev h 9 6 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 39 5 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(prev h 24 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 16 7 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xca58d240)) (leaf 0x19a2744688b)) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x134e624c2)) (leaf 0x3e86e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xffdf83ee)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x164ec2582)) (leaf 0x5702e)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1288a0)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x14be9028a)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x11762726c)) (leaf 0x19e32c6388f)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x2bd)) (leaf 0x1ba3544e895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xd9dac248)) (leaf 0x1aa2644a893)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x140e7a284)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x10ce12266)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1776e75cc)) (leaf 0x7a0ec0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x12c828)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1596ab292)) (leaf 0x1f23d4798e5))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x126645274)) (leaf 0x1e635c69893)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xba56d236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 7 4 (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 37 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 22 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 44 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 29 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(start h 6 (by decide))⟩,(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 11 7 (by decide))⟩,(up h 74 [73, 76, 106] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 41 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 26 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 48 3 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 33 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xc6d8623e)) (leaf 0x15226444809)) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x132e5e27c)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x12f82e)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x161ebc296)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xe2dbe24e)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x148e8a288)) (leaf 0x1ee3bc73867))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x114621440)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x18bf102ae)) (leaf 0xf61cc35863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xd5da4346)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0xb212423809) (leaf 0x13d673282)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x109e0c264)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x172ede2a0)) (leaf 0x7e0bc0f80f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xeedd63aa)) (leaf 0x10e1a1)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1488e0)) (leaf 0x1e638c59873))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x122e3e272)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21dc2b837) (leaf 0xb6565234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 6 4 (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 50 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 14 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 43 5 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 28 5 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [49, 53, 57, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(prev h 10 6 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 40 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 25 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(prev h 17 7 (by decide))⟩,(bitC h 15 1 0 (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0xce595242)) (leaf 0x10e18d)) (.fork (.fork (leaf 0xca13422843) (leaf 0x137e684ce)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x102dfe3fa)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x168eca29a)) (leaf 0x2402803004003004)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xe7dc8250)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x14685c)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11ae2e26e)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1ba36c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xdcdb2362)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x142e7e4fa)) (leaf 0x1da3a4728c5))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x134838)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x17e6f52a6)) (leaf 0x620bc1682b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x12d8aa)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe619431843) (leaf 0x15ceb2294)) (leaf 0x1f23d4728d5))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x12a64d276)) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x104a07) (leaf 0xbf57723a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 8 5 (by decide))⟩,(bitC h 5 1 0 (by decide))⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 23 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 52 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 15 7 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 30 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 12 6 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 41 7 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 49 3 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 34 7 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xc0d7a2f2)) (leaf 0x2022043f871)) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x12be50278)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xf85e925a)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x15deb4294)) (leaf 0x1f23dc798e7)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x12689c)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x144e82286)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x110619268)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1816fb2a8)) (leaf 0xf61ac1d82b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x122814)) (leaf 0x19e27c4788b)) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x140850)) (leaf 0x1ba36c6a85d))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x103e00260)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1696cb594)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1298a2)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x14f69728c)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x11c63126e)) (leaf 0x1a233c66851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1d239c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 4 6 (by decide))⟩,(up h 64 [63, 56, 128] (by decide))⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 35 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 20 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [124, 121, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 42 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 27 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [21, 29, 53, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 71 [69, 79, 103] (by decide))⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 23 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 52 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 45 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xc7d8830e)) (leaf 0x11e23445883)) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x133e6027c)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xfedf625e)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1626bd578)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xe35bf37c)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xe214426811) (leaf 0x14968b514)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x11562326a)) (leaf 0x3b06e0d019a3286208c)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x2b3)) (leaf 0x2023f44087d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x124898)) (leaf 0x16625449883)) (.fork (.fork (leaf 0xb212422809) (leaf 0x13e675282)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x10a60d418)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x151872)) (leaf 0x7e0dc0f817)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xf05d9256)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x156ea6290)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x13a8c4)) (leaf 0x1e6354698c3)) (.fork (leaf 0xee1cc33837) (leaf 0xb7d68236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 6 6 (by decide))⟩,(up h 69 [70, 71, 65] (by decide))⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 22 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 50 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 14 5 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 43 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 28 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(start h 1 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 73 [74, 65, 89] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 40 5 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 25 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 18 3 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 47 5 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xc4581300)) (leaf 0x18624c41803)) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12fe5827a)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xfbdf025c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xd219431845) (leaf 0x1606b9296)) (leaf 0x10ea1b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xe0dba24c)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x144858)) (leaf 0x1ee3a4738a7))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1358ba)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1568fc)) (leaf 0xda1ac2684b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x123896)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x13b66f4dc)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x107607262)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x16f6d729e)) (leaf 0x19222424809)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xecdd2254)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x152e9e28e)) (leaf 0x2023c4778d1))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x139842)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d432835) (leaf 0x11a804))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 5 6 (by decide))⟩,(up h 65 [73, 97, 1] (by decide))⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 36 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 21 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 50 3 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 13 7 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [37, 38, 53, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 24 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 17 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 46 4 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xcbd9031e)) (leaf 0x19a2b44888d)) (.fork (.fork (leaf 0xa611421803) (leaf 0x136e6627e)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1308b0)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x165ec4298)) (leaf 0x73066)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xe65c5388)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xb215c23817) (leaf 0x14c691520)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x11862926c)) (leaf 0x1de33c6584f)) (.fork (leaf 0x1e61dc39863) (leaf 0x1ea3946a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xdbdb024a)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0xd613c25843) (leaf 0x141e7c284)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x10d613424)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x17a6ed2a4)) (leaf 0x7a0d416825)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xf45e1258)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xce19431823) (leaf 0x15a6ad292)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x13b8c6)) (leaf 0x1b2354698c5)) (.fork (leaf 0xfa1ec3986b) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 7 7 (by decide))⟩,(up h 70 [72, 86, 102] (by decide))⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 38 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(prev h 15 4 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 44 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 29 6 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 12 4 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 41 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 26 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 19 4 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xc2d7e23c)) (leaf 0x12622c41803)) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12de54278)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x12e8ac)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x15eeb6294)) (leaf 0x1fe3dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xdfdb824c)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x145e84286)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x11161b434)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x184f022aa)) (leaf 0x20230440841))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xd1d9c244)) (leaf 0x11518f)) (.fork (.fork (leaf 0xce15c24847) (leaf 0x13a66d4d8)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x105e04262)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x16c6d129c)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xeadce252)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x150e9a28c)) (leaf 0x1da3945686d))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x11e635270)) (leaf 0x1c234467851)) (.fork (leaf 0xfa1d439835) (leaf 0xb1d5c2b6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 5 3 (by decide))⟩,(up h 65 [69, 73, 1] (by decide))⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 35 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 49 7 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 13 5 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 42 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 27 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 9 5 (by decide))⟩,(bitC h 6 1 4 (by decide))⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 39 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 24 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 16 6 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 45 7 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xc9d8c240)) (leaf 0x15a2744688b)) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x134e6227c)) (leaf 0x3e86f0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xffdf825e)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x164ec2298)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x128820)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x14b68f28a)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x116e2626c)) (leaf 0x1be3446788f)) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x2bb)) (leaf 0x17a2d44e895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xd95ab248)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x142854)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x10c611266)) (leaf 0x1161bf)) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x1776e72a2)) (leaf 0x4207c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xf25dd256)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1498e2)) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x125e44274)) (leaf 0x1b635c69893)) (.fork (leaf 0x1ee1dc33837) (leaf 0xb9d6c236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 7 3 (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 37 7 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 22 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 44 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 29 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(start h 5 (by decide))⟩,(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 11 6 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 26 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 18 7 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 48 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 33 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xc658523e)) (leaf 0x19224444809)) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x13e8cc)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xfcdf23e2)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xd219422825) (leaf 0x1616bb574)) (leaf 0x2023fc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xe25bd24e)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xe214426849) (leaf 0x148689510)) (leaf 0x1ee3bc738a7))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x11462126a)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1578fe)) (leaf 0xda1ac32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0xd5da4246)) (leaf 0x16228448889)) (.fork (.fork (leaf 0xa212423809) (leaf 0x1418d2)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x10960b414)) (leaf 0x17a2ec5683d)) (.fork (.fork (leaf 0x104169) (leaf 0x1508f0)) (leaf 0xda1341680d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xee5d53a8)) (leaf 0x340380600a113826048020)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x148860)) (leaf 0x1ee3cc59873))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x12263d272)) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xb5d64234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 6 3 (by decide))⟩,(up h 68 [72, 100, 4] (by decide))⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 21 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 50 5 (by decide))⟩,(up h 127 [128, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 14 3 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 43 4 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(inc h 28 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 10 6 (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 25 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩,⟨⟨(bitC h 51 0 1 (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 17 6 (by decide))⟩,(low h 80 [78, 76, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xcdd94242)) (leaf 0x3183305609011a2284200c)) (.fork (.fork (leaf 0xca12422843) (leaf 0x137e6827e)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x102dfe260)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1686c9590)) (leaf 0x610a212422843084)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xe75c738c)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x14d693524)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11a62d26e)) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1be36c678cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xdcdb224a)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xa21342280d) (leaf 0x142e7e284)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x10e615428)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x17def42a6)) (leaf 0xde19c17827)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x12d82a)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x14a8e4)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x129e4c276)) (leaf 0x1ba3646a895)) (.fork (leaf 0xf61cc3583b) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 8 4 (by decide))⟩,(low h 70 [69, 72, 66, 86, 102, 6] (by decide))⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 23 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 52 5 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 15 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 44 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 30 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 12 6 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 41 7 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 26 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 34 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x11e80c)) (leaf 0x2022043c871)) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x12ce52278)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xf95eb25a)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x15e6b5294)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xdf5b724c)) (leaf 0x10d197)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x145683286)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x110e1a268)) (leaf 0x19e31c61847)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x15587a)) (leaf 0x1722d41c835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xd0d9a244)) (leaf 0x31c2b84f09011e2284300e)) (.fork (.fork (leaf 0xae12423843) (leaf 0x139e6c280)) (leaf 0x1fa3746d89d))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x131832)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x14e8ec)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xe9dcc252)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x14fe9828c)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1388c0)) (leaf 0x1a233c64851)) (.fork (leaf 0xf21d439835) (leaf 0xb0d5a2b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 5 0 (by decide))⟩,(up h 64 [60, 56, 128] (by decide))⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 35 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 20 7 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 49 6 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 10 1 0 (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 42 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 27 5 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [26, 28, 90, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 9 3 (by decide))⟩,(low h 71 [72, 69, 67, 79, 87, 7] (by decide))⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 39 3 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 16 4 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 45 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x120810)) (leaf 0x19623c45883)) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x13466127c)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xff5f725e)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x14c8e8)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xe45c124e)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x149e8c516)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x13683c)) (leaf 0x1a233c6588f)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x2b7)) (leaf 0x17a2b44e88d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xd85a9248)) (leaf 0x16625c49883)) (.fork (.fork (leaf 0xb214424809) (leaf 0x13f677282)) (leaf 0x2023846e8d1))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x10ae0e41a)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x176ee62a2)) (leaf 0x13e25c0f817)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xf15db256)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x157ea8290)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x125643274)) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xb8d6a236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 69 [71, 65, 101] (by decide))⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 37 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 22 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 14 7 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 43 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(start h 3 (by decide))⟩,(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 11 4 (by decide))⟩,(up h 73 [75, 65, 89] (by decide))⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 40 7 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(prev h 25 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 18 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 47 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 33 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x11f80e)) (leaf 0x13224444809)) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x130e5a27a)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xfc5f13e0)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x160eba572)) (leaf 0x3f47d0f41d83705e07c)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x12781e)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x147e88288)) (leaf 0x1de39c71867))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x113e2026a)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x188f0a2ac)) (leaf 0xee1cc2b853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xd4da2246)) (leaf 0x16224446889)) (.fork (.fork (leaf 0x104147) (leaf 0x13be704de)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x108e0a264)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1706d929e)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xeddd4254)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x153ea028e)) (leaf 0x1ea3cc59873))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x12163b272)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ea1d432835) (leaf 0xb4d62234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 68 [72, 76, 4] (by decide))⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 21 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 50 4 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 43 3 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(inc h 28 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [41, 43, 57, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 10 4 (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 25 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 17 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 46 6 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x121892)) (leaf 0x15a2744680d)) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x13766727e)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1025fd260)) (leaf 0x17e2f45d83b)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x14d8ea)) (leaf 0x79072)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xe6dc638a)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x14ce92522)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x13783e)) (leaf 0x1be33c6388f)) (.fork (leaf 0x1e61ec39853) (leaf 0x1ee39c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xdc5b124a)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x14267d284)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x10de14426)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x153876)) (leaf 0xea1941a825)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xf55e3258)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xd619431843) (leaf 0x15b6af292)) (leaf 0x1ea3cc72875))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x128e4a276)) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfe1ec3986b) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 38 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 23 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 15 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 44 6 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 12 5 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 41 6 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 26 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [18, 26, 50, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(inc h 19 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 34 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xc357f2fc)) (leaf 0x18622c41803)) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x13d8ca)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xfb5ef25c)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x14b866)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xe05b924c)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x146685286)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x111e1c436)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x185703604)) (leaf 0xbe15c27847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xd2d9e33a)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xce15c23843) (leaf 0x13ae6e4da)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x106605262)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x14f86e)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x12a824)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1478de)) (leaf 0x1fe3bc738cf))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x11f637270)) (leaf 0x1e234467851)) (.fork (leaf 0x1ea1d439865) (leaf 0xb2d5e2ba))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 5 4 (by decide))⟩,(up h 65 [69, 97, 1] (by decide))⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 21 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 13 6 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 42 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 27 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [35, 39, 43, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 9 7 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 24 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 31 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xcad8e240)) (leaf 0x19a2b44688b)) (.fork (.fork (leaf 0x8e11421803) (leaf 0x13f84e)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1005f93f0)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1656c3298)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0xe5dc4250)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x14be9051e)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11762744c)) (leaf 0x19e32c6384f)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x2bf)) (leaf 0x1da394568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x12589a)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xd613425843) (leaf 0x14167b284)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x10ce12422)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x152874)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x12c8a8)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x159eac292)) (leaf 0x1f23d4798d5))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x126e46274)) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 7 5 (by decide))⟩,(up h 70 [69, 86, 102] (by decide))⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 22 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(inc h 15 3 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 44 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 29 4 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(start h 7 (by decide))⟩,(cycle h [82, 86, 114, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 41 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(prev h 26 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [121, 124, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 33 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xc758723e)) (leaf 0x19226444809)) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13365f27c)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x12f8ae)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x161ebc576)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xe2dbe37a)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xc214426811) (leaf 0x148e8a512)) (leaf 0x1ee39c63867))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x114e2226a)) (leaf 0x1b633c6584b)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x18c7112ae)) (leaf 0x2023c440871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xd65a5348)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0xd212423809) (leaf 0x13de74282)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x109e0c416)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x1736df2a0)) (leaf 0x7a0d40e815)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x12b826)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x155ea4290)) (leaf 0x1e634c59873))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x12363f272)) (leaf 0x1b635469893)) (.fork (leaf 0xfe1dc39857) (leaf 0xb6d66234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 6 5 (by decide))⟩,(up h 68 [76, 100, 4] (by decide))⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 50 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 14 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 43 5 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 28 6 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 10 7 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 40 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 25 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 47 3 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xced96242)) (leaf 0x19e2444788b)) (.fork (.fork (leaf 0xca13424845) (leaf 0x13866927e)) (leaf 0x1fa3746d8d5))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1035ff260)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x168eca592)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xe7dc838e)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1468dc)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11b62f26e)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1ea3cc6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xdd5b324a)) (leaf 0x13e2644b893)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1438d6)) (leaf 0x1da3a472865))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1348b8)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x154878)) (leaf 0xda1ac1682b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xf75e725a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe619431823) (leaf 0x15d6b3294)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x13c848)) (leaf 0x1ba35462895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xbfd782ee))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 8 6 (by decide))⟩,(up h 71 [72, 69, 103] (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 23 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 52 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 15 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 30 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 12 7 (by decide))⟩,(up h 75 [76, 73, 79] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [21, 22, 53, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 20 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 49 4 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x125a6b8c2ef06e935be396811f072a33ca6a8c2711aa135b608f83329ad71cdc2958d698df21b8a6b3c113037d35960b9872c9ac7333436787090e3935862de87b50b7d357e33c867b1959357638687369ab7126c3934d5986020f8c1dc4d558c2e35526abc63f0c721d0a6aac61b1961354e24f87269aa309bc6554d4f86021ccc17a83110e621c046a24d4d819e03446574d4b87ca01fc0da4d498f0e14ca6a3c3e5077135162bc86b10d0d350e2ea85d9195935061dc8d3f85560aa46554c9b8c0a326c3044cfd8ba633f269ec28f052a32ba69dcba1176133d667a89de9a7333d44ee4d3799ea276a69accf513b134ce67a89d699db33b447c4d3199da23da697cced11e934b667688f29a5733b44784cdb99b623aa694ccdb11d1349e66d88e69a4b336c4724d2399b6238a66fccdf1199348666f88ca9a3f337c4644d1d99be231a68dccdf1189346667788bc99bb33744354d1799ba21a268accdd10cd344e66e886499d333a44254ce399c620ea688cce310713396672882c99b333944154cd5903a335466c880e9a1f33544054d0d8e4a1212685c725088d3426390843a9a0f1c8c12a4d058e3e090a681c2410afa1cc2680c62d0f7618c267fc5e919fb194c3154cfb996a11cc2ef846a99f3031c3944cf793e2162c4f94cf593a632e44ea4cf382e21cb25e6c72901862f340644ccf84fe2f5c1434cd1908611f44224cdf918232dc4614cdb91be238466bc1210e59334e467877511a1338647d88fd19cf052c3964ced91da32fc4774cf1915a22ac440876f110533be4378cef19d633744538cf110b621ac43d8cef19ba33a44538cf11152223c4488881110621dc4348ced10b133c644c889710a21d9c4294cef99de33c466e886d19d6217c673884f19c621046708cd319ae336c66f8cd1199e2ebc5d687d0999f333c3ef4cd199a21fb266fccdf0fed336e66d880499af335c40a4cd399a62092670cce1106533c6437887e99df33746758ce911262254440888310de21ec435885d19db212c42187611089335666a87f919661fea66accd50ff933764308cbd10c533ae6748ce7109933a66748ceb19ba336466a881f10422064406880f10121ff462e87fa99d733944174ce999c620f2673cce719ca33844184ce799c620fa672c827197620a2671c835196a20da670ccd319ba208a669ccd719a6204a66bccdb19ae200a66dccdf19b61fd266fccdf19c22eb45d587ce99c3333c3ee4cdf99a21faa66eccd319b22042669ccd719a6200266bccdb19ae1fca66dccdb19ba2eac5d487cc99bb333c3ed4cdb99a21fa266cccd319aa1ffa669ccd719a61fc266bccd719b22ea45d387ca99b3333c3ec4cd799a21f9a66accd30fde335466b8ba517461f1a66bcccf0fa9335666887e299a7334c66a8ba7174a1f2266acccf0fad334e3f28cd18e461f82667c71f0fa5333600487a50015332e00487a30015332600487a10015331e004879f0015331600487990015330e004878b001533060028753000d32fe0028751000d32f6002874f000d32ee002874d000d32e6000874b000532de0008749000532d60008747000532ce0008745000532c639287210e7d32be391871f0e7932b639087250e7532ae38f87230e7132a638d800a994f1c640054ca58e2a002a651c71100153286369800a993f19a40054c9d8cce002a64dc58d000d32662b88002992f15bc0014c958ada002a649c4fd000d32462728002991f138c0014c8d89c2000a645c4df000532262498006990f12440034c85891e001a641c48d000d3206245800698ff12240034c7d88d2000a63dc467000531e6232800298ef118c0014c7588be001a639c45d000d31c622d800698df11640034c6d88ae001a635c455000d31a6229800698cf11440034c65889e001a631c44d000d3186213800298bf10940014c5d8846000a62dc0070842001262cc007083e001262bc007083a001262ac00708360012629c00708320012628c007082e0012627c003082a0002626c00308260002625c00308220002624c003081e0002623c003081a0002622c00308160002621c0090812002a620c009080e002a61fc009080a002a61ec0090806002a61dc3ef001130e61d08008986f0e7c0044c3585d60022619c2e9001130c61738008985f0b940044c2d84d20012615c267000930a61328004984f098c0024c2584c20012611c25f0009308612e8004983f096c0024c1d84b2001260dc235000130661198000982f08c40004c15845e0002609c133000930460988004981f04bc0024c0d825a0012605c12b000930260948004980f049c0024c05824a0012601c1230009300607c800097ff03dc0004bfd81ea00025fdc0f300012fe6078800097ef025c0024bf5812a00125f9c09300092fc6048800497df023c0024bed811a00125f5c08b00092fa6044800497cf021c0024be5810a00125f1c06500012f86031800097bf01840004bdd80ba00125edc05b00092f6602c800497af015c0024bd580aa00125e9c05300092f460288004979f013c0024bcd809a00125e5c02500012f260028023000d2f1e0028021000d2f16002801f000d2f0e002801d000d2f06002801b000d2efe0028019000d2ef6000801700052eee000801500052ee6000801300052ede000801100052ed6000800f00052ece000800d0005) (q (ReplayFast.packedGroup 6 0x221c4378e8099c7338c76e8edf19c621bc740888910e2344c7338cd11a22336473e8d0f100e1d644044edf99c6220c443886f1d013b76440888710de3a0276dc21f03f13b660ac872a9daf19046804e358e660fa4399811f1c693b56393855308f6356a769c72d028a04646794ed18c561ee43184ea78e6a3a9c1ba4ecf8e5a044c0bd8d929b1336243984ecd85f232aa765cccd07f21002764c0c90e513b1e5ed8cae9cfb39f440d4dd79bae2dd2762cdd716e5338e67188a299a333444234e679cce2152761c03517ba0a0270bc1c7038a32bc11f8e17050d3b06040822703693afe0d7877703653af6521829714893aee549861d15293ae667782e30962031275bc27f184a0a0275ac9b919de26da759c98b12d225c2758ca430b862912757c6210e853ab639380b70ed602d2755c6430c7a09b413f4ea98aa21502753c59f0c553a9636883970e653a8e08f833a9d430a1c3ab82829d3f2fec5fc8cf29d3b0fa474dc0790369385670a84450e513a6639a83051d2f0e547494e9582ee1cb2749c3770f260dba748cd570c613a3e30c86150e853a3639380bf0eae02ea745c0811d130fa40da4e87838606f2742c72f027e07f40fa4e83873604ec1bd4cd58e2610f2677ccef19aa08ac3964cd58ace1ca2677c2210e5d34661dc87369a2f35ec6f84cdd8e5635ec105815899bf1cc417a8381064538d61ce8e3499b732cc2144d7b821a35ec3954ced8bbe176c6564cf98e5233e43b280cc99a718bc3de862a9cff39fc6698ced19b6348446e8cdf19ba21bc68b88771a3233c44454cdd9a3233c466e888f114a33bc45f4cd39ce6241a73fc91b123239fc4848cd3121539fe69088d91a5234c4672ce73120934866908ce519c6229473f8cdd1121339645d8ce31142225c44c88b9115a1dc44554ce39cfe22344378e819a2a21ca73fcd151a2e21e268acd151cfe3a046718ce51cfa3352740ccd1109139fe73388569cfb39f43948817088a206273ec8171c2a206273dc9c51986271a73cc9ff1982280273bca0d0b3e283a674cce90e522b3c1718acc99d32b343318ace9ceb39d46748731168a1b2c5a34e758e562d141c78b4699d32d146f78b469baf375c5b88e3d16dd375e6eb873699c32e446658b9299d72e646668b9a99bb345c43e8cdd1cce33ac42d4d179a2e33846688ce899c3399c42c4cd190863344393806f108939ce47d8e7311f63384397850311f939ce39588fd02861cd267bc9f319ee1ccc12989f09ce3071c0d7806d0c821c9a737cd7f195a166c3154e6d822a05ec0bb4e6b8e5a05fc0208d649cd325f40f1897e9ccf214404188529ccb22ac45684d909a632c2731ca3d14a2294c5218a45146e1e545174e618856125a72fc72d02e230140b94e5d9962396e65e8cae9cb3093413982369caf1cdc2ee8e289cab16746c84e538b8a17246584e51885610a2727c4a51ab5393639886890f661a2a725c2a7053a32ba724c1bd036a01e465781d3039a1d02721c3e91c86391e6ff8e4580f232ba721c1171c0139065498625152938fe39b86e10f7e1b9a71ec3cf1c7738c43984e39877e1cda71bc2b918420afa71ac251066538ce289872a99cf339c281872e9c631bdc1e887369c5f1ca425a8c811c5b12fc6584e17838607140e48caf0532385c3a04e27850e333c398832b064630b47134e2b9a9a00cc05c4e298de619b43744e27981a32ba712c6f30e61388e60f8cae9c430df41c387409c3f1d0410d81c30375387624e87269c371cac09d872b020a05ec0af4e19838a04140d94e1786fa0a6c1434e1580961cb2709c73107060bdc1914e1186820d0c6574e0f8142028c6554e0d861e0c346554e0b8af618f42ee86f30c09382630487b30c15320639484b5190212ca703cd3d050138160f881f90f12152a701c6850e6138060e281bc9bff06d40dd8c071bfb071c6574dfb83fe08442a04df989aa135c3a14df78d661abc35686b11962133c26887429beb2c9435a8b269be7188c3138cb0986f32ec0ca8c3700bd37c60d6875f036137be1c287349bdb09d41ba4deb8e66092c1a0833d0ef60cda6f4c64f0cae1d0a6f3c3e5078537962f8862a9bc725f40eb897e9bc3147429187429aff17c46bf4ddf8e5e13fc29785409bbb165c6564dd98bde37626edcb7707da2de26ecc5970c59375e5b786fb16e13756399839306e9374e2ab85409ba31de40ba4db5855a36d26e7c937129537364be81cb12fd372e26084c31b49372632c86369b8f032c3944dc58e6a0c046e1c395190537060f8872e9b7f1cb46c9877b1ac936f635287b50d5136ee27f8db989de139a641c36f0e6931fe63f8c83096d36de5ac8cc716b536d62c986329b672c9459386bb0d7a32c26d8ca6714f536be56d8cc515b936a65bd8da89b5b0c041dc4dab8a8a1cba6cccd99170936a66cc8b829b4f1abc35687429b4b1c2438187429b471a9c3994da18e12159438e4d9f89e632c26cec72d073635926cdcb25068a2c9a6cccb7f19922e026cbc6451b213656298852f1959364e0bc872c9b2319643174d8f8b161cca6c6c7050e161d0a6c3cd870e6d362e4be81d112fd36262bd86f30d09361e1e683c09b0b07bc3974d8386721e4419d4d81992e32b26bfc5ef195935f666483f09af7043c27c87309af31cbc11181f69aef07dc3974d75877a1cda6b9c7270c8a) (ReplayFast.packedGroup 6 0x3ee67db8fb915353ede7d98fb715093ece7d98fb514e13ece75a8fb314c13ad667b8eb5149533de73b8cf7146939de73b8d351a5e34cc4f44e779cee288269acfaf1a6a3ec44d74faf9f5a3ebc4cc4fad9f563eb44c24fab9f4e3eac4b74fa79f4e3ea44ad4fa79a363e9c4a64e1f87960f1c70f4d1b9a46346c49c4d239ce6348c4924e739a5639cc4884ea982921cbc09d814f1d521caa72ec2a70b8e174414e8e5c9b7732dc33b852f1b75375e332844a99c31c4c26e4e7587fa0d6a68ac3fd04ad34866908d149ccf348444e8e671cea22ca695cd211a56338444f4db79b6e375a7e3cfc71bad3f2e6db8fca9ffb3f1c7e54ffb96462cd27fccb2116693fde5918b329feb2c845994ff395ee2c327f8caf716153fbe55c8cd89fdb2a445534feb951e2a9a7f4ca9115493f9e5478aa49fcb299c53e4fe394d229ea7f0ca3f14a93f7e5208a549fbb290452b4fdb9a3a28aa67ac9a319e93f664d28cf49faf25e44c64fd592f6263a7e9c95312c939fe73f89449fa339fc4a14d15913a34aa690cd211a2a21d2690c871111134ee5c48d3a9a3f2e1c69d4d2997122e32698cb8717193f3e7e7892c99cb3f3c4954e7f9f9e39fc4974d2d9a5a244a7e7cfcf19ca34c46948d1f1a42236a7e7cd2d122d3f3669689149a772e2c69d4d9996fa36626ebcb6d1bad3f2e5b58dd69d8b2da47624fc996ce3b126dbcb431b6d3f1e5a08db69cfb2cfc73e4fc5967a39f2687cb3b1a1d3f0e59c8d0e9f832bf4674cfbf15d933665658cd89a232b246884daf958e36bc6748ad49b5f36bc5714fbf9f7a3efc5608ce915a13efe6d78ade9f7b2aac7ddca971f732a047dbca6d1f6b29747d9ca471d6b28c467bce77143934764f78d1c9a4b27b46924d2793d6349a73cc9e71a5d39de6998e771cf2279467b89f49cf339e45014e779cee284267ac9b519e934e64d98d389a6f26c469b4e7b935a34d2699cfb11a6639ec4d58eb5137539ee73d89c89f6326547d7c9811f5b25ac7d5c9571f5325247d3c9351a372484691ce73121934ae4588e669ce739d47398d2b1a46234c4578d1a9ce739cc47f4e759136338643888849a2720246894ceb900e344a69dcd3b19d633845cb4ceb99d62e7a69dcd3b1cea33845ca4e7599d62e726dbcdb716ae39d45a64db79b6e2d8273ece7d16aa39d45a54e7d9b6e2d7a687cd0f16a639d45a44d0f9b6e2d7266cccd919d22b6266ccdaf15cd34466888ce915ad34466d78ae499a333446748ad299a336bc5704d1d9a3a334467b89fc99a339e45054d1d9cee2862692cd251a3a33dc4fd4d1d9cf22822692ce77142d349e6938d2519ee27e2692ce79140d349e73b8a149a5f34bc6938cf713ed349e73c8a049a5f39dc5094cf599ea34bc75a89c29a5f39ec4e84d399a7234bc75a89c09a5f39ec4e74d379a6e34bc75a89be9a5f39ec4e64d359a6a34bc75a89bc9a5f39ec4e54d2d9a5a34bc68f88d71a4d34b673989029ccf399c6968d251a3a2352733ce731201344e6898e6719a2344466c8d0f1cf93e9621b80390e4d3e8e183873305f619cc3984fa1969e3a945a84f9f957e190c55e4f9d8cc60b8c3944e2399720a1c6678e23046d350639b83e11a813e6e39b83e51a813abe65b8145023203ea720ca93152a39047574f999972166c2c285729f2f32d4236846a9f2b32d423a846a9f2732d403580669cb332e472c4f91996a026c03d80669f1f14fc3974e5199663942712cd03047a38943034db9996e36e26fbccb500fe019a714ce290e6d38060898e009bf31ab43578df91bed3e36662861f0cd5368665a846a999b33346d04f8b99de15a27c4c737055a351a7c3c72f03fe07da6accd590e6d3a4e74987349f0b0afc3c882c09f07149c67d4f8185861d9415e4d538e4e12643d68d529eff1cac0ad877302b931fe63f87289efb150c3974f7b997a02627bcc3c10e6d3dde1dc87369eeb0ccc3994f738a321caa7b8ccb90ae53dbe66386d49edb1a1c3984f6b8d461cca7b4c6a50e653d9e660858e9ecb1a843994f638d521cca665cccb07fd3d8605d87269ebf125c3934f5d89321c9a7adc5450e5d3d662a0872e9ac7195c6b14f57997208da686c0831a193d5665d84609ea70c8c3984f51996e03ea7a7ccc505d93d3665a80669e9702d43934f49816e1c9a7a3c0b90e4d3d1605e87269e8732cc0134f4182ea1cb279fccc104d53cf619587309e770c843984f39864e1cc279bc3250e613cd619487309e670cd43994f3186761cca797ccc707453cb60b0872a9e57056c3954f2982ae1caa793c15d0e553c960af872a9e470ddc39a4f2186e21cd278fc3750e693c761b987349e3732dc2734f19998608b278bc3790e693c5634487309e271a2c3984f118a2a1caa787c50f0e553c3628b872a9e1714443954f098d1a1cc2783cccb0e2d3c1637387369e07333438e4f018dc21cda77fc5470e5d3bf634187309df71ba439b4ef98dca1cda77bc6e30e6d3bd606287289de7030c3944ef187761cda777c1f30e5d3bb60fa872e9dd712dc3944ee9996a11aa773c4bb0e513b9625987289dc712e43944ee18a921cba76fc4b50e513a062a1872e9dbb14fc3974ce3999a1002718c7310d8e38c47014d1f9a3e338c45a88b7115a22ac6788edd19c622d467888ab115a22dc2628899113a221c4378e809dbb1c9c06b8897113a))) (q (q (ReplayFast.packedGroup 6 0x344c7db4eb5a1fa344c8568eb514bd3ef687e8d131f793ebe68990fd1f5d452e87e8d131f5a265a68dcd1321fa346a691cd1321fa348a695cd1321fa34aa690cd1321fa34827e9cfd11fa53ece68990ad21fa3eca7fecfa11ff936de7d08db69f973e847e54e7d9f4239f27e2cfa11f893fce6758ff29fe333ac7f84d119f3e344266ccf9f157633628a4cceb15e5451e6758af4a28b04747a851438e5e087c7c351418be218aa5eaced917aa3c9289fc733227b047c0de513b82a2054c65551399e3e1e0c78b51379b9a262289ad1151e9e1d026c7c2531b1d44ce7a287551ec1430e2c290c2a263178c2f28cac9c670e5408d8cf29ee71cac7b987af1c653ca6395803704163ca272eca431cba2912897c7350736053464150e98c8243a2896c02d20bd44ae16482cf0e8144a614a80330509449e39b83e5077d449645684c51155448e33690431e25448680a91011959447e3978149223b0874776511b965e2cc46fa8b11163144662bc8cb09ddf1cbc10f809f1ddd445e87e8d13123e346a88ac29105261d02889c599222318f4316510f8e6a0e2409d8f1ea21b01b40e381b2a20f042c883510b8e5a0874884c11f1d29441e01b838d02c535de10e8d76a20b24c4867851d0e5543667d08b1f21b23fec7e58fc5220736647e48da921f539fe3998dbd0b12369c3678f64a1f31ad41a78732a2031cc437985771c053f466898fd12202247487f90f91cfd44066728e7ea1ff433c4844ceb8e6a2ba47d18aea9a27233c6bd88d09f433e8439a50fda1fa344c7d28ceaa1fb1cac675803b1a2543ee5c78d3aa1f334b47e750f787260dea87ac72b00560e0c0858ed8a1e71b0435f8cb0a1e322b406b88aaa1df00ac7a150ed8f563d72875c4c109861d0a874c47b0c0938be3948cb1088238ba873c029007e3d0a872c39506f5438e397814904463612870c6c91bdf37bc39850df8e5a011c396839d023e051c67950b180e642c286ecf751e62092c86dcc11195d42a65318a79151642a2855c72f043a42aa86ccb2f1662366c5878b189ccf24c40c589329b071ccc08a83431b0533c648f8fc09a4334846788e66a1af0c7479850d5944628da869c9310a3624ca868cb250d822c9a867c931030624ca866ca9305a62a52865cb031631432639480811de532161e683c29be72a4c6f98a94991332246428608a18f039c65750c582163cd2861c5751ee1430603a8f7aa17f1c341f58732a17b13a478d50a99fda40447f78ab51fe2344485450bb915a22ac07280eb195d42e678d8caca16b42d439450b799ce1caa85ac2231de542ce5458aa0a16301a47a650af95422ad2856c9e11a06278a855c1491b0931b67858c6d1e1942a67fa8af52146429e58390a5963a2cba851cffd1f8a36647e48d311b52347a850c95d12e140c68188734a1331cd41ca9098a13f11bc774509d8af61c043025097a12e1cd284dc4831dd1426639a81491905425e0a4839b190538ee1eb8e3aa12b3b048498cd71ec9424e1f4811f1d81403e23c900ea123173c2e58742a11f1cc41c4872b09ee1b2c789508da0de0ae2845c3e51eed42267528f1ca10f18ec3238da6a10b3a941cd85b8a10701e40db8bf317de3d12840c7311e26410c6358c711e1d41fe1c4803704fd41f60dc8779037541ee3958eb7203a3caa83cc73707ca34626d0c0ef01da1d02727c72708e2393c6d04e3d8de61cdc71e8e38a0ef3b743d88f5aa0eb1cac1c4810b20ea050476c50758e560e24085823d20e23b62839c1c5022640d2838c13d195537e63938df9208610c46a9506f810602047724f158e621d0c6d386c31e2941b62b185651b4d41ae6408edf18e6410a6decdbd0e6541a610e81f8a0cf140427f8caca0cb10bc66d506381fe046c7a8506181fe04d47a8505f85021e34142505d838e01e40dc505b88e61c0480750598d961caa82bc7310e0215ec7b64db989fe36e2807c57b201d41563938477097a356a829c7270c8211dc25e85571ab5414627a8cb0a09f19bc3388caca09b052409d872b0aa2339c770504b8cde40ca824c20f0e81411e1f283ed1e0141167578caaa0871ac43598cb09f2f11fc7cb5041829204ec3958ce71ba540fe7d182ef06021cc481ec6f51ded40ee23e8726a07333bc10e8f5aa06f1cac0bf80351efd40d60de8769037d37463968dd11ac940ce2bb8f98a0633c843c08f169d9b0bdc766502f843208a43a0502d8ac6153c7be502b849e3d5a814c73707ca3dda813ccef043a3b72812c5630a9a3d6a811c203042a3d6a810c23d1956040417f901f82323d42794c72b071a042c794877d1db140760bd817f195d406e10e8203026e07e280cc72b041603fc76c5017805a05347a150158cea19dc65650138c8618f43208727071200dc140501195462a1c5358a72a01f18f4302500d870209b478f500b8e660fa408e8f74a0132bfc58d500795fe2c52668caef15863342802ca9915593ece7d98a88a00729bc544500194de2a0a7ffca4914bd3ea673b8a329f63287c5194e79943e28e273dce7b1cf134ce4c189969a5f260c4ce4fa79f4e25b269ac95912d93ed64ac89729a37346c4a54e739ce624a27dfc90f12513ef673989229f83243c4914ce999d22ca47e08b1299d333a47e08b1699d333a47de8fbf15e133a66748b009f7b3eec6688fbd15893eee7dc8fbb155d) (ReplayFast.packedGroup 6 0x1cc28cdceaf0e5945e68bc919b07f60ed41d783b7236a46f48df86df17f546fe1d783b507f646d48df86dd230546fe1db83af076a0fec8cd9179236a46f48df872f1a0232dc8d68d7b17f219f434091010bfe44846ca8ee9010606d4677907701fe1caa8dfd1bf0e5e32dc8d68cef238233bc3978c991b2a40ca8e0c7290cb239bc2989032a37f32dc8d6873317f246fc65b872f0cb239bc2988bfaa37f3a2c3944ec39d6e3b0a819d07701fe1caa8dec7c30bba32dc39791ad1a0246f48198d94a37b1f0c37986eb0e121abc3568bf91aae46f407f872aa37b1cbc83b872d0ac63b043944ec39d8632ba8ddc6511b4d46e65508b2f156a2c7468891b7a28e2c1a8dac3b51d5e1cb28d9c72b027a467a8d8cdd90c5a16646ca51af873640328bbc733072a3dd274fc733072a3cc28b8c34d0d6a1cca8bfcbcf195d3bce779876b1de945e68bc86dd07f60ed41d7917f23072fec33681030e612fee3968bf917f61cbc39983951e623dd46068c23195e460c83b8cef22e23a7a8c1c0ff0e5545fe1da917e9933166c7b885830b0e3e0282cc2bf0f1e0af28d5c59b22a145e61da917923562fe482c8cb7193235fc1fd872f075e040c39891a10aee3654656907719de06d40418ee90bfe34028d5c0ff0e5545e68bc8f51028a1cb282cc3b50e5a1bcc39881031d5d374e39790671ba532668cd83af076e177465b91ac9d5b31246228ead0e5d46868d08730a35b31148c9859d0c5645447ce87292353020415f519b87f61cbc1da83af0bba466c8d48d950b3a454439491ad17f232628d6ceaf0e5946a61da91a9235a051439651ada2f23d428c7c7310de619b48d051a9a3520fec1da83af0206463c32186410c7a46b439387310de62fe42ee872f20ee33bc82c91ab01fa1cc4379872720b21cbc83b8bf917f632bc8c18d03234219b48bb51ad81fe1caa8c7c5dd1a0146ae8cb859f0c5606d432c80810e51460e667803306ce454c5ee9182a0b31cbc83b87311af62fec3658f130cda03f48bb51a987f646a436e83af076a416408187310e5e2fe43368733235641dc8c783950e5946ae07f872aa2ef45dc399518f9eea0acc8c750599d5e1cb28ccc55308f63d7a8d4d1a90bba0ed41d791990b3e4544394905917f2326282cceaf0e5946661da919920b21cb28d4c5dd2352340281dc06f2075467e3958389233d46a6395813d0c821c9c01b83892031469e760872ca34b43cc8d1ccbb195d3266760872c9c2f417c0198e16a0b32fe47575179a2f21cb28ccc3b523323d440a2872ca33346648cd85dd07f61cbc1d790590db61c2483b8cef036a020439485631a0218fc31c8da702061cc282cc5dd0e5e040c07f80fd0e621bcc37585311b2a419c2ee91130e621abc3568d7b0e5e41642ee87310d5e1ab465d90431932340282cccaf184e30ac68086430c820a1c142872720b200e478585350a9e358c6ab4ead8aa2419c7ac4c998c8619043938033193246340ce81971d5932662ee872f0e5240b46ab865b0aca18ac6308c809e8314a437c86eaa3330ea41da83af0e66466439985dd076a0ebc7a08d030af632647a8836306d23dd47988c21069e32bc66786431a013d067a08d7b17f61bcc39981031c06416478f83950e593d067a881450e59466639883451e620da41ae8103233132662ee83b5075e2fec07e8c991eea30846578d010c861904393803322a62f445ee8f4099330d746808ed70c861c9c6679197195d466e1d783b72336166c64c51a19eda1ebc784517b8c4e410c5ffccbb059a32ba64cc5771892313480a85dd196e18ac7b88f9d189a19648c985870e52020415c519f806e3b628cdc5dd07f61cbc1d483b5075e1cc48cd919f0dba19e464c87330c56040c32c8729228a2ffc09e917b20ee1caa8cfc59b0bba0ebc1db862b1ee23e746268cb70cb2464c2c3872901020ae28bbc72d072a45da8cdc7310206466a8cec0331c0f09b4703519b9a06337a8cccf51065a3cd28cbcc2718563a828cac6f50dd5464e67f865323231674737518f99de06d28c6c1bd0ec606e28c5c0ff2313082c0d551878c8a18b28c2cce71e3d45ee677917aa30733bc74a51818ab6155c7a580330e4d45fe757872ca2fb3d140198caea2f702040da517997f23aba8bbc72d19de1ccc08e8e331d2a3dd45e78c21195d45d633691738e1a1baa8b8cbcf1d2945be6bd8f26a2db15442aa8f2a979b020477a5169a2d22f3471b8caea2d728bc5268a4f1d62286c7d851698e52033c03b8ec8a2cf3d245f68f469a8f351c39b516585be458e04082b89c5b12f47164c099db230247955059871241628b0c5930c8a18ba605c1ab181606ba8afc0d301aa1d028aec0fd02223d428adc6cb04da3c728acc3fb1ded455e6908d2b21e2225a8aac501088641928a9c27d0f260a128a8c6590c55453e65f8cb0a1533e847cf8ceb14a6299452690a89a5b344c48f872d0e56242c8678d2d124e24ea851cfa121453f1e7d08fc69fdf3e7c7f74cd199d63e7c6684fc39f423f0a6d7cf9f1b5d3f366898fcc9cf742b473d4e779a2642b487e8e771471349e8568d269f5b344c87e8fad133934968568d249fb742b47ed4ce59a2633928a6cd131a5939ce87e8d131ce53f3e6898fce99ef344c85690fd19ed3ea687e8d13215a3ea27d3cd1321fa3e9a7d5cd1321fa3eaa7dbd0fd215a)) (q (ReplayFast.packedGroup 6 0x3eee9298fba99eb494c7ea897719ea26247ed899f1fc234e46d891491fce28ec9038a511fea299492190a29cf7494c73d5299a4a634e27ecd2531fb14a5e9298cf499ef494c67b4fa9a4a63ea275ad2531d69453e8a78caea52b0e0439a4c03848e3d5a602cc0518063c92949c72f07f642aa948cd3f1ae9472e394808123954a3e39a83011e3d4a3639a82ef25170e0c78f528997c206d2943c11f067d4a161618beb0571429e0fe90689fc7288c51e8e631fba29947f18a771fce2a2c9038aa11fea484c85390a29ad31cdc2ee8d68a5071cdc2f48f00a5030aac03e8f92a1f729cc5468fed240e3fd47fe8d9921f636a47e48fc5165e2c748db92131542404493fcebb14fd43e68b890f9195d3e8e7d18734a4fb0e2c1c08e4ca4f71cd41c4813f1e4142ae397911f0eda42aa93cc9310a4224ca786ca430ba22912649cdcd130d3bf61c583811df9469687c91a498db31b46498f0c99970f2c6654f6b8e663d943e18f6aa4ef18f42c98634a4eb2cac5968df515f6401a939c6f322e949c62a785590e8549be321863d20fd49b66238c45232547f66608cb0a34b45c48d24bed97da47f2603c21f0376301c0da526ba22a3a82934cd9522e9430603690c0a4cf087c0da4f4b819e01b47a551778e66047c8bb52658392070c3a052638a5a33ea930c52b0a5a32b292fc727019e47f292ec0ad01560a1292dc7370bba3c0292cc72d043a05246b75257a06a071472352558e4e44643d39054a4a726a491b89a69f9f3f3c48f8926a4a3296c2f08a58a173405485c524f8e6213dc2bd924d9dfa1f0c701524b8992132c6585249860a4512923c381047a09fa6b6c73307c635b2922c18102fa1d028ffcbed23d247fc7bd524394ee2cbc920ca8b163a2a8490991b6a30733b48c1523fa3f248f654e8a9f1d7629fc8004dc18e5e07fc7078dc0a2331c9c23b84bd1c39448e39886f32086448c8c784f3223148ee2f486550c553fce39b83cd1ef13f567ea896912e9349e1fd8e0d1eed451e31e85dd0c6d41ae0ff81f89aef1cbc0a48d76a0db1ca4836906aa11b0f948464e059c0a3d627f7cfef228d336666c91469fe333647f84d379a6e349a672cce5127d3f3e7e78940a28f451c7f94d1da28e2c226d7cdaf15322aca7ddccd1215a43f46898fba9a4b34948568d1d145948e66928a28a29334945134daf9b5e4522688cab71a2148de106872b0422158439350dda1ba1cca907cc53241d448e8918730a46b174c239909aa27f17747a051afa35e1cd285fc70d217e44fa883c20b220d430e2c890c29c670514719508f8702423a845c52921161cda812d0250e5d48ce29384731dd1418e09a9062a05b40b439752318e6e1bcc33686e2a01b403439a501784e2405a751c73307c63a8a6a2cd450e6143be02290eea45f17ac84d522d8b8e392c2e8914e9ddb3bb43975139a2721cd283bd0770e5d48ae3998c1f185a0cd2914c52509da13fc78d504b8bb6412a682cd031a09441688289329f7f3f347df52278c8218c28acd1590e69489639480751d91488e3868efaa4431be477c521f86060c14655521d8a523bda90dc73707f63bc290cce0d1ead485e3798736a42b0e047905213956a3442907d20f0e6148462eb8736a41f410c27a8f6ca41b13c478d520b85fa0bfc6555209814a029c6554dc78e523b243ae8dc6a40f3fbc7f850ef813a04e487752059bea1cca901d1d523ae1d028eccaf914ea2a345508ab523b148063208630a3ff2f945f481aea3fb1c9c0368e8ca3f72a748fcd149156236ba8f2cbc7177e3a0467780751bfd47666889147160e446c8a48daf23b22ac28f8cbc7177e0eb439691f11bfa41f45f58be523c947de5e38bbf1bfa01d483e51f59262378449951f39262063449951f18e5a0eb45f98be720f947be06d84c50e5147b615b8a7ea3d741f439651e997e22fdc0d74bed97da2fcc0d751e7872a1cca8f2cbc7177e37f403c8f7a9927324c65850c1978e2f145df8dfd2181478e0168caaa3c32f1c5e288ad115642ec06d8727224a1ca288dc73115f22c0c58f8ffb1ffa366487d8da91f92446c7e251df8bc2190431651dd8bc218f468051db8dfe3c1a857d0af1a21476654e8a6b2005475e52182a51489475652282a11485474e5218795148940168028cd0a3a3461c6eec5991bb93de639b8ef10f2e3de2772c7290cb23b928e7c6590c8218da796c72b1e5a1d6c79251cd81ae134c3935157a2ae21bc6908899112e449404f88811a55455e393888310de455a8e5c729043e3b22899d1330e4d47262f08ed6985730ac6574bef83562fbc0d851c792e2261a8e2c7271106455a853d147214d39b6736872ca387196439450338062362e0bf8162a1d31be48744de39bc6362c3a050c19a9a43026fec1c51bf93266393803704163d2a7bacf7518463cc26c2c73109e6380a5fcc5e70bd632b25d9c153176609c40168bf89bb300b413f51138c7a17748898dd919593bb6776876d1b0947062f486551da144863868e28a203087c0e483dd010206ea888c5dd22212fe66558e0f1e853d763938645086a3d728d6c5dd230719043164bfb81fe058a8c8d1910c5546fe1b1835d1ac945ce6af91729afb0b446be51bd8702381a70bc3811c2d2f5e5eb8bdb1e9546d60c981950e813d3603e8f4ca337026c04e8caaa2f30ed48bc919b0206) (ReplayFast.packedGroup 6 0x2c0c57d8df526b94d3e0be934ea763347458e4d0b9c2a342a7afd3771a653c365218a451e1a43f2635cc6b1ebd45ae1ec8d74a3a74c4c8e9916aa75f22b407788aaa75b37344c353aba29249429d4ca93152a0b2c1688740a74f484c8a78aa0a74b08647434c2b933e4a62942d28517ba30aa9d1c93b261d4e8607f9144a73f484c54e91b723f2446a9cec07903814e6e5269312a7331cdc37c852d1ded32fe65f924aa72f18f46805395a4ca41f29c9cbd7195d4e4614c9264a71f086478c538d9f3a18d29c5c63d0c594e268a48d3724a14e1e5ff9250a2871cbc04f9142a36b2a4c54a931b05a20b2c8da4f3f851e3cfa9c2c1191d814d569aa8b26a53728ec7ee8db1143629fc5119251146e2a4c54a90a90c4e290c51d8fdd1b62286c53f8a2324a228dc866929b21514e0e0cf8e38a6cf29fc72e8bff14a23f9c969920714ee3fd45459366a70306b43b981aea6ff373c4af537d810641f2683cd8f1a0d4dee83e8e371bf94de67209250a6ef373c69a514f95262a54866914ea6eb3b146d4520b87ca482a9b9cfb1253a3ffa9b8ca25146d453e313914ea6df34d496c536d950e4dae526931314e54da639581fd026e3cb29b3d1b92145391616182bf049239129b2c99b1a6d4d8e6e7895f12e1301e0408c06a6c3484c7fa935fa36e2c749aecb2f1f8a440a930c73724c235a29adc24d1ead4d661ec83c71c714d5e143875b0509482e9058c849f5f3ebc73d50a59fea46dc85290a2a6ab0d541ab8caea1f32c9487c8b26a093081c824535394ea2a1c535923ca6a3300c655534f84123caa9a6c045013a405a863c0e1218d396672c8caaa697020477953498e523e743298ec91a9a4bcc60f82ba9997083c16b8ccaa68f027c0ff8edaa68b32b49a1c48324654d067d48ebd1ffd4c0e9818730a67f3ec47ff533d9de61ca290ec7370df2487299dc3d322294ce605680ab04fd4cde9298fb714fe3aec8025335a0e6391a999c7031df54cc60818f509ef701dc06c82c91ef54246521909114894cbe21884bf1aa53ce679c8730a65b15fc2e385baa65715ec30153298e0e1d0a993cd7b1c994c9632c863298d731ac6ad53239c6e37fa990c6411ebd4c7e73e9102a13b11ec84e531d8d26393298dd0cd195e4c6654982cd152949ce2eb9272a62f197c7814bff95262a548668bff1be54b76398857925b93dc62bb85851ee14c561f683e51c51343e65e8cb099d3326c6448cb0a61300a49844f9f9f523ffa6dac6591b6933ae54982cb15293ee635b86b90e85344e2168f5ea1fb171c65850ad8ba6194c3194e599a7e396293ac733161e2c6493a4fc99f9236a27f1c6410ba63f8a668c3c507921d027f1c6550c65376e2e98655244d49469288ddb1fc543ee6ed90faa3b3376c8ec4fbba4a221bc4a38fbaa4a74944437894724a6334485690fd1a263ee45564cf5a4a2376c67a511b9bb6446a86ccddb21b142a69288ddb2151445e4a3886f222d428e6ed90a29f4349444a3886f24a63e846898ceb1f3e42b487e8ce91a1d3ffe9288ffe9cef251c43792531ced3eb643789471f593f969288fe49b6349446d84e7390de39ca7d4c86f128e3ea27d3c86f128e3e9a7d5c86f128e3eaa7dbd251128e21bc9298fb69d6b21bc92889471d693ef64378fbc9f5f21bc4a38faea29721bc4a3914a9a3721bc4a38d1a9a4721bc6914d2190de34826e7c9471b9d3f4e4a38fd29fa3251c7e8895312cd3ece928894710de494c7d94d999bb636626d4cddb1b514c4e9288a62a623251c4a8530f928e253a969d25114c930c66188740a61b4c349698286a61b192421c8f5ea13b192484e530b888616e2984c03d1e854c1e71684a0a5a71934969530580ea3bd2981c10b079a3d4a67bc94724a221bc67b8fff25d63ad2881cddb1f96440a607cc0f036143e687c8cbd21e54c066ed8af920062a8c90991b7247e446a976ccc30e814bfe97f92ed0e6942661f49176a5ff07ac0f6809f01464bfc2ee872903da45442cf90990e594bfe6a08e990e594bf64a3886f1f7a373c87f8d1aa5f707743a04d2f9a5e34da97cc65924ed4bde39b86f524394bd66578d3d04720a12979cbf517b630aa978c2dd19c54bbe08f9034a5db0c141818e0ea4431cdc2ee9220a5d7474c5174eb392ee3aca974ccef03ce3d6a973c735071240c289bc96912ea44da972c23d1e733cf43bb8f38a5c737f475f52e1a36e2c7296fc59b0b3a32b296ec7310d623c2296dc2d924c941c60a09070a5b334cc73d52d79ce24b56657803323793e967d2803b0e554b4e01d8f5ea5a3400480252cf8e621ac48d052cd92aa37344ae91c6a597087c09f8203013e0fec0fc52c782164b1a964c2f5079a4312963c20b22194b166bd8f6ca58721bc394889921e2348a960c38b1e394afe1f28ec0a57b040c75751c590de1ca444b91251a4534ae4378d2b2389324e4af89711925499e0409266a577452451d50c58e620e0c86252b98a4a149c65652b785ea3fca95acd3d03b64452959c6030f7a181a958c73507f64ab2695cd2b1a42449444c52af8aae3a02956c13f25570e2478e52a9a2be368476f52a7829241a2952d03b0c0d3d8e6d187b71ec54a8e68190e8a29f0b34311914ea543290c7258a44a53f34dc4c3899aa53b290c94dd22d1489490e3218d009a73303c6574bf397e632ba69bd2531a6d)))) (q (q (ReplayFast.packedGroup 6 0x4b5c677821d205a49c46b18d56a5af409c60d879d061e0bd43988d0306021ccc8c786af0d5a1774a1c86f3283a40b49388d570aca358aa0ec149283950c61fd809f28614cc60a2811b26613c1e60e8c250519409e2ee90271e0e1ca411380492869409e76b872697bf1b2c78b5433838a50ca85ec4fb21793e4e393919b19563e4c5ef8c0b1a9a3a328e0d34d195550d639482df26953c1e7838c19076e09b41558edd873644bca1b8c829e0f38d478383fb07520fdc1368d0307363b74a1a8ce7235d50d62ee94351e0e0fec1d483af07e60fdc2ee91c104da0e6c806823d029a0514655807f20b241f461d92b50cb2490c93b8e16a86b3b5c3934edd8e62463c379866d28721ab476e87b1230a14041c58e0309ee345c0e481c31c823882a1dc11f037a50ec6b74e41998a19b437985dd1a0218fc688904b1b2934467ad86eb0ac6369276ec7311a06463c35686af0cda1bcc2ee902d1dba14c429792711aae196c8c8535394fe4d4c80891f91a223902938c6ad0d5e18c4328865b1b4e49c4a1a4e45984e39128e0c39b23821954318900d047a08fc321814d028a32ac03590270a524b5c91b8e8119de380496a8bbf00e237fa96bc6431ce2302c96a50278c86409c6fd8ea925ad3c1e136839b212e320c78b838b1e0e0f346f34f079c6a1cc43798ce7205a1774681918f0cda1abc3568edd1e0e177429a8d011ac6355a783cf7d0aca355c7488f0723753b7681685dd1eb23b7437585590aca36943288e90a877010c6fe52d79c024b5aa1cc7270aae414c9979042a86f051465554358d8a3c1aa19c1091be150c60a4822320d550be29485511eb1430e33c90c2a85b3be43e28ef6a8571c04278920d08f6154c66b8d490379489639480cf244950a62a98f58a84f261c94c5425833e35d2a11c1a91ae945ae1e3916aa84329ac9b3541f81be32baa03ca87144a501a9d5d29927555076707906a9a271c9c3248d129d4b3a9439a52c38e4e220c961541b94a24b4aa0cc73705e20f846ba54179d62286aa0acd211b222262796c17b1e593ad67ff8eb11d69504e0b48eeca8230fec2ee8736a81f15ec2d1540d8e56082c8cf4d139a2633b2976ca9505a24bb2a05cc511be54e7e57c931115163fac903939ea81347e47d88a9d1ffe400a68fc09f1a3d501e51b936a9a5334a469d540587ca34fc1e150a39fea29cc8518a8d2371500e23d87269cd339a496c4ef196ca3bc41e690a49f5b25a47d65401953a34429ebc09f27ad4ffe7ce91a8a7bb4f7431e8d00a7fb48e451d53fb80623dfa9fcca9f1a214fde16a9264a7eb34fc7a651a987ca46a29f7ccad209e13c470153df9c761bcc7bc4d1fa38618ca9eec73527ba0dac3958d1f006e4f7c1c4901927dd4fce1f29384a7e349b493453ef9aa245449408728a7bb1cac39a93dd1a3d4fb62758f1aa7cb07f49f24d1f8e4e4f7c320862c9a6334c468f53eb9a7e40a29f4cd211a56225c44093e7a5024d3470653e5a4123b6a9f1c1fd1cb7482472d53e19b9a242c8a68fcf12aa25844b489751312249c3958c2b2532264496681fd261e3f0469091571db6225a9efc7350e56167c9ee8ed70e4d4f76921907ea7b716742cd8d36a7b322b492588aaa7af080c09b8e5aa7ab34847e053d394a24c4288ec72f026e44729e8c8ad1b4222aa743c2171d0d48fe801923ea79f194c93b53ad92aa25747da93ac9a4b1cac10581a9233d4bee5468aa09b8f02046e35391a4ca0a7c9c852b5a56a076488a4e6992fa25fc73492faa34b2c948d28b26a73f29cc9cf5183988a460a5d9cbb7176a2eca7eccfd91a494a5e94b8d249fb73f647ed4fe5a52e3f6a694cd991a5134c66cc8d30a5a74b4c7f24e7ba5a629e2988d2d314ed339667293109f9f3f3c988529993424a62987c93d261d4d2632c9348a4d317a49344db58c8a36d2693cd270e6d4d669ac8736a65f4cbc3934f718cde3dc2689cd130e4d426684c8732a55b4ab439a520f98ae483a7b1cf630e654b269648730a503026c94051558b2a4552719ce330e5934ce6998e7aa79b0d441a98d4ca713267c4cd929927114ece45688ab276642ea7dccfb9164d4f2e39986b309f63d8a9e4c3cd1de14f1e91b82031eb1476e32591daa14f04dc853514ba29639ea9cfcaa1150e4e7a986d30d0e4d4d569aa8b24a6c3481c5509360a60b1ca48f79304a78b066c0de4f67836a2fa40de50fda1fa3d9a986d30d05054f0e4c38d2ea15f2a3485753c192d2324a9c8d3911bf93d9e6aa90431ece32c269bcd9524e53eb67d68d36a33346643934e8f9d1e184a9dfc3e526694ef669f82c4a14b2c3c399873115f237d485253bb9b9e3ed2699cfa71b9a34ca9afcb0f0e6637d433f8ff515f24d7a9dcc2c71e9d39068db8b03163a2c645978b2b1d8b3f147624f678b0215e47b352ed99d64bb47204f279e4a1d547934eeb81063baa696cd2d261d4ede73c939aa627293c98953b59f3a334a942d285058548b614f8cae9b5329ac94d4cbf915a22ac65f90ba9d8b36dc7e18d991d8a34a46d48d3aa307312c8c14eb594363ffc75a8a43148a22b445591e1099248b272dc22303f13d7e7af8e7a9b672c945938db306ae0d5472d53b39982492a779cef30e514d2e9a58728a0a34144726535d82d206d26f1ce7b1bc634ca779c081044e3bca7fdc02f0505436658e90d91ff6) (q (ReplayFast.packedGroup 6 0x334c83b87311a064b7c2da84ef192241bc6408f6d20fa416482181c5184e468aa1ed43d237a33bc6ff8227043a19645b28a6b27d20f9417a83010f3a3e8c4c889691f9a3f3c7e88dcd1fae3b4450d8fe520ee1cc457c826d1d7a0e6c59b92ab121241144b19137185645247ef8db118333b4450d8cd312d21ccc6fa8b0f155246ac2ce85af0b6616d495c906f1dca4b3483e8c7b26ca071496f8a23191e28f47b28da30c221acc9b3543da87a09b46ff8c18a87b46f4a1e83fb0cb218c431f863919a638d41138cef20ee1cc48d5859d0b5e16cc2da8ee518f64b7c833904f191e3a042a78d0d0c223c0c60d4d0da37a33bc1fd91ab20ee089c6ff8b6514d6196466985b51dca31ec8338e810a9e4b7c65b83e520de41f46408edf244e220c31886391da2286c6e6826d1a1a121c670924b07ca010c023828b1bfa34fc722524ba49637f465d92d49837369c35552d581d6136a738c6431ce250cc96a543d9bfe1e34136839b079a4af4948814d1e3d46f613691bd287a1e7460d830f283a174c6818dff0bc23e8c17a879d06021ccc9f48fcd1f9e3f444c887311bea2be45878a7f15522d941cd89691b9a0f948938fd720e638f453591a10d662ffc59b92ab121241144b1913718563f6492887311c6245547205251943645249289365259a13dc0d18e0320fa456c03f814d1c1939062778ceca71325a47e68fcf13222aa431785930b3a2cdc9558a1b226a24247f28955208a258489b92cd271150f61368d031bfe46f4a1e8ebd15f21cc42ef85db20ce174c53f85e115522d941cd89691b9a38d41f29079287641cc53583fb1c76264432c8cd30b3a164c96f8b37221e44d48278a1b196e13bc48489552342380c8a68fd30d661ad47e78fd717fe25847f28975131230ac8a48fdf1b623f9c9038e4126be484c5508a8b2622398c5119365259a4114690889700924a049cf828922c939061288e40a87b37fc8de85e1079a50ee1f28d74a37b09b432c86310c7e18e466991bd05ea1cc418087331f4637fc681839b287650f42d785b30b6a46740a6934d19e6335c77e8f62a33b0f9417a873106021ccc187879d1f46383469f92811a9638f466b8efd234150ee59b86591da2286c8de8c1b0f3a0c3ca0e89911b9a489c4418d2b1f9a3f3c7e889691fae3f946ff8a6b20e618c43218cd305ea1cc418087331bea2be45878fa315522d946818a7f287646ac2ce919d071636741c49135121225548228961226e4b3461593652292494454a8bff0bf236128cec3e5061e1e741cd8f1d029a383469f807f20b241f46138bf723394bc61ef92f0a55704ec9554efd9ed61ab435786110e1e1d0c2b18ee4a87b1e741cd83e525e20c3c0218047277e383469f8c27183a352c03f935902da41f41628f1d03860b64710519da33a37f2a1dc3e5061e010c02393bf1c1a34fc613807f20b130e61f28e3ca37b09b41cd91bd230a30e46738c8307f650ec6ce4e5f9ef23e6c08c8eaf033e40d26cec96919ce36740aa8909229a3f3c7e88dcd1fae1ccc1cd8cf30232264466b838b1cbe247c59b84ff0f622aa46ff8b651a0629ac32c8cd3244e18c476888830c7218fc50d8d2b1d7a09e43c68fe5208a3f043988963226e16bc96f85b30b5216d46158cb51ed645247ef8db1273e50f42b185651dfa369c28293b71ede4ca453f53b78e6213dc279850512aa4b345ff893326ca373c9db4efd8716158c2b28da71dfa1bf46f08e90a87b3d6c63d8ee4a73f0e6c9a682df195630541464de19bc23dba9dbca231a6a398c96c93b7273d46f68de8dff183146ee1f18d11823e06d2720c3e3250d44f61f1913ca37b19647688a1b1b9a25a491388831a563f347e78fd11fae0fec4c88fe507e60fdc75e86310c86334c61c8aa91bfe2d941cd8e3507ca41cc535924b277e2efc7338295006646f48d5859d2026381c3988af9166e44d4484837d1bea25548228961226e4b3461593652292288c7ef8e631b624c4496d8b0f21f64e6c73c92d91a6a373c48f8fc0a5b7094497792db0519492e4b48d2b1f9a3f3c7e88fd713223f9475e8aa907363304614823f183a30947838b2515f2404c16f91ab0b3a242444b8b37208a258c89b8c2b22923f7c6d89287161e44d44aa92cd26ca288c731931121f64e6c73c92d91a6a445c45688ab2496434c6e7891f1f8144d62a892b91eb150ee1f1839b023e50ec6148c1d067d471e4ae91c726c930e66ff8c3918313a0e1c48e8299970e1c6654c19a0f230641558edc98730f946ff8659187141167df8cf1261d409e2778e029873011c02190731c8e309c6148239183a309461c83c7074e409c65590450232509481a4c39a0e60fcc1fb8047073635d49488145023218c432180490086385472381b5206a4e946138083056a07247718e951e3e30e46d09134a04f0fcc1fb839b1a9601fc0b2907d058a070c16c92651c423cba722cbc91c894b5e1e692bd25230f949484dff8bba37fc2ee92d70a021ec4813903923563652813c5dd204e0c0439982f50e623e8c68186f30f3a0e6c96b8ce722b6380c27b83ab231e50e468b826d1e3a13fc28087b10d5a0ecc1878c1b283a39047ce86310c7218fc68885311cdd39060e181c90736338c7208e209bff37fc3948227009250d26ffced70e4d4b5e81382f50e62340c1808733231e1abc35685dd0de6) (ReplayFast.packedGroup 6 0x2f7e71888811a563f347e7839b255624248228963226e2cdc6e68fd112d23f5c8298aa90e622f7c18087331bea2c3c7d1872725b6155c9978a7f23b62be45b28a6b239230e46cf86c70d86456c50d814919ce3f6c4c88e8119e24d9461585630aca48e49bc53eb9b623f9a5efce310e4e155c997873107362f7c71a905322464faa96dce310e4e174c76b51db8d8a476a5ecc5d31dad38c639891bd19960f946388e3107ee1e7432c8cd30b5e16742da85b30b2649445ec8cef25b649443ce83f71996010c14a91291d42190c16a91bf0c62061c2f085dd22d61d0296dd3bf178e0a3c750836325b60124023828b1bda020c03f8ee31cb232dc08c901f22f233b481a94250c62072493282af0c8636826f6c04704920f940da8ded02320b1c9de52db851e494471a83e519960e6c96d8ed31e7e19c48278ced196a18c472c86431a8936866d08f4e97b341bc83e81c917b2499495482d905aa44a47a782c71bf937b61cd907d036a4b540e1816d1c4237b2718cc7107ca37344b48ccb1d7a1cc48de839b1c623e8c180830d061e4f9c9f48733161e31fc7e689911f9e3f447eb86592556334c48485af0b66164c8228a1b24a2258c89b8fe5185645247ef8f6519de4bc48398c1918e2196466985930e62412c6fa8af9237a0e6c14a91291d42190c1c5863114d639c42ee85d30bbe2ffc5b28a7f20ce4e2260cd3bf051e092475083611e7e011c1458e0d1a7e01fc83e82c5058e49927b2c65919a6164c50d85b30b6a16742d787310e662cdc8258991155237d4587896915f241dc772906f2572365463d907d259a2d9473a81c526ca29ac6478a231b62368c7b28a3d18321acc30793669e7f09241478733051a33cc16c8cd724ca368c83e86b505623cfa718cc710e6246f41cd8e3517be4f7c71893eb225e3b743368e59196a39d42778dbb0a5e393434986eaa0b337f482c4e318bba3e22928c37d05263a82665c3f31995507639884ef0ce2380a96ac3db039206ea76ecbb9177a3b725ecc28f052a2f626a2c02d22a533c64b490450e624b3467884f70e02434c93c8d45196133c64b48c9319e2373a98bc70f262d3b761878edc9947073c69e4e718e6213cc3598e4c98ff0524707821d20d53c563988f150dfa31fa95ac4790a652f665ec92b4a7d71cdc1cd912f190605149f54e3f915a13344554e45a1a64d9a938c5f30bea4682927c701249d367e39890431e264b746cf5115a22a388414351bd84da46f439b92710bba31c476b8726a43b1cdc2948d68a49f1cc4363924ea4e349c47d191bd0e6e177490e8e451c7e0c5411f8ed722a23404393859303fe39c271fc7370bba1cc43798ef70a5e14c473a4e45a37a1cdc722852f0a6239d2722d1bd24e23e8c7228a6b062e2bec1898b2505de2c3c399899112d2373439b85dd243a25547e98fd715522d8c71f8ef719461c3438486f114fe247c76b91511a02220c2c986390bf22cdc6958a1b23ea2a547e68fe519ca249c4b091df226e4b3461593652292398a722c7370bba1cc43798ef70a5e14c473a5271a37a1cdc2ee9271237a1cdc2ee8e451dae1c9a938cc711dae1c9a99dc7370a52507e37c942c9c8b46f439b8e450a5e14c473a50499bfa41cc6578e4700da0f9c1ee90491d7d3df6677822904323df491b941f07aa4cea6abcd5724e139168de87370bba38d41cd942d246238ec37c87310f1a08fc8c28dfb283f454468085931ce147fe6fe91ff195d4c163949305283d492e3868e3e99c34af465551cfa5be473a60dcdfd01d24992781c733023e3a7a686d4371956011c6b75361830a32ba799cc29183a3cca731ca231cc628f49888fdd15164b4c7f69360a51b04ec94651218e6e175c8904c7f8e6246843578f149ceb196496f8cd29e5f052477f4dff844e35ba945c13b251550f696f8cfca68b355481d86069a87350c9a251bda37a50f41e682f51bfe4724a1d51bda37a31c43935437829a50da5ecc1e103be32baa1ed43d239246f46388726a2cb38341bd505982260702783c227237550f6136943d07e61e741fd83f70e6246f439480491bfe0e6c16f8f0720b2155c76b85d30bb6177c8338e8119de424c9df907328760f9471a808122ca46a414a83c720fa3bd460a81c3186a2f6468292651c4209147978e750d6a0d6282cd1bd18e21c9a8efd045204f43fc9d14c718e52012411394349c3f2cdc7e25359822a3a7a734d1d71cd150f6136943d06021ccc7d18731237a1ca40248dff1a060e6c16f8f07224e0f94113808126b241f471d83cb25e24efc77a81c323424ad406e8bd91c421ad47978e1e9aa710c46a98c711ee550f66ff9078a37b37fc8de8727287a0bd481391df20b21e342cf839b1e3d409e1e682f5287541660a681451a7d50f68de943d0bc219649138726a87b196439891bd0e4e340ca1e91a3287237fc3ce943b1c764684338922719a6177c96f51a38f3a38d2a1ec731237a37fc681943d0e6650e483c83e51f4638f48d0543d86020f8468c51ff80da47fa78ac7311e2a1b143988f150dfe380a8ded1bd287a33bc113821d0ef20f9482e86590ba6177c2f091a30ba60f943de85e11a063e8c18082f50f3a1ccc3988e3d23424164398839b19660534676915b204d4166706807f20fa41640e28c2722f632bc3018cbb18fe410a8d1c3e51bfe50ec71a8e3b079a))) (q (q (ReplayFast.packedGroup 6 0x4e0468190e90e4e18f401b838922e61ca48a8859f05021cb43ce813b0cb23a9c1c883af07e60fdc5f28be1272241f25f2c5dd1a02190c9c08d0321d21c9c31e803707120fec8b9872922a2167c1408eb70e5a1e7409d86591d4e0e445f283b7075e0fcc1fb90b1006e1cbc29492e9246e154483a50b1a03a441a618cc3102761c9c01b91672162408c6779083204205bc80b4c3182764074883516f8e62369c8b752e98e5e4ba403c81bb17ee07540e78c31057d45ce39683af26f24e0468190e90e4e4d3468190e90e4e3b0408c92811955358e2b28d629f33357c6568d7f1f3143be2ee8ed6a547167c78f4be5a7020fec397879d0e5a2f94394813b24da194c2f485290c56167c6f68733182e1cc4951872721de1be48b98cb520412f9693685e90a5248ec2cf8ded0e661be491a9172a4eb01d40da4fff9f6247e47ff8d1d20022c748029274a79f0e6c136910ea1d3177487453818bba4e0476b872724de34029c0c5dd0b3e45443948ed70e4e4de41db83af27024f3c8cd876b19a633fc8bc8f9d17ca32629e7d3810bba167c8a887291dae1c9c39683b7075e50d41138081279e00dc8a9934919a54f3e31e93cf271a44a29c0c5dd2485305e37a8c169d3747e493a4c178bd245d26e8c72d02760e6c6e85379876e0ea41d783fb07e60fdc9bc8c15182e08e411e8e9b254a177468052a58e621bcc1c48d030bba1cbc32086430c7a404c393827b0416302c952806d270232bc7618bdb053e2f4415191630e5a04ec83d903320ee06746778f191b7e1d043998d7d0d6a463a8b1c5dd0a6214bc8c98e7523221ca47ce9162a70304140e281b098171c9c1058c0b270232645eb8bf29d374de468185dd21d21c9c01b83fb047a1cc411c8c17182a0edc1d783f307ee1e7474d863f0c72404c9de872d02763b4c396872f0a521bcc2ee92730cda1ab43758da51986153481290390e523e04a1a808118664bcc83e8bf7187632bc3a08041186e39aa769cded0e654ef68b7910f0e593a6e2ee8d00a2df1cc437983890bba43a4393803706d21cb46f687330cda463c7b6916f203a059c0b48e9a9bdb0e5488751298e520204113943522d14de65de8bbb1aa2177476b872724de3402762c20b1bfa47fc0828df09c271cc40858e12a4eb2c3c5828b1924ea2cc47624cf18bba18f468051c1a50247028a3c593228d4946928873699471774651873697cf1cd41fd927a97cb2fc45f282be97eb2fd45f382bea3bf3f34396891f124e477a6adc72708f619046ad4c39830a1cb27c2c72900ee3e145fa8ef4a78334ac7e6892727464f029a7d34f0e55440e399824f060642627e2cfc52205343639b85dd1ded4126587869516214bb69768a929efb1cd409d839106fe3c72755c3911e39452e4b4914a9f733ee459251bd8cba12043094f279e4e1caa8c4c06b231146c6394889921e23ef2670cecd19c14d8639a82ef072a3c8a82dc5df20b5399e49889330e5a399c9b04e31995604740de543582263b0271ac7370e1a4a0a87ac72b041643d26e8c17f00863742777c72f03fe3bba7d4c95512d237347d4536f92aa25a46e6936e981f041460781629f5734ac7e6892727463f046e793ad12aa3eac6e68d2e9ebb09b47ae524fa49e1cc2928c3e31ae93d767ae92511c6a3e8c90e4e359eba1cdc9288e350bba4cea928cf5d0e6e17749288ed70e4d49469288729044e0124a1a50158e6e1bcc80a5251a4a23d74718879b236213fc28087370bba46f46808ed70cb239bc7558727196a00b47665251a36238c467391aea3633d7439b85dd23623b5c39351b19eba1cdc2ee8e31237a46c41c092511d420a54148828f1efa08748244f7d9efa41228d8cf5d0e6e177497c4e89823e3a22724d43323fd46260859188a02b405477b524b8e6e357c9254f5d9c620bd41cd900d1c623d743938641029a39246804ca38bc21774a1d4e4985ea177496b4e59820637c296dc63d1bba18b27aecf5d1c620bd41cd900c9ebb3d740a491bd1c620e047508ce725b615447408cef285e0a3c14a829124a205140a682f507363c5c1fb83f325220e946688e591c9201fc0898ca303754b6e1c08ea1051e0a540a492db246e3a0467793bea5b70f3496d4f5d9c623d740a6863d05ea4b5c36f91b09ebb38c417a8f5d0e4e41048d74f5d9eba31c29adc5d3279d3d7671882f51eba3aa48d74f5d9c620bd48de839b079a3d748ee943b0bba4be27aed2db070246146fd4bd38cf63c6a61ac5571eb14c1604e8f42a5b750cc1c08ea1052a0a3c8ff4d578d5e1ab42b185651aad38c6718873725b619042ee8d00a34719b439952cf8e6215e496752db8e4e4b6c6384bdf9b2a3bda96dc7311c621cdc37992db1f46177477b852f0a6239d296dce310e6e1cc42ee8e35246214bc2988e749c6346f41cd8e310e4e155c96d8bdf07ee468c394804905be0f94113808123ee41cc96a8ef520fa34f40e1828d239209248d4937b260a30d45e98f5ca34738c43938bdf0c821e741fd85570e6246f48d194392392412c72a8ed71b224d6c2ef8ced0b5e16cc6e99067209e32dc6478e811b4633bc68692f180fe46ea5efce310e4e4b6c2ab91bd07362f7c394804905be0f9411380811c0247dc978907d25aa3bd469e81c3051a47241249323260a2f4c06e8f5d9eba38841414bdf9c621c9c5ef85dd1dad) (ReplayFast.packedGroup 6 0x1ccc08f9288a63f2cac5b1931ea6df48dc88f508f8c3a2a5261cc9311266434c61c93b29b9f04ec39550db8a521bd47824bd597aa436a663d2650361355e74a8bcf19e545d632c8cd2a6a31cbc2948ead22693a6639a8e99060632aa822cda521261cca686c6f31a19454e39a8145061e3a4a8bcc73507020bd48185219a43232aa992c59f264937be3658deea3c71cd41c58f2097cb3e743174ec98e52035416d8ec8a6134c241fd872f17ca1cac7ae872ca61328bc5f2872b07f64c2439485dd23c645e444b8909076e0ea41d783f307ee1e74535872f235645442ce8d9520ee1594680863f0c72158c2cf85930c8643bc39391530e663ee45878883132245347e78d21208a258c89b8c2b143645247e88fd51fb228ec7ee891f1f8233bc3968e01166e37344b48aa91b624d448a68fcf1a4241144b19137185645442c98a1b22923f447ea8fd914763f746d885651a0218fc31c85631f72247c7e091ab0b3a36543218b370b3e37344b48aa9038607249bc8e1724061cc457c8a510de619b48ba8d5726221bac53f918f0e0636945458d0323ea331c7f68ea11b9e4f44903908f26de3ea47d58ff512aa289473c8eb526264d4a9a8d07d037a020c66b93511c9629145289311259a1cbc2a88ddf17ed4b364aa92cd1a2e4d945118a37273629cc5468fed17a645bc7748f950bf618040d78a951bf62a849098cd91fea46145878733217e1c0c53f91f5150e373c54e936f1ffd4616375866d0e622bec1c091b7230a389c58e8167184a24c485d8fb3266e2a7474d53518e5e1cb483e807f0ac6159467793511a0645fc6818cdf047a345c398866d1e2945fe655912d0e62463c3798d56a6a30a14019802d26a24efa5e9c4ff17a5454e3968cef023e4bbc6a593791c2e454c3988d030de645fc6ab918ea2ff1cb4881943722fd2fde7c1916ea2ff1cb43998395023e35bc7518f751d2a304c8bf503b9ade3a545e790dca3c70ebc39681c700f241f28bcc3af22f21cb408c905ca6134c2439651539aa2454c81591e297e31c9c01980d11e8d49d69e09364a6131e741fd83af07520edc2ee93090e5e43bc393934d24ea2fc481d8f9119562fdc1138e0123ee32e4680860122064fc47c08c15048e333a93ac227075e45e408c927497e34c241fd872f0f3a17741db83a9075e2fc49ff8bf70de6382c1fd8bf104de32e4984872f0f3a17741db83af07ee089c6808643234e3ba404191f725aa3804783907d0e66070c9f88f81057e305416d8e211c45469e2ee8be50e560fec39783af17e24c241db91a7188e49b48c88f9d2351469e65c8cad1b76335c8d34bf78e6208f41c0826f2316340432191f71c4d4ffe298852f23264ffc8c84bf197e20ebc8fb4bf1a2f243bc393934d250232aa984d0ef0e4e4d349848bf122f22fdc9848bf120761e745f2872b0bba0ebc6108d03047a30547128731286a45dc8bd918e9843177461086431a013086984879d21de1c9c3af83b704de3d5c6108bf10bba0ebc113918b1c561e748778727076e09bc7ab83af07e60fdc99c925d06fa4e44159907c9c5738047158cae97ef01ac655530987f61e745f2872b21de1c9c2ee83b707520ebc113930917ee09bc66f8beb0ed645f465c872f1a02190c1138d03184e08f460a873122c647dc7009177195e47948c78cbb20ce45ec821846d1c4945f67ab8c2123ee38046674beb9a02190c11390ef17d6309c39391f722f92fae13790ef0e4e340432182271eae30848fb917c97ef43bc393934d075e32ac8bc8bf717d641f2667c26f0bba3404321918b044e43bc3938caf00660104667915317ba46fa8f2c72f1eb247948c08caea2fb38046a6917c99bf32e439785290aa23ab437c8ddf195a11cc7c18c311af613dc66f4c318106352483e4cdf8e6208f466f530981363d329acc733195e38449ac4f93953e47e28b7d2df22a1462e31e8d009ac73b442589076981f020483e51958a5246528f4c6431a0147968f2923723d12f968778be4a61b3a849865379838a071c9c8829b054632ba5f2cbe526f21c9c6078d63075245e4036918a981f303c39392811aa1303e607928120e1303e3938be526f2466c39380370712358c1d4820b181e358c8b785dd0e4e00dc1c48f9304160ea45f68caf1d6e190c6804f939ac61c9c1058be526f20edc1d48bbf178645e47c9919b028209c49844be5a2de358c9bc83b707520ebc1fd83f307ee1ca45f2836906ce30c45df917921de42c4393803517862f045df872f0712190c140827f1d86381c5e88c0b1efe441c0358d050cb232ac1228cd3196634542cd8d95254a41dc6838cef1b7d42c62ee8d00986330c485852e98bba489a858c5dd1a0130c63948be506ce0da48b783891ac60ea43218c311d6e0a0487787271816082c0368c0f195d30c601b90ef0e4d2f965f2879d18612f9632c8cd29863167c887872ca2df164c88853fba7f632ba6b1c3891ac54e0608f82270381358e6b187292702424c3964d63a7021e74396813b072a17748b9c6591d4d4e069c08d0321d21c9c2ee8d010c7a00dc1c486390c7e190c39983fb0e5e14a41d7879d0e5a04ec8b98729204a19646b191511d4e167c75b916f0bba340431e93811a0643a439380370c860e241fd872f22e61ca48a8859f1d6e1e74396813b0cb23a9c29483b7075e30c42ee8d010c86)) (q (ReplayFast.packedGroup 6 0x33cc649872908861cd464580a324da02847068bdd0e6230047078cb91b2a48c2679ccf306ca39bc7078cb91b2a48c2737ccb71cde35fc37985312859322e9c3872698ab36943a186ed0dd54b361cd826d2555324e39a926d013e029c05287271c1a1cdc9c3c5dd24013eae39590cf12162d947d5936914d64e1a7b4cfa319ae0cc47b44eeb87ca06d49338eeaa5ff17849134dad9b5a1cda936c72d03da07ac936873507363a4a782c3ed07ca3c12936d26d0e4e4bfc3998bdd1926027c0f681eb1d263a94398866d0e521bcc82585dd19a64b342ce8eb525ba365439586eb1ce231546588f9725be36ec645931c992749b439380a303da079c72f8734a4db07b4877926d01461cd40f38e5ea4db07b40f58e9324da07b45ee91930e6a2be439883950e6637d48778735072a2c3c4408d2b1f9a3f3c3949125112e477c4b1913712d23f447ea8aa9166e28bc39b8b651f12351c6da8a6b1436247c97e8641264a3f6c649927b25321cac484914914764a6c7ee8fa71b6237ec722526d814e07b48778fe30e6d464e0f681eb23261cb493686531a7149b639a85890e660e547494d3983d607b48c9872d1a72029c39a8bdd0e623a4c75283950e6649b47f1866d0e1a4252936c7370bd249b4336862b1c6a166c6ca4fe3a2fa3e6a84ac3e52129388e2208e229a731ca4396919303da07ac32a8d390e663f8c2ce859b24ae2f7439881eb03da464c3968d390e663f8c9ed872903da464c39681e71dbe028c1f28be91eed495e39b85e924ae1c346ca8f0098ab1ca42208c550b7614ec29b8c6f18ea3dca62ac72918aa110464085ba9fc71ca491d87370e5a07b48c9872903ce0f947bb8fe30e4e028c5f4cbe91f3534e639a83951d252fa608c82b7036946ee08f8d57227a46ec5f48d38a50700d40bf8f2aa0c3046483053ed89f64fb28c9c73523261ca4941830d061e383c6ed8726a513060c28d872aa5071cdc39a872d03da07ac0f392830e1a4a243998e99179635ba941c7370bd2464c3948fa3250614bc298916ea3271cd47d180a7014a383490f87370e6642c471a853123254da65e48bc50e56041480e9368a1631cdc2978e34a30318bc3e0862c9bbb19146ee515b8736456a9c8cfa30e6e38d42f493909f4f3e9c6e68d2e9acf07146b353c9a19e3eaa8dfc96919252f765ee873505ee0be4707872705ea43bc39b4bdd83da2f742cf91bf0e52027c3938641235a18b42f093c8a37f2f742cf91749cc734bc731509b8bda426a917c46f245d2f760f581ed242947962c98d9098e7352481a4c038476300a6c5c0351b15485690a87349dbf376c39350b799de08747c751458206451297ec91f0e5a1c9c440912525f93c5e78b90b7190532066408edf18e632c2785c4f71e15458e1118149013e08140fc54159a5650543228882a6a317bc2f8872f20ce4d428bec119257d2fae71a8732a72340fc399525d8b3e45428b9c39505de45ca99cc72b071205ec7bf4d71870235c2715c7b11e1d48c62ee9230994316e465085be9c4b190c680503b8e5a1ccc08f8395220601e4a1b903a9bab3e8c3368dd49c271cc411e8e12a61b0fec83b4ddd9bba18ba5f7c103079a2fbaa01cea128064c3280cd0190e554d6667693969b5b0f846d6515f99de40d282fc7370cda4bda763ce3b079a17745fb5065988a37748324d0fa1a6343c7335167a2ce3b1c82f53cda79a457a69ccd39022a32ba6f5c72b027650329a5c21f2695360e39982ef072a360c3948deb26b23534610c04119f13c969228f249d970b8476550e587123544872536187064d828d4c39107321d02711c5c11ac1405639b85dd202938862cf8593234f0e2401b8eb6a7ff37ec72e5143988e31148c950658a02419292bcfa30cda357c39893531bc930167238c0524ad3bbe3978eef0f06450a667cd5122f13fce39b82f507f63fca8fbccd7257e1cb25fac72907ca02041138e371dea2fd46574f6b87da0f847b54f0b8e56419c7854cdf83fa07e2791c735072a0c04791517f8a52154c81c4e9b8e6a4aac99bcf5d0e5533363678ccca28f19648a34e4f8bca393a666c66119994426396839522113c9e395810702f63c9a805c73304a2402a872c13b21c944360ff910ca7934f2439b4fb398b2315c87893d90e514f0621a85570941339667289311f9e453448589090f0a24ca684cfa51a1150ae292942aa22b09b488a4ef19de21cda6a9cd530e554b5e96b8736a7df4fbc39853e3826e4f8a68dcd1b278149d668d9274a5234a4439b536f8aae4dba7ffc72f0ac641da6f6cded0e692f4e2978bd29bff37fc396528d872a4a32945d28b0e693b7676e8734a85f50bc3974c35986a1cbaa1dd43b0e6d45ae8b58736a85350a4397533186164cc2955d2ab0e693a0e1368e82a17f1ba439b53cfa79e1cd295ec2f92579476e2af91daa187178c86153438bb24d0a847d08f152546165e18bbf1ccd37ee5e48bc51ccd406601b90189f2b33bc0da509f8be2427a6e3cdc70e514d9601c8f489b870fb41f2922097ab3cd45ea8f24a2671c9c067806922653c5e39a8c830efe3c5aa16c7370e6a50b477b87331f46370a911c66d2445345ea1b8dc4a1d71b0c8754bdf97be1cda69cce951aae34e25fbd42d0e6d4b362cf91e2a6a7167c94a90309d6b167c97351358e5e419c89a4fa98472300a944c70d07da) (ReplayFast.packedGroup 6 0x286c394809f1ac61cb476d80b122c23e746e34d6382921cb294bc4f7208615ec380868ea7834ac450d93c113224da448f8ce4a6d34da494b53c1a78234b42a991df1a42225c6b18c7923a2325c29284b11bb9325e7409067192e50528e8cc790aa63d647ad84ff096237726b1cd630a4e14948e84d639ac639ba9e0c8991a42477a63cc5530a4e31e47ad84a90c8a4f02785c72b0aa23c2a962cfd525894a5e94b8fe518554c769588a1b0b2644429d5cc2b252d4b1696292969fcb258c89b511985be45a2958d2b1123e3392958d2b122323f947ed89931cbe258c9d58737263a1cd2737c8971a42477a98ed3ad0e5932e66908fcca757477c69590ef11054eb60a481ff07f650c4795d0690e52196484c52b1932244647f24e5f92d2373472f4eeb847e3a8288cc9691fa237347eb53699fa2258c7ea4e2f8e5222648788e72a34733944aa8fd112c23f52715ce2b0e55373e7ae8dcea36b46d40c781912751300e7668c029e0b3c141f491a2a7c34e6c9898e5d1bf634ca679c38919e53eae1ef92449827304c6f84ce38732338a5eacf5317a948f6801923ca2d31ca4040821f180e45a26ecc2ab1a7e35446ec4f5398523d4a906c731241a13c43498f12a0ab4c2499d53c999de087483b4f898bba3e22731cbc7177e07fc6fe806d1d7d35b6396821d029235b2995c70126554e5639a8395255530be32a86349e23373496c4d8198f236028b8cb25164e1afc8b88d0f0e563ec6867872ca3a7474c9cd52518e6e0f341789250a6274e6c98992eb1f61506639b83cd283138ae7158f10a55b1cd409d8f22a11b37546864da984163862910c737243a1f149104e1d9abe1cda876d0ed1c39415e39884f120ad3bc639886c71ce135b63968733072a35b28e6c8ad115647848e6929c9ab32cdc39a873716ca356485282f51de14c5e3678565262d34be1e6943aa5334f746818604a37f14c47744cf3a0e23c72962d13718553b663988c091db245ec9625411a8223b5a8dec61b23794bf639983011ad935d671c879d1ae9464e39a92cd0f3a4f3a90cc59f2359450632c9140a03f3e7432c933ca5074a0c395526787da499a960d2c10e693f7e5de8bb70e6e0c246a04d6d8e5a1ccc7518d6d184646ea831c30b20c53f767ee8fdf25d628ea7e0cd2b1f81363e0598cf8984f1cd41c48f1e983b307461382c2a4db249c9d1516799da49da7abc26f1ead3a5637a83e90e6619b478250dd9aae437474a4f479e8e3adc8b35321a6421c9a8abcfa30cda351a926d24d0e6142b632090ac9cbf25d44c44dc58b3e3712687d2791a1d426684c8e5f17ba1cc48ab866d24da1cd42c2872d1b1e07b40f586f3270e334c2ee87270b3e167405180a11b2a2f7c3758e0d0d223c848c7927d1a0635ec80f8d3f2431397e72f809f22ae4e1c3934fe392aa37347d74e5fa2ae397c87787269cbf07b4395909922ae1ca439a8bdd0e621cb4336926d0b0a028c05086f30bba45d42ce8eb51c1a2f7a8abc72d03da079c8ab87270146028439b87351c1a397a8abc7350e6e1cb40f69157014e02947068fe299271904716c47b0941455e669926d0b4a29142d78a2f0b26286c59b859d0b5a42642c288970e52247c6728fd122ae477c4b18fd51c5a1cd46498b0f16ca1cdc5ee87311bea363c8c98af903da079c55492271a8e0c3c1868e0f25fa257c7598fdb1fc233cc95c91bf12d225546e692991a6a45246978da899e7247c6728963112e1ca497e895f1d661cb439b83e51c72351c7d1859314362cdc2ce859f161e2d946fa85df19da0f2c5358db119e60f9429d9067211a41bc39582bd255a3df46178399272933ce8df93ed253241cc8a48cf29c5b1784320863099271cb40f681eb0e6a1cdc1ca83011d2542660f381eb24da363c39a87330e5a42643968e8917c22f2a936c1eb03ce49b464987330e5a3a245f087351797487c5e58d6ea85b190c2ee863099171b643184c939926225c6908fcd1f9e3f443948b370e6a2f743988df524da3e8c8c98a7f15f207b40f581e703ca1cb48ef89631faa322c39b8b6506020c3c1868b0f1c1e2aa439392fd12be3acc320942d14363f6c91392ff19a639542cf8ced07ca38e471d8a6b1c5a14ec29c91bf28564fb44b49073253225546e68bff2292398a716c7310e4e1cdc53588971a423f347e791df12c61ca497e895f1d663f447ea8fdb0c8222045878b65123e1cb459b87351bea2be471693c909d613ec93e90891b454f269e4905524aa3eac2a993e122913eae39391251102315c82a92550aa63eaa9e4c72d0e6237d49e48e2f259e4da29e4c729224a225c3988bff1c5e15e49e44e639a6a398a716c7270c821ca439a86b30d6250e47178e2d0e564464775838925623e940b38f2aa79334847e68fcf23be258c4af8eb31fa23f547ed8af90e623db48d084f127924eb49d5542da2c21c9a966d2cd0e694f2648f872d0e56242c9e44cf394764d9a645c72d19261cd49368bdd03da07ac64580a301423834679942d19721cc4394931d0e6a32dc396835f1cde311473a531d9e3a167c6694cb999261ca465c8c47188a39d265ccc8b24da02847078735014638345ee873119723654918542d8e6a028c93680a11c1a2f7439890850b3a166c6ca923099e71cd464580a324da0284706872d19261ca45ee873103da07ac0f38e150886))))) (q (q (q (ReplayFast.packedGroup 6 0x4a3e1ca928e9b7f36fc39992210c822f9470a91811aca05fc0bd8bf49acb334c8d68dbf0e66488409d8cef1c2a35946c98ea519ae16dc600836506ce3ddc7b58f79079a1cc2600ce1519de04ec6c986410c5a460c6df873324420e242a9847b1a0a3e141fd8be718020c349f151efa3de356a7c2c5db1ba63dfa6dfc13b0c822f948d691810e6e1ca46778e151b7e0f847c2817b203a38dc1258c1d00fa4a149ab8e330e69341601b8fa5264138ce7198d509b1f02bc6c751079f464b9a605c5a70b5618ba703cd5125cd436e39b866d21b53f0e9ba8b371f853a66394807701b20b6c77a4c759aa20dea6b9c64519de38546b984a1094e1ca406b809f19f14ad63388db8a7c704dc6778cdf27c6426425787289913322495a4da1833e070287ac73526120bd49a9862a9c8f0fb47008e469a5f34bc39b50718e5632ac83890f4a7ff34d496c8a1b267e4ffc67b4d11844e3442708c7311c2236829c9c727006e0e248d39393050131be2ee86ea9ebf25a46e68f5e97d3035c6494ebd9d7a4f4a8e3cdcd238d46e68dc8fc49dbf25c49edcdcd253d44ee4aa913a97d73e8c1778beaa4af3aec53f8a869c6b0bd49c85095a07606d2793c72b07063c9a69ccef917ee0fb46c14e459f3a3bca7d3d1e11ccd4a6e2cf8f9d0c5537662cf86430c5947ae83e872c9bcf0f940408de7034647aa8efca2323bd38b62a98e2ca68b082c0858383206704ec8194f459e0e1cb26a6c7271a9a32bc7a28cbb268939e65128e78a18731246268c4f1f32340c6bf872d2612340432183e520961cc417a90c30702321495e91c91bb21c9a981c383260547662f085dd1eed479e7d1866d1d26479c39a503da07a1cda765c3e71d954a1e1ca92869873053c39650378e5604ec1c49036a2e7506c97592d29bbb4f549bb5311a7a64c44975d2eb146d4776397821d01423e1a775c28f1dd52f3e81d8e88a2171cb40a4910b179e496270bd3791c2d308639480d11841368639882ef1e714c2e98a87309a5734ac987891f1f81355635990431aaa11e49854cc5998a4992980d2d91cce4dda89dd3bb1b9a4a7a847d1f9211e2a7263ec729112e44947de511ba74643fc69050d99a3a436488d4c7ba6ee43fc69a4bcd8e52089c5e6530b8e02181aa0ac72d0cda1cdca0a80831e0e4c2a99bc735279e4cda985d30b209e50543368fa318f61ca432c94152616413c63e859f0c5531ee3968c7b0106047c39a83950e6e0f846f6872b1f2a4c347ef530b8e521a64338869726163e8c336913b0e6a4c046d091dca61719649854da18e6e1cbc39a826d1b420d8c6ee4da18e6a09b43978c270e563d7439651dd8e52196434b86990e6a1ca433687370ce24c2c8ee826d177a2ee439a8d170e594c2e62292df261547763368fa31966350289dc7350cda1cdc7d183fb26020f8468c87370e6a0fec15582a922763a4a785c72b0d8e3c2a980c3950e5939862ab8e609bbb1cd49478dcf0e5949ee7d69136a82b5054394865924f6167c669527b8cda1cdc1f0873524f650541fd872f123e1cb433887290cb2264455483f707e6225c65c8ddd166e2d947d193010bc20aa415591dd2392334c712916f14d650dc50d872711063e0c78f8da1252a45ca6d0cded06fa4ac44aa8dcd023e2be439589091f9e3d7469093d512d24e9472f8a2f12ba4ea461592bb12e2452494f8db1144628dc9888fe9240e36846778ee50b4e29149cd8c3923b13686396811f1ade4bbc0da8e1526f2072493282b5055e368477153018cda49eca0a891f0e5a19c439488971f461cdc1f087350cb20fec4c8872f15520fdc1f98cb9166e2d946698e750b263e0c2ef8a1b12aa3734928811f1dae37b48b58fcf15f21c9c441872b121229ac9588fc11eba34844b49137274a28bc4ae89711856480c7f092bb253e36c49e98a23146e4e6c5398a8d1fda481c9808c39a67e4b649bb8c391a6949ee6ee87350cda1cdc7d183e124f6377439a866d0e6e4a6c1558d5122a61cb294dc66d0e6e0f847d18d18a4f7320c68c82a9055650dc3964fe59f824dda737cced1dad5056849872c9fbf1cd439b8fdf1b5a3a4c1559436a6631cdc9988d3f28313c2e2178f0a9c571b1c27b843318ce38aa6eec735072a1cb264bc6530bd618aa8e8d1e3065e4b0279bcf350f1a3cda63cc9691b9a45864b894269ac7177439b83cd19453486690930f123e4f527d8cfbf26fe3ec448452c59fa64b129d5cfb51f5a3f5489b93aaa11b423439b4c558cda3152739ccb91ce54c4652993109cf7294c73d52d394a64b4a7eeca511cf548e691c8fdca6d348e451e5149a2923f728efd1491479339667289609fa333947e84fcf9f9e25827d6cfcf12c53ed67e78fd0a22f445c7da4d35a22e34d27dfd11712bd34ae6958fbe9f9b34ac7e64d219a423efa94bc6c7252d46ee8dd872ca07701fc81d4f2f829e3cba679ccf30e69333e66787349a37346c7d64d539aa61c9a911d2230e6d34366868736a1b7436c39b4ecb844a3b2a95bd2b70e6d4d2e9a58728a0cb311c8325231a4621cda607c3ed181d35d639b83e5055635d2773ccef0106030477350eda1da1c9a98ecd750e6d4fb633893eca51b4a3439a51e5a3ca1cb498e8737275a1cd28f2d1e5110626446958fcd1f9e477c9b453c18cb242628f2d2b1143619148f293c1263a1cdc39a83fb2562) (q (ReplayFast.packedGroup 6 0xf949be904f195a419c65b8f89029a0524a178f9a9f1332dc2a88f890f521cd43938e151e823e6c5d98f58a1532be458790a9240e290c52290a5054e4e9a82dc13b071200dc2ee942d24ba469c13f8d03241e416a8b6c73502760e243808cb51f06354404192ab26ba3dfc8b684f726f94d760b3935c9e833d0487a925d23c648329bec4731f0635249be4f0b9f1249749734de78e4e1cd4394934d22fa379c9408e0c9bcf34fc6f34e9b8e6a09b474d53f59c1a0c3c04d806b27e931a639a87331d2e0e541808c3902760524395942f1fbd31966fd93b29e23220c7e093771e21416e6588cbd203a3dfa8ecc73523b2385482d8c6518d2319c63188ad12663c2c21f84411c561c9c48f8729044e314c6288f0d161e1ccc09d93d71d9e264451788831f9a1c9c717889922363eb48d88bcd1d663ed47ea8c2b1fb23f846fa863d0b26503c363890b166e49d49fe941b26b63bcc5548f9d24ee459c2ee8cb716ca333c57c94209e173d74966872aa0b71c048ec87332096416c78587271c2a3ae417a8f8924ee4be47224eb991063f347da91d90e661c9c9ad891f124e433c9d18fad1faa04ec59b8a6b1d6215ec3808df5161e385457c924f12163f049bf8eb315523ae42c991749d731ca444c8c711de643c411393d7145e3e7475c8ecf132249dc7ec92750bba3e247f093fd16ca3e8c6d88be89e171cac785924f209e0bd494b8f89201d3c8e84c901a9c5738ac39551d98e6a0f8c3938e150602476493b8f9d0f523bca617c5d3185d43868708f229bbb1cac48490d31bb937167978735072a0c046e285291fbd37167978dc50e6a413474b50578e6219c482b4c5da62629ca864c92722352fa690793669dbf25a476f4bcd9f7e43fc9bf4c79997249ec75c90cf12123efc63c4e9b9d361cd2797c7331e5e1cdc29492209e5f1cd46e285531e5e0fec7408f5b18be14946768ed69e5f1cd479786590e523e7487787331b8a154c70a93f3179a089c5f490c918ba333c398904b25723d6c1f2920905520c347bb4ccf85ea333c15590289e5f1cd47978c5f0c8243bc3998dc50aa64ca4398904b25723d6c1f28c3921de426410e91c903f2069498e4f2f8e661904877847b0aa63854994873120963cbc95c92bf1966317422187790232324c99087291f36035c18691ee9e5f190487793290e620f9423d8dc50aa63cbc77f9099043a07e40ff932118ba363c23d85531b8a3bfc797821d03f207fc9908fa518ba356c1f28e150b3e3d0c66a8cb519f6349c2518d3f27e61ca266accd525bd363e6c7863322ae50ac676532985ea4d4c6c79028a57f4ae422192bf0e51305e2948c169d734dfc63c4dc59b8a149c2928e151dae39d432092df19da1ca43178c5d01022fa475c4ca7994e4ca276ac97127b533e69cd8e7a9d7b4ff475e531194464c4276fd37f1dbd38169bf93ba9a0b484c6ac516192ba4582787cc6718c63c3a74dc39b1d354c469b4931098c31cdc898933aa3733fd48dc4dc59b8a1cdc63083e5095e1cd42a98d050a7605241fd909925fe38140d2931c9a0b341463084ab19f21cac2cd8cfb1ba531866308dc50e6e33e439a83fb029216c484c872901023b52630ccf91a0a3184395942909fe33b43208d009b8b33e46e284ab213e33bc39a8ea91c2a35bc3998d05095e158c2b285dd18c2357c39592610e6213dc37a903d232a421c64552618b3643d49304dc59b8a488439487351d5238546ff87329b8b33e439a93090b3e45e439886410aa6341437a872b09ee1ca467c8ea9261237143998c6119de02041f281b523d6335c6a492b51b023402843c7310cda191c31d90871b4a1b0c7894ed58e520f9476d819b20f93a5e39a83011d2d33e63208d050e5633e425384ab1daa33ec8c187350c8237242ed93ad1ba5460e39b85dd1b9133e667c87291a0a1cac23d855323061cc438084f71a92325267cd1ad0e6d325604083e520f9460e3948d050e5633bc70a8ed72306176c6e98bdd192a33e462e8be89a0b34142c98dbf095e334a6dfc6411b7e11ec6828d731a16375c2b58be50aa638543178ca91f1535ce2a98c5f085a35cca144c958c8218bc6548be51b7e154c70a8d0b1bae15ac7c5cf8b1de632546ad4d05a39234126c7c5e10c65341639a8e151a0a363c2578641094e3b542558cfb19de04ec6b7873324420f943999221027650b491385db275a374c692931c99ab413ca154d8f9a0a19046df847b19de154c70a8d8f26423174685844919aa342428491990e6a16c4a14813b19de504484c8cdea333154c23d8e1519de34146c7932118ba19046df8d0b1bae15ac6ad8c9519a632a47c54d059a0a1cd25f4c6410aa62fa48cc51efa33633e2682c3890276154c23d8d050c8233bc70a91ef094e12bc2558e2d1daa33ec6b78be70b3e3adc13f8d0318ba1ccc91083890276489c2ed8d930e621c049f793bf041614349414d938e66488417a8d6297cf19043174dbf98ca318c71651efa3de36fc2cf87290712154c23d8d0519de38545f383890aa611ec6828dbf0b3e3adc630813b0c823e74318928f1b2605fc67793be97cf2f9c0bd933d1d852f9e09d838917ce31842cf8d931dad47be8778736a67b01dc99e91ef1de92f9e2cf928e9b271ccc67685df0712154c23d8d0519de38546c98cd717ce413c6dc8f7e97cf1cc417a8be71f09) (ReplayFast.packedGroup 6 0x4f7439987350e62361c39b904b20824ae4659908b055634fc7068eaf03523de2820d041112e32e4a1187351eba1ccc9ee8731166e412c9278a1b145e1c0439b83e51b0e37d427b8af9230e4794587855116ca264448f8927223649ec615914925764c346598aa914d636c49be9067195a3bfc9f68cef20e64d9a845c73707ca1cd48458e391c1a01fc0d1907ca61b1cd46c38737261a1cd439b83e51c1a35d403f81a320f94c3683c8d3f1d5e06a47bc50418e6e361c8c393f30e6e1cd49a68d3f0e6e4fd483c4d878e6e508c6c3873327ba1cc41f284f70aa21c0482591750b3a4ae49be91349b0f1cdc39a879d230e1ca49a693f31a7e1cdca1d81a319294f7639b873505ea4f741f28d86a7bb1cd48c3873728464f747ae8a2f0aa2247c1f289691552410450d91e5161e1ccc5b2899122ea166c2ce8b37257244d481c930d204a312c2ef8f830aca39bc68084a5095a220c31c863f115a225c73990271f7a3ee488d8a2318f24da451b914925a64bac6cb9011242633647fa8fc5165e2c748db8afb09ee1c049be4d97946e4e6c6738f0f277d4f7639a8737230e1ca49a682f525ad41068dd87370e6a0bd48c38729269a4b5aa11d4230e6e1cd4395904106024f72a11d0410e6a1cdc18083e10e5604ec8c38729269a508a9eecded25fb167c8ba54238e560e2439b940d203234fca114d25964a2c9c868834f276535be70a8d6e9bc747548eb8de2a083461c39a872b0276410439b8d250cb2334c2cf92ab25fa340c9ee85e11b2d4bf6485914d20824bf439887331cda19646698d2d1f5a1cd4395813b230e00dc1c48d250b3e4aac1cc8b650e6e371466e8a1b166e2aa47be9107145e4d3c3808df515f22c3c7da90cf132229fc90793a91b9a381c99c8a6b112e39745e68cf4a7531cac5498a95219a4ea41098ed899bb1cc432c872b006e1c042bd85931ac2168466e924c9a4b1cd43958389230e00dc820813b0e6e1e748dd91750cb2167c61383e5281a34941058ed526723dfc0d081a719464bfc0b381690382340403c8643272539b639591930e6d37166e291e6a5fb3ca48c351bb8b2645d26d5cdc523cd41068c387290e6e1cd4395813b20820e247035041a30e1ca439b93f30e6a1cac09d879d269a34fc76a4e078e564a0480c8e069b2f34948934ed59a4a50ea5e6cd2126fe247c9ea51cd91321ca48e991cd2735409e7e68927204e3ef45e68ed499c70f9c67150518e621c0496e904320a1461e39385530e6a461c3998d97208214a46d5935119de40fc1f4903b1d1141068c387370e4e41048c390930e65410639490410a4a149c73a50418e6a1ccc18083e1072a047c7ba8553208240e48dd4d978e6a461c39983950e4e154c395813b1b2e0e2497e85291b5633bc73683e9023e3e546ab8e9d00fe40ec6578305243e3ccc9158d511ff54bf68c3873325fa149429390931cea1ca297ec7370e4e461c39587350e660e5409d85531eb633bc97e4d97a30e1ccc39385932126365c3945187a30e1cdc2949220a39b473469951878e4e461c320847b1cc23b5c2ef85db2269461e393864108f61cac39a83890276461c3988701213a4c242ee921925323c7284ec735213a461c82b87311322220448f890b1f823f3449390270e56433c76f8df51f5a4dfc7598fb51faa30ac7ec8a1b229229ac6d8838902762d945548b3721f62c3c947859f22ea3d1439451878e4e43bc39a82f50e4e47246974f4581023d1284ec7270aa619146ad847b18d6427439a82f50e4e164c6b19186a13b1c9c23d86450e6242749958c872085415e39a8f5d20ae1cdc2949220a0af464c395509d8e621c9c84e847b20ae344aa1cc731287239328fed0d324f247f2808ca7f20223f7454552eb94fe3fac5458a6b26213f767ee92eb1cf543ee57c8a2f14fe288c7b98a37151643ec7f5939b240e2be43988ce718b643e48a791b89ee728bc9fe8c66a1af0c6486b51d3944a28dc8e94f9fa82e3e7a973c97f039625f2787cbc9178e4a8262dcc5118a63c3262ccc5918b63c32673cbbf17824a828ecd1d923ce1cd439b85291d51318e39987371df240fc1f68f7498cf4f4ca0b9310a3cf47648f350b9a0ce42e466b81b4a3cf1cdc29491e71a19409e8138d2aa3fb47f47334e078e6a4d347068e06a14736c49888fe9240e428a872c30121c947668ec844123b2319c63187270e52339c78787270e521cd49a692e701360aac0358f4ca5cf1cd470692e727e63542787c72b0aa213dc7878f730e6a0e2c62f84ff269a412c6568cb51c1a40c48be8d5099cf47646338c630e66339c634873299cf1cac2a88f7319ce3a5a634c73507124ab28ecd1d918d2379c22187a9123e3c2c39a82f51f46412c95c87010e4e0f948af83e50e6a0c3c7d1904b25721c0439380371e4645b465684f11a9e3a6c2a89067245242f47708cd7196233bc23c8c729d371cd42788d4f11063f3449390cf274649ec3938f23132230ac09d830f05ea3e8c380890b1f823b7c82d8e9b14fe174c6aa8d511a4a35d26aac70125564f746818d551ed93a6e5b28e9b145e286c5118a370e4e47948a492bb22e61cd417a83011bea2cdc535931115163fb455490a8a2bf1cac2a884f7259e4df46569067245242f466b8cb1275a11e47708d4922bd3c2e6348de71e161cac27b85512096110c95c87350e02))) (q (q (ReplayFast.packedGroup 6 0x3e426a1d04b0ba61c041c484f70aa2194c39493171a864f2c6408c9f0ac63c54681940324de174464490fca10b42142df8ca10c6a454c9558e93193a18fc1388d51196a3c8c8338eff27ea33bc2c48653182e1cdc394856320da329c7b48d4aa15b406c85685250a4e50f2856d0ad18da22649d688831e5e2c3c80d85890ca6428c80d8c170e6e167c8bc8af91212453485688831a563eb49d690f118da22647df8eb3161e2cdc5b28df514364ac4554822714d63aec4b489711b2e50c44c850a3a10a2424535901b1d76305c39b915316ca37d455490a3199e2be2851cd2b21e23efc4b48971044e45347d68eb3269a2cdc50d92b11b2e26440a493f51d25365e5178a1b185645249ed8a231b2e428a7c8c59b1f46383465a92df20ce3c6c66b8f9098db31b46238c45287a406a636d01b262e4eb49a68f2f09ee16243298c170e6e174c82592351a86413c8338f1b19ae089c7c88c6d210a16e46508c2f1d261a6c31f904d0ac612b47474c6da03648d4827904b0b3e4d4c63690309f23383403d806b036a0ec47c84c6d9bde13dc2a885890e02174c91a8d4324fa4b3c8338f1b0d2646f463653ad8e524eb4293852525be45d29d6d01b182e1cdc9d6901b1e5e31e460b87370ca616242cf908522a6354465a93e12096419a9f0c5511eb131e680d8729112e42b44418909161e2cdc60b8b650e6e2aa48bc8a6b209648d463c8c47287931e6833901b1d761c0457c89691a5613dc6fa8a1b2562350c8278f1b09f64b3c48f93d927aa31e48a493e1275a26429f0cd2b1f7e25c45178a1b27b6288c8518a3727c1327e3948c9f1ca6120477150ad9e5e13dc2a8901b215a1ca47288bf9245e413c38085d308f619048258d43193614cc8338f1b09f64c1c2188ce897f31ca429292b917f246aa728c5010b3a3942856c4f70aa2406c60b87370e0211ec82590ad0b3a4ae46a48c94a0371cd480d93e506021cdc2948fa31ad14f969f285290e66406c39a93dd029217749109055061e0c3410e913f1c1e07fc0fc513fa0361cd439993e50a52488417a87311f461be42ee913f0e1241549ee81490e4e154c874847b0c8248646ad857918d638246438cb120a213d46a48c0f25821ca494c87270e6213dc2a8913f1ab650e48ed870321d54f9639b93e527ba406c39a830d061e383c3ce821d029241aa9f2d01b0e6a1cdc17a873127ca13dc393855307ca4f7410e87331f461c04825864108f6398495c937d20ce50ac6564cdf8cb242629f2c72b0e6e4f7410e901b0e6a1e740a493e50cb2426466f53e5a7ba1cd439587370292406c3ce830d061e4f94394501ba0363c1439a93dd029207fc9a3906927821ca280dc72721de3c1439a93dd02921cdc80d872708f6351c3208e610e6a42e4380873709ee154478293dd0292412c95c8d491ef2069464a8f2aa0373a5c3994d47a7ba1cac7828d470cb242648534d479e0a1cac9ee87291a8e027c80d4d478e4e3c143958d471d6a46b26a3c7291e0a1cd439593dd02921cdc6a382a920c24f92782d0b90e6a4f741fd87370dea14a478281e920764f7439a83fb0e6e14a4910503b8e6640ec74450b98e6242e49a99175207d42e69ee8735043a42e439983e920763a2285cc73521724c242949220a07f42e49ee821d0a521cc45ee8735207e370c69c93531b061cd49ee87311a724d4c85c85290e523b2c10e808117ba40fc764814924423b6c8b181fb07024d346698f9d1b8e4ed41c88cd1279a50140818f34a76b1cd49ee81491d25360e6c193b5244934e685c85291b86177437c873527ba1ca4765903f01021cc410e8bdd26120fd482a8d391a021ccc8c592250c864e0494d8e169d970e64765503fa17243bc39350b9a7ba1cc47f98734a7bb1cd49ee85292172177481f93610aa245fc1f49039179d309e85d834927a14d869ee873526c242e4395813b072a309a9b0d0b921261ca28bfd3dd0e6a45fc9b0866d217250bc28084ff0a5235fc9a8930925ed45fe9b090b90e6a1cac09d917f1ade47648f386591d2e4e5486d859f0d3e1a742dc51d9a59a1caa6b7d3dd26c242e4294872901023c1c918517fa7ba4d842948735261248c28f3c735027642e49ee91e722fe35ba9b0d36121721cd49ee852924424c249a853618e621cd4395813b21724d849ee87350a524c249104f2f9e5e476285cd0b927ba508ca17850109fe154439985290e6a1be4630913126120f94861925d226a45e491984730e6213dc61850b9a1724f742948ec10dea1ccc3368c6f1e0a417c74a91870e5600dc39a83890276508c91885dd0cb24c246e2925d285a4224140907f265a340c82d85d11ac216ec75a8691061e3db48b684f125bd42e676093dd0e6614a439591932461417e67893dc9d2b3ca48c34ec1a30e3ca43985423a84615443948081044e1ccc9ee85290e6a3ab476086f509ee3a5482f90c326fa44d2760d3dd0a52461c3948081044e1ccc39a8731244217746e1930905ea4d4c754862b1d26407c0b78ec0a0bf14a47568e9509ee417c2f885ef2171508e39994230e6a1cac09d91870e524f74294923126120e2470354238e623ca48c35351872a3aa49a8903f1d25309e29485dd24ba40fc61353dda7ba047c39b83e12846361c7c1c55122ea166c2ce92b9207244d47c18083036941062f092f89b0f4f748498728a7bb) (ReplayFast.packedGroup 6 0x4d969b28726a6834d047cf524ba4961cda7d8cfb122753d9e7b38734a6674ccc39b4c7b98f61cb27d8ce731f614eee739891f1f7a3ec49dd872ca22f3f647fb52c598564b147fb53bba77643fc88b50218ca64b7c315528b8e66424c3964cc1910224247e0896912aa3302869ca2f21a63e7a793c9550e5a22047e6891f192e257444b8c7d22754e662f293989ce739cc3964e358e6e43bc393539d8e5a1ccc1f4811f273a43727f2c72d123e3f927b6d0cd23f54a369468b0e984b22043938729112e449469a4f5b923e1cb43938729224a3d6a89dd13b219e3e0a7f2d0cf1fc949be39b870d0cda1bcc2eb90bea1f3339c62d90f8a04b3efc4b84edf9dbe4352977c21d25dd48169028af8a39b42649534e659f46367a82ecbbf178e41743bc933499834b647d38cc11cc93d6e440889718fa31ea727c7270aae4cba8e7c7270c82473c39785311c9e3d6a871c21d20e54826397920921c54b2e66b81b49f4f25544b48dcd1f4d399648488810e4e37747324fa79f4e4b62925cd9524954d0e1f4905c9c870874721539d87d2087408f81c72739384639883811c213e0e4aa8909222e373494f4cf7950e339c9b5521da67e487467b4f67a61245e2884c73522121cc4786872698233f3c7ea50ada15a484a884d0ef0e4d3ce66168f38a6671bbc9995055a5b239e267bc8810e4e1ca444b8cf698fb220463e8726a6032554866931925ce4c027d7ce671f5d319e5178c2b2576319c973929e9e1b1cdc1f283cd23924c72631cc632005474e8e98a72a39f17748e7514582a245128ded1bd1e194e1e9c387bb23594c7e597931e99ef449467b4c639ebe4cfa7cfca2f1f3e33da91dd1b71ff237d45884e659cca34d2902cd9b24094dce8fd8f93219a4dcc800531fa36e4c7a91ad24502c54ae67e48d289d5337cc859533b82d23a4a936cf0725261cd2755c73506fa3aaa687cd0f24d935e604f8d78992f325c6955353912e348a7d3d3771f4e31ea90ecdfb254142b68a790b29e0f406c78387350ba642b4398921d215a1cc49a98f28a43b1cdc90e85291f464cec7548733070249741ca8f1ea6a7406c78386550e6a174c9a9862b07f6166c2ce92b924694d4e85687310e6a3c1c17a9353203648ec8bc827125ad3c1e80d85d31e0e4cec39a901b215a1cc463187290ba63c1c82a934d05ea4b5a631d01b0ca642b439885d30e6a0bd49a9862a9e0f42b439a87330e620bbc7838737072a0e042948c629e0f1ccc783872898c7406c32987350ba63aa47534f0781023c1a64bd0ff24d9305e9878d30a7472a1c62d936a9ce7348487f8e729b333fe48db8d9b161d34ee5818d3a9fef28bc7f09417229136be54e8daea00f401c5964d1d9a3a3fda8dbd1b71fed34ee8db8b1e9fb72a345514feb95163faa7ebca8b15453ed67da8fd69fa73f4c7eb4fd59f6a3f527e8cfd11fa93ff65b18ffc9f972d8c7e54fc996c63f229bacb651ff947e65b28fcaa61f2d947e44fa19f4233948a689271f824c3c4ae8eb318564aec9e98a8b1542484c8db8b1d12e24a7c5118a37273629cc5438a9d23f22c0c58c8b311cfa4dd47e88fd51fb645246d88fe7240e3fe46db8d3b1b322e3a68bcd170e69338e1148ce2a51f4a3c39a5303a6061cc25f5c2f517d54abe957872ea2c70fd48b14f379e6e1cc288bcfbf222d451617991449d7b3af47b94fbf9a563efa739ce7327454e466d88fe8984f309c1a390baa15b406c9ad90ad0e6937be6f78f1ea15b42b49c890930e654e4639490ad0e660e5480d93910e5242b43998301182e325c8ba53918e6e14a437a85e924764e4475483e9192e047c74f872b18c64f248848d5718223d9c6574c178e5642b43998729023e0f8c60b83fb1f05305e74b90ad0e660f8c08f872b0e5205247c150ada15a406c60b8737232642b47ae872a992f167c6f64cc9a406332484850ada15a1cac1c4813b2036194c60b87370ba6325c1ca83011d4d325e80d85d30e0242b43958c9714d6286c95890ad1216453480d85d31dae220c6958fad226e1cac60b873726864b2c4c88c2b229236c411390f112d22c3c75d90cf145e2d94554891f1f823b7c5119311146e3fa48e684f10ce2149465b90ad26864d34395901b182e1cdc96585d31dae1c0401b813b0ca64c5c92e8631204a49bc80986430c7218fc6d38d03184a3db471a8f272516491c8108ea523364f2c8998d4ca39b22648e68a73151a2a849098fef1a6647e459b90d8992f50f4680852708e6325c67d859f24de340c30692b29a67247c4b490cf1a6648f499f8f0f19ce4efa9a1d01b0ba61c043958389027616243298c170e6e1ca498b934324ba39d4318926f0a4a19c427886390c7e340c6d5879d07f63a9c8128ea51b4e368c7b68c8d063e4f1c8cf4daba03616243298c170e6e36ac8bc90891eda41b42dd50ada03642b42928527287942b680d8c170e6e42b41fd8ead226a325c82784f7209645d465690671e3647dc3945135a036305c39b90ad07f6166c91a87290aa21c0427b913520ce11cc6a48c94a26b15447ac52359d5a48d489a50ada036305c39b90ad072a0c047ef50d3a1a64ffa856d01b215a1494293943ca15b42b409d8f2f0aa2406c2c48653182e1cdc2e9904b210a0e2409d8f2f09ee406c2c48653182e1cdc2cf859d1d6a45e484491071a9e16ec6a1934d044e)) (q (ReplayFast.packedGroup 6 0x4e0c7d1830d0796066448f8c972142509c7ec8ff71cb6264494f8f731b6250d465d91851ab20d7c1b68d8b155224249038fc11fea3d7c87f4d599b9a25544408c9721424a7c39a8d6d0e6237d457c8a7f1552481c6ac8ff5242643fc859930119d63f048d492ab121150d6a1a8a7f263642cc6824e5b8292396a9bdc73507ca4e14040872b206e0e2409d937b05560aa469f8d5119e600bc9ae8f7ea6f71cac040822725aa32541f28e3926f64e0c1e5819905c20b6c79253ab8e4e177476b520987ca447c904819905520c341e1511da4823a92682cff115523412892c8810e4e1ca489288971ce63f3488e899127563eb489b8c2b1b9a25a4397872d20362554850929f24720f9482e8d6d0e6237d457c8a7f0e6a1904966936f24aa3d748fe91cf14d63dcc6d891c50e5222043939125112e39cc850929f1fae2a1c8e98f5b25b147167f891c515f23fc46b687311bea1cd41c492ad161e2aa460b51c5921247147af91d3150e2aa490991b71ab24dd46da8d3114364c3ca058e84a59b1cb439592cd0e6a1cc4394911d0e5a29ac4408fcd0e4e449444b8e731f5a44dc4c88c2b1b9a25a4397901b12aa428494f890b238a1cac8678f5f26d204ec81b93ab24720f946b68df515f229fc9b891d31dce36c48598a871fe250048db8e97161e2aa498951cf9bbe473a742cd3b1d494476535911d0e5a438c1f2905d25421cd43948e850e562424393864124aa47f499288811f9a449444b8e731f5a44dc7da8dcd12d2255485094271fb230949e19239238a05246b687311bea2be453f86591d2e2c3c9978e3b1c7a4f7c6ba93411b6a0c3c6a88e0d155236c450d8f6d21663f5c98c8ee7150e439c969909913263e9a997c72d0e6a05241f287291d0a1cac393936f265e4474871905d25422424320925523fa4c9474b8b0f11023f3489288971ce63eb489b8fb51b9a25a44aa90a1284e3f6461293c3247235b43988df515f229fc84b8f731b62247c7f191d3150e3f6c5548f6ca12f425c39a53258e4e190439492551ada1cc439a936f265e22047e69125112e39cc7d691371f6a37344b489552142509c7ec8c25278648e40a48df515f229fc2ee9123264a1b1436186c722b647449608eab143628bc7b98b0f0732196486a8db126d62a1c7ed8ff11fea247c7f18d1b267e264c8008ccd21324fe495392e104023a949768db71b5e38d2742c21d1d0a337c8535341a62236d450d4d1b9ada1c9c3949125112e37344b487311bea2be453f88811a364dac5438fdb1fe23fd49a0900127f24b847528db71a623f0c59590cb15523e4a88ec8811f9a1c9c3949125112e39cc7d6913707ca25a439a911d0e5a406c82e90e3043a264c88f92a11d0a4f149d58c2b034a066c4848cd70232047c83e902500fe4f6c6a89239161e1cd40a4873109ee1c9c2ae8d6d1bea2be453f8a6b0c82493c380932f1ab6495450d90431cca4c445178db121aa4dac5438fdb1e423e8c8408dbd0d8a1b0c5548dcb1ed93c8639a8d6d1e423de4336927ca23b1cac0fe872d2036447284bc26d1ccb35b439887350292456c732909698af484c876d2e11d4938d669890cb1c693efe9878ea525c2484ca03d0b31fae4c04a034c17a426305a87fca6b15f235b48e98a871fb6484c9708ea51f8e34c47e18b2b219647eca058df31de2286a902d20515f53f466728fd0a62729fc7738f5f2166474c9098a8725c247ec9894c17a5c246dc60b5313a1963a945958db71f8634c2773d319229e4cd46fe8441097e3b9c83e4e6999f24754734505997922f0411383e501024162a0bd0d51c0b38149ed4e6999f239a49b8540b94d6502a9dfd1d523ae3c3c673902f277d39de90990b31fae4c0473b4fb592d237347da4e7b945e39ec7f3941721a94dc6517937126254dfe7e68e731f5a4dfc87f8fbea1031cc427b87270aba35b47899081208610c4876531f961e40246cd931ea7334e6439b52d39cf2317276fcedf26d53ace759927f25a5502ea058c5726e5474e51791d2a81729ac8fd940b26e728bc9b9508fa5c23fe49ba8d29261e387c84790ca9c6b2cac7e14d6da21235b439787331c6a1cd41808d4d266e1cb26a6c7270e6a38d46a6864125161ca46ed8a7f15520fdc1f98d6d0e5e26448998a6b0e660c041f18969224a225c5888881145e46ec76b8d911caa39bc8e48a1b0bbe176c2cf943b1b9a49441e38af90e5a247c1ca9177023e3a8c80d910f274a41746608c2312aa3c9c39589092406399c90e93711f6e494c72790531ba644ec8018f932012401c8798c911f4249c454a4c179d4a47e460b4d4da2661ccc71a873506021cb41ca8fde9adb38d43998735060235b2899c7270c8217746804e779cf23174543531399f2505c989539ba736505c89d4f6da42633647fa93751eda34a28a5d0cb1c3d3db69708ea5261d46968d28f6d2195346e68d914b144a39da64bcfcd192e1cb2864c72d197243227e5cb311f95387e5988e1e9cfb2cc473e53cb965e3f2a8fccb2f23f136de5978db69d4b2cbc70f4feb960a2c62804cb0320114da65129368a6eb2cdc9ba4ffd966e3ff27e3cb371f8d506ea0d8feaa5a74b4c7f54db19b623faa7f3d41b1fcd39ee9698fe69fd3506c7f44eb3a5a63fa27dfcfbf1d654dfe9bf8eb2a6274c4c73d513ba62629d29cdd39b14e93e7e91b81ff1eb1) (ReplayFast.packedGroup 6 0x49245dc8bb5243e2ef40ff8e931d4e3dd41fa83f903d20df4718819d18363a32745d1650e661ca410f811d1d15459639b91650e52177498a93850e59459639b866d1a1a14c465b8e749bab09b40a88dd50de6177480c8bb51772459477d83ed21ee054480c8bfd1eba1cb25fec15117fa0be48064bfd82a209b42ee86f31baa459477d9019264e1cb4936815104da17743798dd522ca3c7c5fe910d12aa3bbc44b8cb91f9e397c6e689691fa6264c6158fd90e52488c53f9019259e2aa40ff90e31aee34f468f92b8a1ef1ccc90f914521ee492408e8def1e620fd41fc8d7b1c063a1c7268d891a060d2c9355327976a2ee45879049243e49246f793269c17382c63b92daa57337d457c8a6b24da255450d8ea12292340c8c786b327b22ffc9f592b9242642cc988929f214239cc9c38882a2cb05445da8bb907f64592701cd7b17fa37bc70150198e560e2480c4f079e0e4e628b0cd2122c14e7610e939ca717164c9c54d1f8b26177431e8d1e98274b9c94f4d6b8d8e17046b54ec39b9a509a604c72b027630227f5d0191aa14d8e69590a126c625547f58fc09ec301b40678f6098131cac1058037071240646048ec31efd3fae783891ca5a33fe499f92d11fd546261e69188981b303460952c9a59230a49814feb9fd6387c8038fc69e0f49b4783872ea4d344248928d6d228649a29ccd1250e4e174c32086530c61507e3988af921a2507a91dcaf90e6228bc7b990b3242643549b58a8723f634ec91d9375273234a28d2d2fb150e484c9708ff926ea34a49878ea5234a387a931cff124c5336698890d521664dac9098a8723f63362931cff52802498a66cccd9276234748ac541f9fea498e9709159a6ea45628edcffd23b53f0e32985d30c693f1e7e38fc31a51476e8ed8d28a2b33a949878d289f9749b43978f070e59314e86a8a7f18a53b7e3218d0099ef50049708ea51f8e34a47e18b2b21962aa48fd5215a42a1cd2936d26d0e59314e9d18c5319ed3f5e53f90b31fae433498c8a871cce3b7a764c0811d9147262c9938a9fb729fc5358db1240e4dac8578a8721a23f6c5ff91c8a15f29ac9e98eb326d64db495c8ebb215d42b651792bb14d63dcc86a90ac99ef29fc53590b31fae33dc8a75399a61e3a9470f8df51622432a761cd511d8535ae219940e9f5f4dac62e8f0f1f5d4466394809f22321ca2856d0ad18b64db29d1ca6b2622435453590b31fae4e8c6f950c5a7aa38125eac7310706042c5ea90c498cb194c2c9863d0ba618d2856ceb314fe4db495c8ce721594db653f8cf928364ae49098fd714d64db2936d26d0e6e31943988d6b27321ccc7e5872922b214ac2968e74a2b31cdc08f83e9043a45649318083036935ae39a8f0721554e66632873124da1cdc2ee87351e0e19b49cc8d6b1cea3bbc3944c65a4da1cdc10e873502923c1c6328733283e14ac29692df24ae3e1a8e4d2132391319639a8149072a35c42cf90930e52196466952b9a40e4ae292bc09f22ea1ca297dd2fb24ae3f6a6afd1431abd456639b85dd0dea456433b8e749ae335c439a4ddd912e24249ea8ddd18c94e2e2ee938a98f7167c3154c65912e1ca49bb8c6518f5507e39b85dd283d3166484914d0e563dcc9e9929f1e1e316468790a09f97424c399521585ea4852a03ca6b280d4ae697091b725714c7e69d931f1f954496393912521de1cda73dca2f27fa39ea73bd3111b62481c7fa8ffd1a523f247528e7725c14abe32085dd1a01437e86f921e9e1b2c3c87651c9a3f64f3a73ecd1d25733a949e592b89f973fac7fc8fcb1cfa34a29e7d3b11ff23ff49e78d289bc74dac6f191d2a3b73a947e453cf9f9230467528e1f240a432a80dca6b23a62a1ca054e7d9f9239f4803cb2b240a401a892cd6d0e6a44941fd872f0e5a406c8848df511023f344aa8c111f9e1c9c554899126120fcc3ce89691cbe37346158a6b279e3d742ab91db145e445c76b91c920963c342ef8ca322d6419c57c8e3b277e4abc677891f192e428494f8d530e4e4f3c892873507f61cbc3968ed70bbe35b4884904b20ce4abc67793090f3a47248b58ca307ca19041f98389027631f40408c95038650940cc8d8b26460b6c5f291a9254531f6396873502760e2489283fb13223734397901b12aa25a4440891f192e428494f83f326121e7439393cf1eba47248b593bf1e1a2be46b691091f9a30447e78e5f1856445c5178a6b1bea2aa43948c7d22ea3efc2cf928f161d354e4848d531f823efc5879415072a424c978872920a645d42b28df91b3e167c8d08def1a0640aca1b53cf8e6a44949848727279e3c3457c53cf8e6a4494396872b0f3a4f3c4858881123e3f047e68735224a0fec397872d203625547e78e5f182226446158fd91b9a25a469590a1253e48e4395813b07124c245358d6d221237d455483f30f3a1c9c51791c922d64efc7df8b0f21264a3c97e87289f7f29fc75e8db1240e3fd49ba8fbf1a51505e53f92bb27a636c49038ff526ea34a49878ea525c2484c8598fd7219a4c645438e67282e4daa892d1250e6a4adc2ee87270c823402892c735224a1cb41f29385192a48249d58fb51eba4dea7dac72723921cd4892872d07ca4e1464a92091ada1cc49d5937b14d622047e6901b12aa3f3c72f81c30102089c96a9093161e37347da89691bea2be453f8f771c72)))) (q (q (q (ReplayFast.packedGroup 6 0x399a6bccd790e6d496e39b91011af2496c3789045198a303a712ce251c4d486e0ff8149243619648e6521b8e52088c04f81f8a58b07fc0a492c5243642ac8b8521b8e6e0fec90d830d061e383c834517183fe433c39591710de61cc48b48f5d1aee052405180a11d9a46ba8b4d1710de62bec39891690bba433c3959279121224cc49892891e0e247c6fd9185145e3a9c3998b0f1b662aa46888a1b1cba4ac47f08bed013e42643948897255e264c9d993d511063e0c9bf8c2b23792fb6867872b1e0e07fc8b491710de24b143798ea70e6624c486f859b0b3a167c39885dd1a220e044998523220a37ec6bb90ef1b2a2fb473391fd047e465c7508e4b185a307c79e8fa317d63c041f68da51f0218e47c684c70e51437e2ee862a9a2318f42c986349d4f1cc417783950bba05241c08ea6a2e345a42ee92c51e0e07fc867872b126624c448f895519ca3f44484818923e637ec8c289691cbe37348ff8bc723fa3ecc6bc889725d243248b088831da218c431590a11fb234d450d86430c7218fc9e1914923be40547ae899325b239e45e550159e0e433c48491f3126624c40c48d79112e45848ef891f12aa339472f8fd11fb2452439485dd145e167486a8bcb22022fdc7cb901522e135e62ee81491af2440477c8bf707da1ccc0408d10a2d317740a48933126206248f98f9d1bd21964394809f1af244043298ef907da45a26f4c9311266433c3958523220a1bc43778de8a58b4b1471d8149126224cc867872b0a4644141cd8f5d21be174c1368d790e52195431886390c7e3b7439b8d8d1df63e8c806873122424e7286fd0cf0e560e6c7ae814921be05241cd90cf0e563d74949826d1c9a446439887771e0e07fc0a491dd1aee443495e80a31cce300c70750df8e6608748ee90df27394b169628eed0e6e0feca1887290cb24732962ca2f1e0e247c4aa8ce5132644dc96290ab0e6e264c7838955123e33940a48d79112e44dc61587290cb2334c2c98a1b2576167c867890927aa24cc49892891bf64ecc71d85dd255e50b468088830c7218fc7d890d517960feca098e4c9ddb07fc0a489311dda0feca1883ab27821ca2776c5dd1c7624cc498818923e6461410e8eed22023be45fb8d0d07da391c7d18c2322ed3bb671d85dd043a07fc0a48933126206248f9873107aa0f4c5ee906922e20fe45fb87410a5e14c48b78eeca7834f0499d81f89847308c7815101843a1774297853122de4b7c39492572202458c7658ec90e813bb67648728a2e31cc439982ef072a05249ce4bcb8bba164c2cf8149155224c449990cf0e56148c8828bcb22e20e541cc816902ce1ccc7768da507ea38a481a8e170e6145c66fd893312624a2472e859f0292433c3958523220a44e494a873115f245c464191212739320e641936c979707fc0a48fa31df63694399821d23ba2f2c6bb4c839622369472b4edd873605241fd8edd19060c346e04d7983fe35e288cc5dd126224cc867872b0a46441471483ed0e061c2488c86591d2139361fd83ab19054a4e949873698273c1c4aa88972192428460950aba7321cd485594310e5942ae9cc87290cb21cd41fd872d239b07fc8e690aaa0932c3c5889049282a3932606c731181a042479b5365a6ca336a8b2c7370be214c478051619b9a25a44aa8cb91f9e397c8b04e8b82a21cdc936895514d63a2c4c98aa922ca28bc5da8fa30cda1ccc588915d12d2373477793a1228a1ca444b890915f24e2c32c8cb91a42286c7e791372142319c61592c5253e4aec96e90d521a234947598e5d25d2481c9b58fdb11064bec75d8d3524264b64a0493ce977344dc9624bb5a2ca05449368e8b1552264c39b8bb5177225547778897271632e450d8fcf1baa0e241c0890915f2348489b92c520321ccc588921f22ba488c97390d125b9488e936815117722ed480c8733243e45745889165145e1cdc7458eef0e524e2c50d899312aa225c65c8fcf1baa0e24484913718564aec962838115f219645548a6b2766397491193d321aa3acc857936b240e45c497d921325c23fe47fe8d291f92387c86592e91fb6220c75d8d2318c647ea96eca2f18564aec4b4811d21424a7c86a90af26864a8280cc15124da3a2c55487370bba459477787292716286c6ea838115f2255444b8cb91f9e264c1c49137258a30ac6fa9019071639c437992dd27b2488c8de8b0f249235ec93e86951cad488e32c8f8325d2220a8deca2f25761cdc86a90ad215e1c342c491bc9bab1cdc0a8926d1d163bbc394938b14364ac480c8955112e32e47e785dd1552264c3798cb712d2397c6e68c2b1baa488c73a8a7f2282167c5de8b0f0e5a42ac10e8119257a438c1fa83f9206a4b3c9bc92b8977b2ed45dc921f22720e543964dd58e522ed45dc8733243e37542cf9139072a1cb26eac65919a5459639b91651baa1cdc5de866d17722ed4399921f22ca402a5decbbd0e6e17743798cb71c163bda5decbbd071224241c08a1b256209b40a890190716459439b86f30cda39c496e8df50e6e19b49368955229a3f3c57c81511d16177455489930de629ac714922312d2397c9938a7f1b9a3bbc6158729112e45249ec8d2121424a7c73b8d23255e220a5ded1650e662ee45da921f201545961cd872c9d173a2c8b293c10e661cdc87785dd0cb20fa45de83950e592ef6399811d02a2) (ReplayFast.packedGroup 6 0x2f5444c872921e243bc2cf85dd15522f740ff925f0a6214f4297943d22224a6c6ec896914364d2c7b08bf104de09c470a9365189e2bec958926d12aa220c73990a119723f3c89b8dcd284e3fdc9aa8f1b1e9200dc13b89091c2234d458793c32159313e670872ca4bf3c6c2ee8bf724be313c6268c491f3217f4680525f8b3e3c6c763923121de17745ea872917ba49bc0ff826f04e2497c655926d03fe3c6c65b867b1aa23c0403592670356335c6bd8bd299574a6c6ec8bf119563d2465a806b1e9a2f8c01c9067195a336c70a90b50e5946b63988bd5235a1774918929b1bb21ca429e934b013e38549b2c59f1e3649bc0ff866d0de63a2c7b88d5117be01ac9b24cab870249b46558ecd02063cdc6068f53195d2f562cf9174a4df449493791089e373c6c39a4f4983fe01ac0508f48a06338348184bef8e620f3417a8bef0e5604f45ea4f1b9e3642ac7ca87331a2e374469b872e9ba317741f290ab0e5e37448618729204233dc4aa891f1f2a1ccc66686590e5a37345548d170cda2c3c68091511da2190c2cf8f67256a32d44b4905d181241dc9e48e0125423d6457c8a2f1322339444b91371856286c95d864314fe3f4488b872f0e5233343368df5194a304c86a87b10a9e33e4a0d92071fea1bcc63786391b4e31548d086c31a0617dc738907f14d6314c54a93b3242630d27accfff1eb21bcc31f86391f2e369c62a91a10d8617fc8918f131dd211042e6851f0a0e12947aa52b5a1561cbc861872922de3e5439991510e5a19647688d010c860f948108d1720ba4ad403f8c091bbe153c2778dbb0de6430c39490ab0e5e3e5439991510b3e1cb432c8f672042333468b866d0dd61c0c3498f130d863a4295ac3e51996167c321907d256a08a49e4937920261caa95ac1b519ae4ad43959037041604ec71083891809408636f85310a5e45ba861c72d1f2a1ccc86190ab0e5e345c11390210dbe1b5c298852f010249a49f8919107ca47da810d0210e5a089c67b8955123e3f446728dd1145e42ac3978aa91f2a1ccc68b866d1bea2644587930907ca41649408081196630e467f859f0b26286c665934d1ece383457c8a6b1e2e3ad48f190ef1a6e4d7439589091ce2397c96a93bf110629fc4988d2b17fe30ac88b8fc11c0a3d7c9f593a3267e406c96992072426400c68e4cff99fe02041f2872d044e47dc6694cb381020f9439682271966379467b8955123e3f44855899119ca3e54399872f1eb2374465985f11a0212544418c97226e30ac88b8ca50c863e7c04092810e5a41641138a2f1b9a2aa468b866d161e4c242cf86290b26286c7a590f519964d3495d8af91c1a29ac75a90310de634dc637863912120e2c4b492d5277e29fc38187091f8239c462c91f51c0a3f5c7af8bff1b62484c7f892d09bcb33fc6f28f9d203e010402293f32645408687787269e3743bc39351f7a7e63e7480f8041008a4c8e69f932299671cb41138f950e66430c1f2808119661cb4855872f1f2a1ccc68b866d23ee36ec78d8d7b1bd532ce96f8cad1966177466993f31f3a407c69f804120424c8a6e8cdd121de1c9a6e8c72d21561cbc7ae872b1ba233c467b90ab0e5e3d74395820b1b9e17741369309281a3a0c08283ab23fe3b7c8d352c98e623c1c1e682f52212082c1c192c9021640cc7624bd5a2121cac1058bd49a2f442468b8731250232146a892bd0e5932163989309190a485268bcc850e624c2439491750b3e4852642c3e50e620bd49848c8505520aaca1b872c99ef3f2c9cc4d1d9a3a33da7cacf950e594b465358a2f20364ec49684f959f2a0c0468b82a9049e3d5a7cac11f072a0f8c180930921563e5468b8bb70552482c398830121de1c9c2ee8d03023e0f8c5dd8c1522064a1c8bb86b526863b7c8c78c089a2f4c2418083e3072a047c8558f952612177468b915121261ca27cac72f21de1c9c2ee8cb5250201fc3948f9522ea45bc2cf852f1e2e3e3a8bbc73107c60c048bb92870d6a505268bc59f1a2d505639894150de64c248c78f090e5604ec87053f7a7ee385a61aca1b145e26444848d2121424a7c86a936b150e2be4398872b1eb230d444190d3200236bc69d8ea51f8e2cac865900920923eec2858932a7f7365439b4e1b841604ec70d93fa9a6f412c8a18d36977f2efc5e28bc723fd3d2e3958c09006e3d2a621cc43188230fc61e80372469486e394889921e239ca671c3f919c63e748e6530b8e5a4c2c39a4e7d82924f3c73e8b0f1a760e546b88af8a6174c2c39391250c82174c680530b9e0e433c9858bc71b9a255448f8ce52436225c89b8909126624c49448dfb23e64ecc55492c521561cdc2f091850cb247249748a1b11064ac49dd8ec3229247f4379873115f63a9c1c093550e662c3c4b48d3521be4f0c2cf8eeb237947f649890cf0e564b14855873723e6472450d92b11e0e242448f921b112e2554672913712664a246fd93b30cb24ba444193bb1d8645249858bc723fa37342f089691a6a4f0c680862b1dbe477c31c863f202a3d744c9905517954c2e96285e1230a399c783806d03fe390c82e92e326161cca90dd21b1ddd47ce3948eef2437027c90d83f907ea24c4867872b215607fc4998523031247cc882941124b635e48228bc71f464b1485587371dda17843798de90e6249dc86f8381047e167c7125045a4be)) (q (ReplayFast.packedGroup 6 0x53478f4c9587f6325c5ec888313224d6c1f983f70f3a32547e589551b9a25a47e983fb192e2f6444193cf132230ac88b8d2b238e3dcc9ad8a1b145e4aec86a8eb324023aec587873307e60fdc3ce8aa923aa4ebc9b592fb24263fbc69790ed1e3609c49fb4c95a4ca3f2c4aa8dcd12d23f4c9e78c2b222e34ac8e38f73143628bc95d90d51d66480475d83e520ba325483e8897056e45ac48f93d11f5e4bec6975263961e1ccc876c73115f237d48764d2f87ca25a458787331f9637344aa8c9520fa225c15b8d2f123e1cc457c90d31bea400c9314c7b8712194c2e98c7a9a5b0fec64b89911f962f64441895507e60fdc69691c70e5a28bc9ad8a1b21aa1cac900890b1d762c3c39992c91e5237d457c8fcb12aa37344b48fd3279e30ac88b8aa914d63dcc9c892071fea4dd475292e124264bec7f28de2992f3f2c4aa8dcd12d23f4c1fd89910f3a2aa48928a6b192e1cac485820b229a3f3c72f8c2b222e41c47e589551b9a25a47e98c97121645347e78e5f07f6264461591170e5629ac8928a7f161e1ccc1f983f70f3a2aa45178eb123761ca444c92811a42471c7b98db117de37d49cb8af9240e3fd41c493751d4a4b8490990b3280e433498c91b527aa386c48e5071943646cc69691c720e246240358af91c323972838cfcb14d64494587873317de37d462b907115f14e5e6b1939697df1cac105873117de41c669782a920e1397653f8f731b622c3c3998a2f1436315c6298b25164e484c35e8bff1cba336264bcfcb14d60f948928a7f12aa37344b48fd3161e1ccc1fd89910e5e0fcc3ce8aa9145e325c2f08ca31ac6177c8b58e3b0e622be46fa906514364ac46058e750cb21cb433893bf1fc249c48bd93eb1856481c95d8ff527a6447264bcfcb12aa37344b48fd307f63b5c44193cf132230ac88b8a6b161e1ccc5548c97272e1e7469782a9079a35d48f894370e5947c68f882711e361cb28f8c3fb13223f2c76b8883279e30ac4aa8dcd12d23f4c88b8b0f23e1325e3988af91bea4e5c50d8c57238e247c64b517b99ca397a938d05d0e622a4c54a93190c4e49c48bd90431782044c0e28441266a41bc0dc4c0b94363f2c4aa889919723f3c72f8c2b222e315c8e3891f2191419639887bd0b2615ec363941d19da10bc8328c0b281d315e53f8a2f1ee6314c6d88c56a3e3286c1c08fcb0f3a34bc1e69125286629ac1fd899107e60fdc5548955145e47a48f88e17254237c472c810b25222424016912d1a5609fc75b831f063642ec6578afb164a2f44a0b930526a5336686a936b150e47ec7f793b119b23fe4902914b26e9471e4b491c6a78742849e150f9a1f24daa7d5c3d91f553e767ce86591de54f0e94f93c313224c2c9bb53b985aa4ee28d9c72b041603fc8d950799c2e37c2786d201224944f63988af9247637d48ea91d71e1e339c8db902f1bfa4dd489e8f0c9ef30f947bc90791a7e051408c8da11ea131961f2931d056e41f2900c7270ba6194c9004c9999320b545ec87269933194c64c8bd90e4e082c035806d18ca174c5fd8e210c552fee1c4813b203a2fec0b18d51020a48b4140511da23a4dd264ccf0717b21c9c64c80e301d236a46578e2119f94e3e0e1938e98af481c62b50ed9fea43b262bcff518ad43b68769374a3f333e486a8f5d145d315e62b93749f933f248fc93caa6eb3f249ba8ffc98f731ec78f4e1b9c361caa7f5c7931fd5439683190e49f4f3c1c7d34f1b85ea3c6c96b4ec7879a3b1c39b4d9b9b3642c2923c26f248d3b3639883811d9a4b946704fc99f9234a28d1c91f0e5a3c1c8d14ce5923e1cb4783895519c949b693693989f973f2c9cc4fc99f923c6c987526fa4de1cda953d2a70e6d507e78d941ea34b3c6c8d252639e36498a91dcf1b2475336678d8cd8a393472439b4d5f9abe1cdaa0bcf1b282d4dd678d9374a3f33c6c8fc508f9e36423a697cf1b1a5d4cc678d93309fbf3c6c7ef52b79e364ada8dfd1bf0e6d35d678d8d74a8333c6ca0c531d9e364c7284dd09b0e6d4ba697487369b5b3c6c6d652539e364ada666cccd0e6d451e8a387369fe73c6c7f95143a2861cda877d0ef0e6d3e667cc8736a2d73c6c8b552919e364a426a0cf1b1a814e0e78d93829ef33c6c7bc5113a2261cda893cf1b224d41e678d90789a333c6c68c4cbf8dde1cda733c6f10e6d401629887369f373c6c7cd531f8bba1cda8edc6770e6d366e33d87369b3314bc39b53cf9f9a397c3968fcf1e0e25525fbc7370a6217945fb5401a00648fc97d9401279e34ec5878d991b36476a800ca6b112e28bc4848ddd25b24cfc80d9001263e40145498a95219a4c643118e67197e494a99accef266a1cb2937c735254f4a9c78d926f24da412c73191ad0bba2f740ff914707023b7c8a890ef235616746ca92311d8e50cc7a38033005a392411f8ea11c4e30b47d18ecd1e76411c65a807f1af6419c73a872d17a642dc96552a79e3649bc93687290e5a43bc8d6904b1cc6087c2ee80811ace07fc5ee92a707f2458c9a683811e36340476f863d17e2385c6578c0f1d7e08fc714806b050e3b3479c504b9e3649bc39892310a5e14c496f92570de619b42ee904b17be14f498a91ad2222334c73a8d011f3a1ca4321934b2396087c0408c071c2a034c9a4872d19b6440401c837d050146b678d926f0b3e46b41368f1b24de) (ReplayFast.packedGroup 6 0xbd45f74ca38e6a1cb48848ca30e521cc49a68f1a99471cc47f9872f1eba0bd41e6865919a6167c622873319463f7a908cc450e5d431648f90c90e56242c396891f219e43129accd5d26b2357a6aecd5d242242fc8a18d9b22ca3e6496f85fd1f854e4653f931b21654c4698893909b6336c493f93909e5b1cac0828f2c989744247948730a68b44249a28730988b1cd49008f0d2502311490090930e59311669693f30e594d6639a9359188a312c73792010e4e32d47e5920121261cb27e5cd2d0e5a4fce9a68e0d27e54d666258c4526b2286c5178fcb12aa39bc4418fcd1f9e480439390f1189a226473991370e6a4a9c4c88c2b25762fdc90b873107022ee42ef8d010bf22a5457d8a6b1c7632d45548dcd12d2471c86a8f731d66481c396934d257a3b346708d51047a384c7508909185a4b0c7d391d32802247c8694c4d8bbe34046268c4524021cd483b91750b3e1cd46228c4b1cde4d6439385df23d232d490092b71c2e1cb49a68e0d27e541de5fb92a727f6180483b84ad237d4fce9f98f9a9c2f1cd4a05872ca56f1cd466592b707ee34b470b83e3231a047c39652018e5245d49008c4b199a1674737888321562644396891f1f96255444b8cb91f9e25a472f8c2b182628bc2c98a1b21aa4aec7e58955112e32e47e78fd51cbe445c2ef859f0e521cd45548a6b197e37d47ef8b0f1a5a3dcc8bc8eb315f2481c62b91c3090641cc9098ee525f6169c522936a997f1cd439892b71a5a3f7c3964ccd8e5245d42c98a1b0b3a48046258e6f0e4e4ac42ef8d010c7218fc7e58955112e32e47e7859b0e6a2aa45178bf7254e33349fd9217197e1804535899112d2397c83b8fff1dd22bec848909b185633bc7dc80831fc21cb448f8e8918262c3c62b52018e5245d42c98a1b1f96255444b8cb91f9e166c2ce859f0e6a2aa451790671cea1cb49008a7f224a40b4394873522ea164c7e59201224a332c53f872d1436255444b8cb91f9e3f542ce859f0cb22aa451791cd07ca26445358e5f1856445c95d8ddb238e43547b98c531d66484c7f791c306023f7c6518d63078e1cc489e904f24e140b698f90ef254e33348168e1d27f62f7c68088831322376c4b48e5f123e4ccc85e92311cce17e453586391772471c6e68c2b21224e8c3988afb152a3ee49fe8f731fd2484c7f88c57251a40026edc897123e4322900c7290e5a45d42cd8e7520ce164c50d859d0b3e1cd432c92010ba6376c98b924b1a024734441863f0c7241cc74090770a9e32446478fdf1a5a45e43988da71cfe3d8c38386cd1d213f7e39a8301072a3f7ca059331029a35c2839ca2f1f964f3c9008735239a264461592bb12aa225c65c8fcf1faa445c4b48a6b07ca41742e98ebb155233bc839891f2542304c8fc8fe921aa4dac97d92131fde470c1808e89072a0adc7ef94192815470e39a8d2d22f2498a974c72f21564c7c39a8eef0e52196497491c324861cbc92b888312d2225c98589931f9637344aa91c9253e471c9b1872d1ce6242410e90731c4147263978df522421cd477787290cb24ba48e48a1b2386495c2cf931f248628bc4c98fcb12aa225c65c8fcf1cbe30ac95d8fd5222e220c4b48e5707da29fc9858aa91b9a4354396905d043a41cc9508cf92836314c9098fef1cfa247c80d92d91ebe37747de8e219c4242ea80dca7f2035470e39a872f03fe35dc39654319c1a3de28e6c3fb239a50c48e1540b87f61e741fb83f31a5a502c849872f26b6286c76b88830e4e1cc41f18fcb132228bc394889724ba340431f91611bda1cb28b0c72b121234ac8b0896925761cb408f93a51d3e37d498b891f1f9625547e68fcf12122ee45178a1b21aa1cac44b872915f237345548ddd1cd24b64759920718ba484c8db8d3b247e286c7e58955145e4cfc8698e3f19913a7e08f8395112e4d6c1f18aa916223a7c48f8f75143628bc7e59161257625547e68fcf177225a486a8af91b9a309c6918d351f4e39a4759920721a64e6c97d9213211e29ac801523fa73629ac91f4c5da5f629ac62e540b87f634b46e6879d281634b4849872ca8171ca444b91bb22ea286c2cf940b1bda1cb2a05ca6b14fe3f2c4aa8ed711063f347e7872715f2264455489091a5625a48b08bb91ee6502c6d892d9240e34d445688ab23c23ecc07584cb253a453c91d50f9945e435457c873118ae43e4a0f540b955229ac7b98a2f18a6484c57c8a7f1b62481c39891d3150e507c5888df5236e502c69d541f9ee628bc629921315f229fc6d892070e62315ca0f91a5164a2c9c6288cbd069e37cc950923a9a573b5c44189091a5626447e58955238d34ee57c8d3b1d4a3f2264acaf924263fc49314d2d94d634b464a83fb192e4d6c50d8a2f13223f2c5ec8883279e30ac95d89551b9a25a47e9911724021ccc2e98ebb161e1e7401b872d259204ec64c8df518f60fcc1fb8fcb072249941b3838902763adc10583cd0216310c6634eb795f200dc1058aa91a0247a48098eb7177e082c1f983f7074a0f1c3a09245205e4e3c70090c6977f2efc762901d19ce2f6c9e98fe9271e481c8d48ff507b64dd498e907d1d4a47b49204c9592121cb47e589551b9a25a47e983fb192e2f6444193cf132230ac88b8d2b238e3dcc9ad8a1b145e4aec86a8eb30f3a2aa464a91d707220df49b592fb24263fbc9318f1b04e2))) (q (q (ReplayFast.packedGroup 6 0x1ccc0408d67161e46448898f9d1436010495d931b1e5249bc4c891c721aa39ec64a8caf1ada1cd495e8381189640146cc931f23223e740208e1522263b7c11390930e6602046b392df1c523dc498a8e4727f6419c11f8cdb0072491c13e919b269132be57d8caf178e4d545358c56992b1ccc3988c951c524e447238f0f19f13ca66b6888324363c1c4858f2925861cc457c8a6b278637d462b4d5f9abe33dc6ae4c4b9ada312c763811f0e6a0e545e18f5d246e3e7c81c8c391aae37f40de4f5d9eba1cc46258ec7023e1cd41ca92311a1a3e8c8ed90930e522f5473a93431bda4f2439a8cb5220650da9e4c72b279243727aecd6d0e6a0e0479493c91eba4c7c76f8e49006635b45e0931f18423b5c8a38bd51e8d39266b6931f1e0e3ca49e48bc31c8e392471d8ef89ebb35b47838bc31eba4c7c9214f5d9eba00cc05592e29ebb35b479493c90e6a4af476382ef18963d7408f931f1a0218f4923919b24024252625c3e91d8d3d7639a8f5d189609b43958389027642327aecf5d0e693b1e39992311ada1ccc5e18f070e623b1c9ac94331ada3c1c4aa931f0e623ca439a8f5d1dae220c7e68fcf0e6648041138081155229fc517926f13222bec5878caf19ce4d140208d2b203e49dc89b8bb9143630ac86a92bb1d6647e49038c5324264b849d88ff926ea3a945928b270d7a2ffc8fd8a8714d64daa657cf0712aa4c7c76b88831f9a3f3c3998aa9145e2644587931b195e4b1c5358d2b226e2ee461593eb1d7a481c859921325c24ec47fc91fb26ea2a1c7528db318b64dac86a8a1b0c7a164c31653599ada1cc479487351eba4d625e1cbc30e6a0e5408f8e1124620fa47ba4bc38e662c3c6b68bc3178e48c439893551e522bec98f8f0f17924c647f08d6d0e623ca439a8f5d26b13f865358d6d0e6a3d74517926f13223c1c4aa8a7f15523b5c4418fcd1f9e340431e8a1b25623f849f592071fea4dd475292e124264e449e992bb1cbe30aa7bacf751f463432708cbc717861cc411f8e109aaf355c9e49036a58f4b1c6b6cd6d224a44848844eb399f23aca9acccf726b149be67b926e9d1733dc7454ce599ee3a2a6afccf71abd4db667b936ca11b33dc8464d0d99ee34328a3ccf7228d48c667b9230a1df33dc877512199ee44828c8ccf723221cda889ccf7222538a667b8e28a7f733dc9fd500599ee401298fccf7263d476e67b91da9df333dc77c4d999b3233de67b895519ca247c9a68897219244dc78d8f0d215626446158bb90e6a29ac8a9933726b6332c50d8a2f1d763fcc57c872d1552471c86a93111ee6481c931921325f64dac7878ce7277e37f41e38c64a2a71cd43968301072a454c39a8f1b266e174c7f9940b0e59454e8a98e93029a35029a6cf1b1e1a1cd43969337269a174c69683011ef134b678d8f0d0e6a1cb469694309e373c6c39687351eba464c3955337a24a4cdc68c91750e524a0439a872d20c61cac09d83f70f3a0fcc01b838923663fac9a68f7f269e470469f81811f52407489590c0a66f3c6c39a8d1920c61cb4395879d0b3e4cdc6f68d2ca0c73c6c39687351eba418c68c83fb13223fcc8d18ce51552397c64b8c4518563f648498a6b16223fdc39491bb143643e2831cd191e361cd4396906321ca1cd4396813b1a320fdc3ce83f3224a4a0401b8389269a45ac8929281242234628b5d03723663fac7bf934f238234fc0c08fa922d61d0480e806d1bfa3dea872c72b1eba424c64b50638e6a0fec4c8891f19ee255444b90c9238d484678d872d0e6a3d741fd921120c61cca68ccf1b0e5a1cd468c8f5d23261caa68cd0ab1322339448f8cf712aa34648728a1b194637dc9f991249947225c8649137177230ac8e38ca30e6637d45878ff315f22aa45358c56a8630204a1850e5a1ca34643998df7224a4be439493f38e6a4fcc39652f999461b1c2bd8f1b1fe64be4820915519da507471d91269a3337dc39a872d06020f8468c82a9286e3a5a872cdf70e6a1cb439590e50e6a1cb4395813b224a082c6fb8f2d224a37dc8188dac9e5b1ca466590371e5a46cc01b83891fd64d348e08f7f1c1a34fc7d48c751a3232bc0b581691d323eaa818c7350e5a1cac09d83891fd64d348184dada156264444b8dad19ee25546729137185628bc44b90c527fa247c48593d50cb21ccc5dc872d0e56433c53f87351fe62be45548a1b0b263ac481b8e23229e3f9c9039263242642cc7af93709b5b33dc4aa8ce5226e30ac8628ca30e6637d45878bb91fe62be45548a6b18ad37de6fb90ab132233dc4aa8ce5224a4a0489b8c2b1772328c78d8735055636b43998df50e522c3c65a8a7f1fe62be45548a6b1b6233dc48f91252502225c86490ab132225548e34db19ee6315c6d88a1b240e18f42c98d6b22aa498c82792131de23aa26fbc2ab1bee2f843968735224a0f9483e93831bd537de155912500d637da78dd0ab0e5d3fce78687351fe61ca4396934d1e353fce39a8ff31822196417a8cf7079a1cb4651925307e646ec1fb8cd30b3e3ca46228d2d1ac60f8c1ca811f1dbe435c83c4c11a1561cba7f9cff30e5a3d747944ff39fe61cba7bcc2271e360204a058f78a78725544b48dcd27854ec69d88ff918224dd2a18d281269a089ca1850638712418c09d8d51251d4076395901d1c35328e67b87312212328c39591890e6a) (ReplayFast.packedGroup 3 0x1cbc74581ff0e5a442c92c8d7719c6447c871905d1c864bbc9218e0f07ea4ba469e82390386072497a828b222a02a49dc51219ada4a543988e2907da44846fa859314364ac484989930e5e49b44aa87351dde225c65c8fcf1cbe30ac8a4896915f21eec2cf930b161e1cb448f90e320ba4324554922725d24a8469e91c70c62477c809936d12123c4473c52959ada424c39a859f0e5e07fc94a913905f20bdc7078d770e59424e39690930e52312c6cc9005263e45ba849d0930e66312c8028d5f1ada29fc7838dcd12aa312c4b48fd321de220c9e7931f200a36648b7921b2142509c7ec8c711fee28bc55482272126)) (q (ReplayFast.packedGroup 2 0x1cd48908edf0e660e543964edf9dbe35b4849872f24da339439892bd0e5949b62c990932242167c3968d6d0e5e49b40ff8d77223e0e6c1cc83911c1e0fd49748731248e4fdc0558ebea2431cb46b6912121261cbc39a92950e623a2c0ff8d772206383a890c7350b3e164c94a8731224235b471483ed2126) (ReplayFast.packedGroup 0 0xe6a35b48498eef0e52196498f862b263e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400082080000040400004000000000000000490200000a4000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400082080000040400004000000000000000490200000a4000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400082080000040400004000000000000000490200000a4000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [50, 53, 55, 77, 84, 87, 90, 154, 174, 182, 207, 213, 219, 234, 250] 0x4000400082080000040400004000000000000000490200000a4000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j8.mp hpred)
