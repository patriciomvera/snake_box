import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1ea1d432855) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x20238440861)) (.fork (leaf 0x1822c4578ad) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd8daa248)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb956b236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x85)) (.fork (leaf 0x1722c454889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xf25dd256)) (leaf 0x1a233c48851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x12622c41803) (leaf 0x115623444))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1de39c678c7)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x128820)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1da3ac7186b)) (.fork (leaf 0x16e27c4c897) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x120890)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xde13c1780f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x168eca592))) (.fork (.fork (leaf 0xf61d439863) (leaf 0xffdf83ee)) (leaf 0x1be3646b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16e2d459893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xdfdb824c)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16625c49883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x11e88c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x640a813024043084)) (.fork (leaf 0x1d62bc558a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x12e8ac)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e639c718a3)) (.fork (leaf 0x15a2744688b) (leaf 0x138840))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb155b2b4)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x14785e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xeadce252)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1722644a889) (leaf 0x140850))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd159b244)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xf61ac1d82b)) (.fork (leaf 0x17e2bc5582f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x105e04262)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 13 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 0 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 16 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 9 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x10c177) (leaf 0x10de14266))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc48831) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdc5b1360)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x16224446889) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x11d80a)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x6704e)) (.fork (leaf 0x15e2b45582b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12d82a)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1d6394718a3)) (.fork (leaf 0x19224444809) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3cc6a8d3)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe75c738c)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xcd593242)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc5382f) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x102dfe3fa)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 15 6 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(prev h 23 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1be35c6789f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x17e2ec578ab)) (.fork (leaf 0x16a2cc51833) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844e899) (leaf 0x144858))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe25bd24e)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13065927a))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x11f88e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0xfcdf23e2)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239462865)) (.fork (leaf 0x15a2744680d) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb5563234)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xee5d53a8)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xd55a3246)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x20230440841)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1528f4))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x108e0a264)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 21 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 17 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023e440879)) (.fork (leaf 0x1822c4578a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdb5af24a)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c718c7)) (.fork (leaf 0x14224447889) (leaf 0x126645274))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbc5712e0)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x5602c)) (.fork (leaf 0x15e2b4558a3) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xf45e1258)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ce394718a3)) (.fork (leaf 0x18624c41803) (leaf 0x11762726c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3ac668cb)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1f23dc798e7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd219422825) (leaf 0xe65c5388)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcb58f240)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x101dfc260)) (leaf 0x1ee37c6b8c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1ec3583b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1de39c578a7)) (.fork (leaf 0x1762d459893) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844f89d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe0dba24c)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2644a893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xc3d802fe)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x12620c09803)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0xfbdf025c)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da39471865)) (.fork (leaf 0x15a2744888d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xb355f2bc)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0xecdd2254)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x123816)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e29c4782f) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x107607262)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021e43a859) (leaf 0x1348b8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822c456891) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12681c)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a22c448889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc05792f0)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x79072)) (.fork (leaf 0x1d62ec568ab) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xf85e925a)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d639c718c3)) (.fork (leaf 0x11e23445883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac728e3)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1298a2)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1422644b889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x108153) (leaf 0xcf597242)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc4782f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x103e003fe)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(prev h 23 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x116a2b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x114621440))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1c22844e891) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xe35bf37c)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d239c64869)) (.fork (leaf 0x1aa2d44e895) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc758730c)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2b45288d) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xfedf63ea)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19e2bc4888f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11b806)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22a453889) (leaf 0x149862))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xf05d9256)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e23bc738af)) (.fork (leaf 0x17a2744681d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x124818)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xa213c2684b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1538f6))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x109e0c416)) (leaf 0x1be3746d8cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 14 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(prev h 22 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xfe1dc39837) (leaf 0x1338b6))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xf61cc35863)) (.fork (leaf 0x1e22c4578ad) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3ac678af)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd9dac248)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19e2bc4780f) (leaf 0x125643484))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xba56d236)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x87)) (.fork (leaf 0x1d22e454889) (leaf 0x14a864))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x12c8a8)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e639c728e3)) (.fork (leaf 0x18622c41803) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1a233c668cb)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3945a875)) (.fork (leaf 0x16629c51883) (leaf 0x14585a))) (.fork (.fork (leaf 0xd219431825) (leaf 0xe5dc4250)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xca58d240)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x130830)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11161b268))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x16e2d459833) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e891) (leaf 0x145683286))) (.fork (.fork (leaf 0x10815d) (leaf 0xe05b924c)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12d653278))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc357f23c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xfb5ef25c)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e63ac718c3)) (.fork (leaf 0x13a2344580d) (leaf 0x11de34270))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb255d2b8)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12a824)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1b22844c889) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd259d338)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x106605262)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021e43b859) (leaf 0x10e615428))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c4568a9) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023c4768b1)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xdcdb2362)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1de39c638a7)) (.fork (leaf 0x16228448889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xbf57723a)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x6d05a)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xf75e725a)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e6394718a3)) (.fork (leaf 0x19226444809) (leaf 0x1378be))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14685c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe7dc838e)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x110197) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe615429813) (leaf 0xce595242)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xda19416825)) (.fork (leaf 0x17e2c45782f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x1035ff3fc)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 15 7 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(prev h 23 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021fc3b86f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1722dc5a8b3)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1422744c821) (leaf 0x148689288))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe2dbe37a)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2744c895) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xc6d8623e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x19222424809)) (.fork (leaf 0x1622b44682d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x108a0f) (leaf 0xfe5f525e)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1da39462865)) (.fork (leaf 0x15e2444788b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb6565234)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x12b826)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd5da4346)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xda19426845)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x10960b414)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 22 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1c23746d89d)) (.fork (leaf 0x106a0b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc54831) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4781f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdbdb035e)) (leaf 0x10f1c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1a224447889) (leaf 0x13b846))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xbd5732e4)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x5b036)) (.fork (leaf 0x15e2b45588b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xf55e3258)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x13224444809) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1b235c6a8d3)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe6dc638a)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x121812)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x1025fd3f8)) (leaf 0x1ee37c6b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 23 4 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be36c6789f)) (.fork (leaf 0x102a03) (leaf 0x13583a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1622bc568ab)) (.fork (leaf 0x1762d459833) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1822844f891) (leaf 0x146685286))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x12781e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d239c72869)) (.fork (leaf 0x16a2744a893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xc4d82302)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x18620c21803)) (.fork (leaf 0x1d62ec558a3) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xfc5f13e0)) (leaf 0x1ea3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da3a4728a5)) (.fork (leaf 0x19a2b44888d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb4561234)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x16e2bc538a3) (leaf 0x148860))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xeddd4254)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd45a1246)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x132834)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 2 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 17 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x110619268))) (.fork (.fork (leaf 0x17a1f41e83b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x143856))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdf5b724c)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x12e25449883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xc157b2f4)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62b45588b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xf95eb25a)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d639c71863)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc738e3)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xe9dcc252)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b22644b889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x122894)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17e2bc558a7) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x1318b2)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 62, 94] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x2023846f8a1)) (.fork (leaf 0x2022043c841) (leaf 0x114e22442))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ba354668c5)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1822844e821) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe45c124e)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1de3b4758cb)) (.fork (leaf 0x16e2644b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc8589310)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0xda1341680d)) (.fork (leaf 0x1da2f45682d) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xff5f73ec)) (leaf 0x1b235c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e27c4788b) (leaf 0x13a844))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb8569236)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023e460881)) (.fork (leaf 0x1722a452889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xf15db256)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd7da8248)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1a233c2884f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xf21d432855) (leaf 0x10a60d418)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 22 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 25 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf21dc39837) (leaf 0x133836))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xea1cc32863)) (.fork (leaf 0x1622bc56891) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd95ab248)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15e27c4780f) (leaf 0x125643274))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb9d6c236)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x7)) (.fork (leaf 0x1d22c454889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x12c828)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1d639c728e3)) (.fork (leaf 0x14622c41803) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ee39c6b8c7)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1101a1) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1288a0)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13466127c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc9d8c240)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf61d439853) (leaf 0x1005f93f0)) (leaf 0x1ee37c6c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14227c4e899) (leaf 0x144e82502))) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0xdfdb836e)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1a62cc49883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xde14427847) (leaf 0xc2d7e23c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762bc5588b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xfadee25c)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ce38c51863)) (.fork (leaf 0x19a2744688b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xb1d5c2b6)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1131a5) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xeb5cf252)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1722844c889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xd1d9c244)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1622b41882d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x105e04406)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(prev h 13 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 16 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e43b869) (leaf 0x10de14426))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e22c457831) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xdcdb224a)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a224446889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11d88a)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x6a054)) (.fork (leaf 0x1762b4558a3) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x12d8aa)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e6394718c3)) (.fork (leaf 0x15226444809) (leaf 0x13783e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1be36c6b8d3)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14d693524))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xe7dc8250)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe615429843) (leaf 0xcdd94242)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x14227c1081f)) (.fork (leaf 0x17e2c45788f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x1035ff260)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be35c6785f)) (.fork (leaf 0x1021fc3d86f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1de3ac578ab)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe2dbe24e)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1e23a473869)) (.fork (leaf 0x16a2744c895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc658523e)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x15222414809)) (.fork (leaf 0x1da2c45688d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12f82e)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2744680d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xeedd63aa)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1161ed)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13be70280))) (.fork (.fork (leaf 0xea15422815) (leaf 0xd5da4246)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xba15426845)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x10960b264)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 10 6 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c23746d8d5)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x2023f44087d)) (.fork (leaf 0x1e22c4578a9) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1de39c678af)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdbdb024a)) (leaf 0x388390660c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d239c718a7)) (.fork (leaf 0x16224447889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xba14426845) (leaf 0xbcd722e2)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x5a034)) (.fork (leaf 0x1762bc568ab) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xf4de2258)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce39471863)) (.fork (leaf 0x18628c41803) (leaf 0x11762744c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1be36c678cb)) (leaf 0x1ea2f45a8b3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xe6dc6250)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcbd9031e)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x1025fd260)) (leaf 0x1be35c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 12 4 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be36c6b85f)) (.fork (leaf 0xf61cc3583b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14227c4e821) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xe0dba372)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2644a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xc4581300)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x14620c11803)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xfbdf03de)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19a2744888d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x107147) (leaf 0x11a804)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x110a1f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x102169) (leaf 0xed5d3254)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x123896)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10760740c)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(inc h 17 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e434859) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622b448831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdedb624c)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x340580a012223846010) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2102202402803004)) (.fork (leaf 0x1762b45582b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xf8dea25a)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d639c718a3)) (.fork (leaf 0x19623c45883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1de3ac738e3)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xe95cb252)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1722644b889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb215429845) (leaf 0x122814)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x620bc1682b)) (.fork (leaf 0x1de2c45782f) (leaf 0x150870))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x131832)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x2023846f8dd)) (.fork (leaf 0x2022043e841) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x17e2ec5b8b3)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x14227448821) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe3dc037e)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d239c54869)) (.fork (leaf 0x16a2744a815) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc7d8830e)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x13a2340e80d)) (.fork (leaf 0x15a2944682d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1021c437831) (leaf 0xff5f725e)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x15e27c4788b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb7d68236)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023fc60881)) (.fork (leaf 0x1622a452889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xf0dda256)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ba2744681d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x124898)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xda1ac2684b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x10a60d264)) (leaf 0x1ba36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 22 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 25 6 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10c611266))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc56831) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x142854))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12589a)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x12223c46889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbbd702de)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x4f01e)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xf3de0258)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce394718c3)) (.fork (leaf 0x14624c41803) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ba36c668cb)) (leaf 0x1ea2e45a8b3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1c62cc51883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ca1a432863) (leaf 0xe65c5250)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1d638c658ab)) (.fork (leaf 0x16e27c4b893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcad8e240)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x1308b0)) (leaf 0x1b235c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 114] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11161b434))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762d4598a3) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844f89d) (leaf 0x145683504))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xe05b9370)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13a2644a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc357f2fc)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x11620c05803)) (.fork (leaf 0x1762bc5582b) (leaf 0x14c868))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xfb5ef3dc)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2b44688b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb2d5e2ba)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12a8a4)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd2d9e33a)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2bc5382f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x106e06262)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021e43a869) (leaf 0x134838))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x17a2d44e895)) (.fork (leaf 0x1622b454831) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdd5b324a)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1a228448889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbfd782ee)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x72064)) (.fork (leaf 0x1762b45588b) (leaf 0x14b866))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xf7de825a)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1922a444809) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c728e3)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x129822)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x13225c4a889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xced96242)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x15a29416825)) (.fork (leaf 0x1de2c45788f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x103e00260)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 23 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1021fc3783f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x17a2ec5a8b3)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1822844e891) (leaf 0x148689510))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe35bf24e)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1f23a473869)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xc758723e)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1da2c45682d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1021c437869) (leaf 0xfedf625e)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1da39452865)) (.fork (leaf 0x15e27c4888f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb6d66234)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1622a453889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x12b8a6)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd65a5348)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xea1942a845)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x109e0c264)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 22 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x108177) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822c457831) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x114a27)) (.fork (leaf 0x17e2844f81f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdc5b124a)) (leaf 0x1151c5)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14224446889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbdd742e6)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x5d03a)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xf5de4258)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d6394718c3)) (.fork (leaf 0x15224444809) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ba36c6a8d3)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe75c7250)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x121892)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc558a7) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x102dfe260)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 12 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 15 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 23 5 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x104a07) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1e62d4598a3) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844f891) (leaf 0x146685508))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x12789e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11f80e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x12222408809)) (.fork (leaf 0x1d62ec5588b) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xfcdf225c)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da3a472865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x139842))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb4d62234)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x2023f4768bd)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1488e0))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xee5d5254)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3945686d)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd4da2246)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1de2fc5782f) (leaf 0x152874))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1328b4)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 17 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x110619430))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x144681286))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdf5b736c)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a625449883) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2402803004003004)) (.fork (leaf 0x1762bc558a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x12e82c)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e639c718c3)) (.fork (leaf 0x13a2444688b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb0d5a2b2)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ca2d452825) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xea5cd252)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1422644a889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd0d9a244)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x15e2ac5382f) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x105603262)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 21] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x2023846e8d9)) (.fork (leaf 0x20220430841) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3946a8c5)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1c22844e821) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe45c1380)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1ae2644b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x120810)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1da2b44682d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0xffdf825e)) (leaf 0x1b235c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb8d6a236)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x5)) (.fork (leaf 0x1d22a452889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xf1ddc256)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1de3ac738af)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd85a9248)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1622bc568a9) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x10ae0e264)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 25 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x20b4400443d828e055c113443b8be628b42fa41d1982e074460c4207840e263a1edc3db1325080e101898e88731b5c34f44378f46086a21ac74311a50afe15f899080ff01fc268898c841b263c119820c886708344c7442f87ce2662214c27f04f6084a140c2830501107611e862f0a9e152220dc933124110662b785f2882f08f42a785950a91105610689eb040d104e3eb8a430fa910463b48a410ed9103e42f8861043510363ba8773044d102e410882713491026203896313190f563ef83d487c3204440589a487bf253438c88b511310f6e0ee87b507ab1f8c11342818502084a1e9c56f10c215221e3c5fd145217da1e1c0e101c608721e0c94712660faa1dfc7850f12086a0eec9930f6207743da43bb85aa0b4c10942e1932a1e0c17043b9865626541dbc78310050e6e16182c904390e667108e30859f0b3c63d4397859e31e21c9c2cf18ed0e461678c7486ff0b3c639424d849a2e3a1b9c24d17190dc61268b8a86df09345c4435b849a2e1a137c26f17010d2e1378b7e868f09bc5be434384de2dea19cc26f16f109c61388b62866309c45b0432f84e22d7a196c27116b90c861388b5a860b002c5a94285850a2c0a17fc28516010bd61428afe85e70a1457e426d84da2b8a139c27315a50bbe1398ad084eb09d4562426984ea2b0a129cab504a609a455342ed84a62a8a175c9810e1504764c1811c85d320544ca426384c6265a173c9950ffe292c40142e58e42225a171c9950f2e0b8641287fc85bb15a42fd42db847612c43c884a485b303644c342d7991a1c8c64742cf98de0004638403b930e264402282bf00760362013c98701aa009c06d42b380e201b2156c86510ce086a014c29100520a62146cadb15ba09de25d898a84e32d5c11e8b5884df2dd42ba8b7684d72d944eb8b6684c32e445c98140849b2e0c1208b8484972d0c5a089d11631002e583800b04f20a1459e824b15e62c0c589800b050a09b459e824b167e2c945938b19161e2c041468af084972cbc5968ae913922baa005c2ad05660a14582827915ee09dc573827315b209c4126826104d609bc125800b1c5e38b4534400b801629da125c24b150909be1378a8e84d709ac54e426184c22ab2126c24d157909c61388aca85672c1c58b42ad850a09e41368b2916562c645838b1316062bd4146cae315b6271456e425384a62a4411a8a9284a7094c54a428595f208fc57d427984da09dc572426d84f20a14136826904a62adc55c8ab1154a2a9c5508a95020a2a4a142c275158d09e61398ad484ef09dc13a8271159109de1398ad684eb2afc0018ac084e72b3411d8ace84e309341368aba849b09841268aaa84c309ac1308a9a84d709bc1358a8c84df09bc1388e2d1c56299a138c00b14e909be1258a8284db09341348aa8849b09841268a9884c309ac1308a8a84d709ac1368e2b1c522992136c00b14e509ae1258a8084d309341298a96849b09841268a8884c309841348e291c4e298a134c00b14e109861258a7e84a70934543825304c238947118a5e84c3002c5364253849629ea126c24d04a6389c7128a6084a7002c537424d94fa092e4c18a78801725fc53540098012283400542498012282c00542478012282400542458012281c0054243801228040054007801227c40054005800a26d40034241800a26cc003423f800a26c40034003800a26bc0034001800226b4001423d800226ac001423b800226a400142358002269c0014227930a26044d0421d930625fc4cf421b930226144ce421392fe260c4cd41fb801625ec00441f79226002a0f9c83b001507c639b800683cb1cd400341e38e66001a0efc731000d0776397800683af1cb400341cd8e56001a0e5c729000d06fe3938006837b1c9400341b98dee000a0dbc6f50005068e379800283431bc4001419b8dde002a0cac585000d05962c1800682c3160400341598afe001a0abc57d000d05462bc8006829f15dc003414d8a8e000a0a3c4e3000d04be26e8006825b136c003412b89b2001a094c4d7000d049e24c8006824b125c0034123892a001a08bc493000d045624780068227123400341118916001a085c489000d041e22d8002820b11640014101800e115c00240ff800e115400240fd800e114c00240fb800e114400240d3800e113c00240d1800e113400240cf8006112c00040cb8006112400040c58006111c00040c38006111400040c18006110c00040bf8006110400040bd801210fc00540b9801210f400540b5801210ec00540b1886e0022057c435001102b621980088153106c00440998832002204bc41700110256209800881270ee40044091876e0022047c32d0011023613b8004811709d4002408984e20012043c26d0009021612480008107091c0004081847e002203bc12f000901d6096800480d704ac0024069824e0012033c12500090196091800480c703ec000405f812e001202ec0930009016e048800480b3023c0024057810e001202ac06b0001014e033800080830194000403f80be001201dc05d000900a602d8004804f0154002402580520002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x17d632f898a8be3198c4c545ef8ce626322f5c66f13190be617c8992848b091448b45e9800a1ce2218c7651321092612484308bcb1a844c745e38d3a263a2f0c7b71325177e3d98992823b15d408e424f8002093a2eec7b51325126e001849a882310444c845db8ede26422ecc7691321175e40389948bab1ffc4ca45d3900226521a7c34f132d040e11e810285ef0bdc4c942fb85f6264a17ec2fd13250c0618089928b0f09042c345d1847601b22e7c23500551736402899486af0d5c4cb434d869a265a1a9c353132d0d461a8899686ab0d544cb43bd848a0ef2030c00300c1152611e85488387070c4c641c5838a26320e3c1c71319172e3fe89948b9309244b942c18582264215cc2b91321171e4928998801300244bc45c5923e26622e1c6a3131d170632d898a8b7b249c4cc45b9924626622d8c9211331035e06b898681ab03544c343e587ca2662104c209131d082e105898e882b10544c745af8476129228ac515130d145e28b89868b4f1a7c4c7432f8d36263a17ac23d0c6206a42a4856d131909d619782f51696092c5a08b43169a14ac5978b33163a2c1c13a42f585ea169c17a8b0704ea2c7c58482f30a360a3417782690a620bb454f89bb1541169e58c8b1d160e09d22cec22d041d128e69884a31a65166e4c7869d14621a82173c99510260b9a143c2870512084a2cbc6af097214122cac9950ffa291c26b4591978a181c5e34337866e084a06dc0db130d0b762ff82dc829f0f1c0a78603044d162647f88d71492233a298c53115650fee1fd8df48b0b0fec6f942f585ea2ce2146c28d15bd146e28d8aec8b0723d446b403f806e00fc14944b7931612dc4c5867f0cbd16066e889011ba515fe67082cb19c515f660b8683183115ee69887e51a6506864ca87ff0342136a2bcc29101120a4a2bbc611033e089c2b5c0050439158e62a823118a515866128c27182e306460689ed1809157e670877719c51576336898c8ab72054407827d0521156636b869a87630ec448689908aaf0a644dc82948aa7097c17c4551925a24ac4d2454b932e24cc49b899304be0d3a2a3c7e10fba26922a2c99704be0fe41a7453f875e04dc1c242378b2a167410d42318db6263c1188237131a1b9c4c3453d931e08542494205931e08541028539836606c41094537899a1452299c5730be5117647f8418860b0c2c3f28992857b0af44c842798b5a16bc10d4271932e0ccc1c6834e84df08d422e426d8b52168410d426b8f221e3410d424d932a200452787fc801709ac299824d04de09cc5b9827100162c1c1368b0f060a092c590400b860a092c13c8b251676002c5aa453384c22e72135cbb1175e14cc1358ba08a6709cc5b7834b06e60cc61308b9a84e70cc429982f5167609cc13c8b268a672d4417a8b37165a2cbc5a78b4313a62d0217ac27316462c1c13ac253161509ce129826d1621094e17a85330a6e09cc13a853104a514de1468ae08a67146c57745318a62261c5588483155d14c655780511561001e630800718c514be64d8005193914b64ca8ca90eae32aa28fc9951ac620ac6b04451932e371c1d08dc887f7265c2288df107f637ba228c45113310bfe70882491c250a1670c80091c3509e61368b15050a146c13c8af284db0bfc28f828d04d9147e28d8af084c32e44130898f0b622e4a0e0c1c1131910de4ca843704361d243fe451d931a15cc36886748a372ba403f8aea8a332d045a1853b0a6a089a289ccdb19de33c46708ce319aa27f46654511844e143e11f821c8a1b15a42fc44f99b4e0d746d444f788c21172279c57500fe19ac0e041278bee053c093822689e319644c5414f8be6053c2fb44ef85a20b3410e44ed982e3064348898a89d7266448f8a51124907260e4898c87f70fec4cb43e987d22662274c99912a2215c48f41418282166c4c744e78f262652272c9870a3204ac271c525044d022e14c8029132e0d5c1a7808b00d60872270c7210fb1137e3a587510435028605080a3042513761a0833f042504ae4c385190256145226dc7b1132513661fc833307dd135e401899489ab23a4475899704be0a42269c6ad131513463fa87f7044d133e4c981dd0f62098c1754485931e08cc099841480a301442428990897b26543d287fc83b7305c0ed8c18897714f429f89a4886f1e9421b44ab8e7e086a228cdef1be2114449a8992895317ec50985f889471fcc3f68226894322bc45a89a4893f216c42c821a85770aec4c8449d97962f8224cc5890831037606e8986892f1ee44c944958fb2287c3eb4493840a263a248c3631345123e2b78896891b376c1228ddc887f265440b843e8917279c10240df930e08b406f4489931e08ac22244879b4e36a445c88bb044d11d611c80de88db037c4c3446b9052104a233c6df0dc60b6206cc987138e0362232c58f11a901fe03f84cf130d118e6828d18848735b41218d6e88ab37ec22a445f930e08cc06c445b93fe0faa22cc6771319115e19983e4887f265439d843e889f113c7024455889e380a20ec5890ade1072224c51b142614720dac98d036a262c33e8676876b25742244121876a0482229c6010bf511466f784011be1113e6ff82471c01113631e863b0435112e207891e889315cc33644418f3e1102223c8250fad11164c781a90405110e2c788da88831e7410d443f932a)) (q (ReplayFast.packedGroup 6 0x89a397c4cd0f9d0a366d0869d0df2094e6d98d971b35092e129824b05191cb6675872b997e33520c9cbc503262f1a394c21d0c9e00cc0bd46fb8df626420b2c569113e05942fd47278fc6130c3ea47259b16366a340c5330ae61a02303cbc50c222f1a268cbef17ed05864c685670c0e05842fd412d825a089a0d3cd3109a234ca094c12f025217720d2c1a5034e084a38bcbc50c1a2f1a389cc170d163062388c57311fe14cc340c1110bf519ee33d86808e1f12044c3470b8a92086a384c98704660352340c68113491c1e6948d3c8e0b31f41318c7e8e07052c101426784ce093a0f1c9910e2a1f640f185da888b08b422247018122268a37fc8df11ce269237ecd8f1b3e36c237dc72111fa176a182c30504391be634f851f089e194c198845506e51bde4c78215090906d60d4898d0dce287c0da46f58cfe089a379cbf718191bc625885ae8ddb261c41886ec8ddf0f5411387150fb11bb64c384cd09021452375c4ad0b5d1ba64c7820313ba0822373c98d0ace19f430341b5835206d44c646e5899216ba1d3c3a707091b8e25c86bd0a0106d62b381b48dbb100c4d146db931a15cc266895d0ab9148635a85208803251c20089928967148c25985048387070c4ec81c48dab086c2d1826e8bb31ab4290c58b0d4905ee0ba89d502f5130626085230a41168e2d1859f0435049e21885d9037e049a367c5a5120a233a366c29313ea0a5a364c227081a1c5c2ed46b98d5a166435246b788b228ac2f74337866a0cda358c42d11e51aae08681788d5300c432646a384ae093a350c23104560cba32ec2550426042419e81ad0237046c081465982e2276c0b9464f8316063c10e464d84be0e7c148464b867a19261fc83ee880310044cb4645806e063c0bb4643932a19063aa85ca836f205418d89928347068c0db88968c7f36246ce46319b1236621c8cd7d1ab20e4230dcd351a8d15de6868d268ac73434690454399ce33f2296ccbb19a10dfe1bf852c8a5f3074619451197e630221a1cbf3181d0b461688be084c309845de42ef974a2ef216bcba5176d001e003864d1a45001e003864b1a1d001e003864919fd001e003856319d1001e003852f19a5001e16b82ef0686001c64242d785ae32f2177c51105de1914625451186b6190c61a435b8672190460f4339867218fc6054339867218c45fa433985a2186c5f142d185660d6c5e642b384c20ce45dc40138476004c1dd82b284c30c841308ba68057003c0068235009610a401542cd85a21df43c082cd0a21129630681970aed12363cf84ad047618cc26484a4885b20e4387439992d6150a1b5c42d06d5094e129865c851b094c599828d091a2d22190c25306420e6459a43fb8c9e0fea228c4510cb11a7e32786588d3b36946db469b9b4636da34ccda51b691a5e6d18db48d2b360c6ca46919b06364a346cd51072d1a266968d428cef34bc6a046759a5a3502339cd051a3519c666e8cf28cdf337c679466d99be33d2335c371198d0b3e61f82ce8cd331041674665982a30a2331cc15185519865f58c008017002c5ec465f80162f5a32ecb330641094e32e8253161919765848b1e850b382414243739c0e0a121a5ce091c190cc67038e0c84e709cc5e042ed84e62efa005c27300162f0a13ac2ed175109ce32e833106e60d2c13a827316e119761768bac8cb70bb45d542859c160a12227cdfd089d0fee6f683fa8cb337ac1fd45859bd21612329cde70b0911466e284508c9f370c22845319b8214c228fcdbf0a61146e6dd851a872f357c1cb43939aba0e4a121cd5b0486147c6b34243848635ca326cd0b0c9733ec324cce50ac7333c297c2d719710dc6645837086df32241b74347990e0d1a296cc8306850b5e003852d0a5e320416b8c908a5f14bc64f452d8a5a32b2167cc51059d0cb6627832c85e73134179437f98920bba003c64506fe001c623856318ad001e0038c648c8b30c4321cc1b0c83301c31fcbf10c632f7c30dcbc906b72ed419cc26117450c865a3828c84c31234130835b06722da45a2832084c309845ca448d96620e665848b1a84d32a8413442ff953e09a2142c399050a0bfc70b4285850a387a1ccc399091a0bfc70a448d850a3872228c48d1bb211446e7448d891a378a298c5311bae11446e64531891a378228dc51b1baa11446e5451b891a377a1cbc3970a3e35aa1cbc2431aed0e4e1c9851f1ad10e4e1218d7487230e4428f8d648723090c6b8437186e20e4416b8c98872314bc65343718a5a32d21b7c36f06e20b5c64b43718a5e32921b7c52d19650d1e1a3836f05ae32521b7c52f19450d1e2968cb086870d0c1a382d719250d1e2978ca0868714b465742cf859e0d0c2b18c5e8687001c636432d872e0cb42b18c5c865b001c63542f387260bcc2b18c5a85e7001c63442ef87220bbc2b18c5885df001c63342ed85da0dc413a8b6d068d0bb61308b98851b0a341b78343065a2daa146c261172d09a6179851b051a0bbc13482ed0a610cae41b8987065620cc4c84407880e138230cc98f027e14f2286c5ff0a1901b611d809b00fa01b227bc23509ed06d60d481b487a708f41e942db8c520b6a30bc503143214221f6c98b0cc6286c33043e793320fb44f583e681b3036406e441d90c210721f5c3eb13310f8e1f189988c2b0fb44cc46078cea26322fec6711319) (q (ReplayFast.packedGroup 6 0x21464ae895f131a08b40e247d58c421f52427c231045a17ae2f5898c909b1d543a9821a90971e0c42e864b133224cc424c9510b7903764c380dd139e035a3fdc98704661fea423c0931345211631585b09087266421583e49083153c2e0483f9a9a0e4a41ec4810be520ee42e885707c9013602685ce8b7316e44cc48358d46084a2dcc7871266188c2dc44718f0e20d2237c46f08e20a4238dc1cd044d049e4c884ff0e36049a41cc6030bf117264a085c8906f1c643888226906b0ab43d4454d8a9a19f42f847a99266188c3d44833882e086a325c33b067a084a324c6490c960cec10947e993161fa42e047d589621f5220bc0c50182187c20b43b7932a204c1db4691814a029c109465b8cb61a42016c09d026a00b2168c2b305a212740c98bb286230c442bd89929057204c4c9481f9026135a40cc98701b626fc23647799a72090e3bc8d4904852056077852b130d202e4c3804f08bd070e0e1898c900f1414507850683c7180c0f148058eae1d3414c876113210c4669883111a65200e5a18b4101de1dac4c34801932a1d3441685ca8fff1d342e5461b99c227f467143918c360e423fec9950f36172a3a2c75304f112ae3a284aa8ff7013c06b436991120da23fcc987105a14523fac5ad10b6233a2f7c5ef144e17f2200c40113151fce2d088ff10b6235a3f8c7e504361d4c2e547ef8c42132c37542e591fa0b923f5c4ad0c421f52378c8ff04da233a1dfc3bf0de11fa651a84f08eb72634601857d0e8f303461046fd85da30ec338832d08c60dbc33a8cc30cb633643488cef0d2e340c34f8d15089e34a43a38d3d08aa353432983930a3e1ddc37e45138a261d6a321c64313291cd649987348fcf076c0e889a2876b0ed44c647e58f2a1e6410d47e18ea61e542ea47d58f32132c2d747c982aa0034141802f0f9115e60178290816702cc05b8579078515866138561180630323e9c20b139a080a224c449130d1f2610980a10b9d163623f858d0f7f118413747bd932a1e3c3ddc8130ba91ee62c684f6887310e44c7444b8c46112a248cda71b5213e424847b7982e18d460c4759842a05d22a9c29513e60a4a207c40f0eb106760db88130aa6264a0ccc199033a268a3dac09b013a084a3c2c365043a22e43c247b3862a268a01fc579007e08723d8c1b709ad1ace3bb8d8e82771ab4359813b0f150bf64f982fc8f5f12d411347ad81aa272c06b47ab904a1f3a3d4c95512511e9e0db85d48f472284514889a8f43011406c479f87360a523cec6af097214023c5c3950f150ec615d82bf07621c8c44b47938c5624cc494478d8c56262a3c5c03902e51e1600182268eff265c12f808a8ef7013c4c34643902e1752226c9950b96190c3a9844c88871d0c22144e1904a13823acc951125118960878176874f1ab4359817480af0b6402b80d4821f043c4cb4387999626446758ced0abe32dc29641ab8c4a06ac4c6419f870e0e9a0cbcbc5178e065c0cf821c89c7148c271474b84be0e3414846f982e601a40ba40e7902e174a072c0e501ce268a346c08d0439177e36b85d88baf1d342eb445793320fe422b444b9332254c22545d7905a172a2c0c1b70656175a24bc993092e177a146c581051919ae2c086f887f716041fd465b8e961a321c8c7590e960e4228dc5810a35090e3a5824285ff0bfc32d437f8e0a0dfa1a3c705068d0dbe382836e85db1c14335427585fe0bb2134c2ff04e9098613482ff04c109ce17f827286730bfc1348338800f09a438282ff000d0d6e13482ff06b630ca168c2ff04d20b42159c2ff04d20aca190c2ff04d20c82125c2ff04d2092a330c00b0cc11a7e2c0869e88a3160422845318b0214c228fc5810a3d1a563ac86948d231d6434843938e960e4a1cbc74b1aa60e5a3bcc7591afd1dde3ac8d808eeb26543d285ca82931abc3b84145828a052410945598ab2263a3b9c15302aa084a345c56117da2fda272c98701f611dc27246358d1e1a2c11341a38c6a18dc36885730346086c2d181070a651dc636b85a50d490b3667082cd19c51dbe46585e28e6b204c39a476d9322120448584308ed72d0c2958b408ed3263c0a587678456082a104c98f045a027c1044765902617523b0c2c5058e268a3afc82510111d76311862b131a06ac11584328eb726442bf8cee8cbf1d643a58d87199a26446608cd519e2340c68a8d291a7a35341c98d811b1e094c6c58d7f0486352469c8d251a2234042bf8cea84a716046d082530d3a114428f844f0ca611543a345eb8bd628d42ae46258c4a262a005c2ff0cbe002c5d9819280170bb400547599af221746bd42ff932e2d945b3810e84d30bfc01e82688e97355c18d8d548e8f383c14244c7898e16ba3a0c09f027a012a39fc59117411cf609e802c8d57062c35546f7931e027c37b473b92a6215c4944739843609b428bc47b04dd07360e6889e882f086c24f8571082d012e025802d805a173a091c1110246145a082c1050a2916e64cc89550b7114a650b85028a4f149c29489a48e6f264c13187358972136a24bca19092d049e4c88905090209b4093444391d2110a399c3a1132d13fe4c88905090210c20abc5c102ae17d218dc31b103e264a092c0310b9d045e092811709fd07360e688968e63263c10a813f040d1c0e4c7822b0e05078e2ff8226825f1f3c0f187d9025e) (ReplayFast.packedGroup 6 0x118a130cb0704c10ce658389010671001e4878901160e1c14003435b960e24041ad42b3960e0aca125cb0704951276480849c801724040058be91801113e488844e88ab244422a48ed921e3402461c90117cd206e4808be48ebf243c6814173807a16fc0b9447388e623b414c4473903611cc28044098e9a1d7a16fc4b90d5e0b7c08a850085bf1abc2cb89270c2d051e0a387831329065624f8571112d055e4c8883108fa10c20a3c92313320ddc1b6837b06f223fc4ca893110261d5446488cd11861d0c26b89371052209c4c3898b0d5e12e446085c90d4a166c49a86c703e2165c2808115007a0a440eb81570bea0f040ca81470812128411341d785be115a08bc11707aa089c0eb85e0926f26344c5861d0d5e169436886a48c2b266430a89e907c9055e0ab83da9213077448448ed863623b20cac569032a117249ac1ab0352166a491c92312611bd633e86f49263265440985d4925f00c4015492d80f6035a493c03d124b0c6c14841038212040a491c0cb019e21344ca488b92ba21b22fac5f507da100444544ff906213fa3afc8130ebd1c061a98701012f0d3c04b83529243308c5f78510923f20b448ec74d0ba5245e01c8916923327e41474917821202361cf817280ef023403b821c8da71b4c30e86b8922b0e7c14749139996186c66649119bee257c6fc490f99ee26543cd8cf88cc324045f386608ac3304c2b0490d8a0a284428446838d0607644c6443d822a10f2484c5c1087a17d208dc1090235241e4c9878310261772480cbdb03562f72345c98d180a304434543e993320fa41f148fb806e0b242a9402384be192c01182908e9f1acc6cf47498e921d3c10d48eb9172265c1c688ea8af30c642bc446591d211922c4c5a50b1123e64cb825f04e11f6629687a38a5e0dfa250c1cb0e321e8c3ec8821094123be4cb825f11dd23de4c7822d0d221ba2477c3f906ad23b601e85008b1b097c14c41e58e9e16320dfc1bf03ca1e8a475c3f904be0ccc1ab48e5960e065c40182d091c7305c0ea8c1891c307645f68c1917ee1d1a0f8c22d027e085404f842b041d072e0e581f10f4503364c883af04fa0ae2064cb07019a03245978b410565237642688ce91b72c1c4c38b2d0ed60aca190cb07064123665fc8c0d112518b60de81df0f4506ae0d5862d131d235642f8cd891970fe4199845713d21852462c79b08ad0fa650183e89183189c314821a86430c84125876b165d210e4c781ab10851a4e36186930cc9227e2d6854888bb2274521889e8247261c23b845d078e086c26481228db7263436f86da8e6b098c12f8734917b03840778806915f141c2828807007a1b0c0b9429f84be193414f828e915b263c357859a9157263c315859a8be3043c2f848a999c213bc67148a785e6308461b48a5931e08b410a84150866262c0d5841a8e6b1cd44c9466982120d3a02dc2f900b60c02179c70505e50dfe382837e865b1c1419645f78e0a19a2167c705059d0dc62d286d70bed0a361b8828d1b16361a381c74d13291bf620482e487ef0fdc12446c9931e10ac38144798e0a2ff43318c11059e134437e44119322104423c86c88a27336c289441b93321e3c20d4709930e013c38448a38d5e1a92268cc250ac215f4268489b874221741a74895836e0c642ea878f132520e623c88388f9f18d44c5476992ba132c3e74703931e1da44e687028f0333843c08ce29127308c5f685108ddb1bb436f898691231d3c447c47f08612236443888490eb369c6d488bb10e9222e1a7810e911311e430185f68f5f1ebc4c948878c02181420545df8c56177a032c98d045a071403281c0910b0f5443384c50825220e4cb8271071a01ae03583568f5f1ebc1ed486588f62192440c07b103121fe43e8928858326543aa8862857b264416089bf057921f63178633043517fe2aa867d0bfe161a3d9c31f0f6521ee2b885488e77188c39d42e1932a1d3417048798742265a382cc450d86310a139c70504e621dc5dd427384e62f4a43bcbc5178e27945d948759b4e1e146d441438b4a0cba025c143009518b6316898a90e706440c689a28fa312bc2d747cf8f9e29343e8487191b228bc467486f8a72192c08147bb97420bbc5e78bd103262ecc16b448b931e122c10344b7932a09ac3dd4445888a263a241c4b702ae089a225c001019614e40d2899908962632028c48300a2261a436c57311fe225a435c03d04dd21a63c7899490cf0f5411387190fb108de061823690cb1b7c2994863932a1e5c41485ca846f08dc27b480586ce0d32332c98f0926273c10546638cca198c60b8c19182230144f68c0287cf192c1fc83e68eef06a410444999216126234acb2d160e092a1cbc74310090d1e1cb869485e70bcc1a3427584ea2f4a382c27317a91a563bb869486e31ddc6c8436f86de1c141b88cc890c30dbc662485f86de330a1c9cd4f07251b0e361898a8fe31fc44ca46c98d92264242ac0c3017e1d5437843bf818a0efa0dac1ab036915362a6898a8f531e1c3d447e18fc226522ebc5d71329139606984e48097027402547658eca265220bc629096216ba009c00d002501260678416805b012401647b988f61ee2372c7990dc91e161b387848fa71f4c4c7473d81461cf22c9c6270a9e164c2a442eb84c60baa177c2ff05dd214e4ca881309ad036e4c3807b01b5)))) (q (q (ReplayFast.packedGroup 6 0x27541a8492f814e24ba26dc40107f2136a4a2cb410e3703dc38d490988020fe4484412d931a169436885730259250e23f849e924f249c1bf450f9b4e36a4243836706ca143a437c0a5014e1a44084886e927f03cc10e41d5806e24520b0cc17183207540b0493d826206b2018c031052922966028c21112622943db4713980a2e8461088930e261464168493986ca0d5a49bc37f0a5e076660b8c190f6e07640ea856a8aab305c60c81d903aa0e6a0c6c18d0aa924d6108820e924f1f642974925931e04cc33286c30a01248e4ca88130ba9223e1a98a0306991c1658c8ba1111e127400287048cd736c433541df996e2644666857f03bd1e0640182d0856f33846718781056d2296303849c837b06f417543ad875a14023c2c8bb0f091a564c7809f1149186e34a83210dee2c6229ec98f014214f21c3c8ed0c360e1a490ccd510d524464ca880f0e861752046c0390119243661d832c9193187435785e4913b2f3c40d429d853a0a4244dc39f132d223e58c8ba1093a0b4438b8518911721343b2487f894a2f1a263c4b1098d21ae67588ec8f4f00e43ac429d853a0a3a157c7a705210aae15582af0aad1d5e3ab89948c43265419582a709ae06dc14b44c78c42131a422c6931b5120de24e8bf88fd3226c46947d9893a14422c2c1a3119d146e28d858508a9150e3ec85428f2733ac4768d1086b32f145e38197047e0d623becbf90ef9050e36881428efb300c3ad8c0d12411cee61b82f28e5b00dc16482948e3703e44d14297853226f414b416582ca1c6a349c36506ce08722aac21f02e906b60d6811a87db15541f6463592661cea015c02f0055185e0ef85628c23250449d89a4882f132420b45598dae156451b85a68c1b215c4a8879283bf14b42a141bd83be06f444e45e98c3e188410d446b81a20f54261846a8b9f1eb44c344df933224cc422415789be055a101cc170d063062040c2030102124a273c71909cd17064c785990c56178a2b6c575039115764ca884d0f7914762b68548829f0b741138477029d139e45c88988907263c21ec8c111590dde31b8376882315a445d845c881b1b443524409847a21321e2c1ab0352178a1d8c8b90bd1078642687cb0fa1023e0478996822b262c25c81e10a02045424143ad822a14121becccd132232dc2bf872c86f7204c28043798e42222a1bbc4cb0fa109be23f826e82c31a0c10e412d82c214740e6812d0ab90db63c1840886b31834308822685eb213441488088563305c6104225919216c20f0c617007a075e48689250a09023e4ca808f0f7a1d543a988c9132a1e3c4a8898b126621fa057c0af131d06564c782110446082a058c1950435023e058808e828f103420840b1932a1d0c3c18642815f0844112820a811f2664057808f056226540a3898f0352263447f81e1028e263c1e284e706da0dec1be80b10a7200040d4898d132a204c4c5837706da1f540eb826d069e043c17a884d0ba90c9615382a9073608fc02b8231106d0ac60478999028e0ac405743239172089a15bc77d044d0ad64ca8783104a1732158c995131e06a44c688ff03c206a44c6895d132a1e0c1bb836d06f60df4058853904ce075c43641e19322209439089910ed2257443688c9111e127a058c0310b9e0aa414a408f932a204c04780b11321077645988a0811f26544098147131e02bc4cc898b097206a44c6808f06ee0db447f857303ba139c1e284d705620b4c4ae8821104e075c22e886d0f821f2c48385fd128207841ab42b1815e051c4c78995133206c43488853130d0786459867a83bb06a44c6837706f615cc4ca81dd049e0a8c15b82b505621e0c4ae81d7076107764ca81b10d22214c4c341d791921d92090c47f10d502c64ca8783104a135a057c995011e051c4c7837706da0df41bc8813015e0484108866510a6261a057c999016202bc3e9820b07d20fac4c586c309ce10041fc84b90a0a14042fa81dd087a1702090c147131e0ddc1b6837b06f20484488814706fa0de43328853130d04864098147131e0ddc1b6837b06f20d6409086c3042e08544c584b90a0200f4423412186f2051c1be866510a6261a04ac65308a9023e0a3837706da0dec1be837903561a4c4918995131606ac0a3898f06fa0de404782110cca082c4c38223131a187c310884d07e1023e4098693131612e40868109021e06ac4cc8147131e0ddc1b6837b06f2249c3618167042e08540f085050a020a4414a811503ae023c0498323064a048404a89a3075a02bc08e83e90782139c3f484f103ba18d40e34927828e0df40d583790cca214c4c34923931e1ba424980b1010224460b38217012a211e1488295011e211a1f8c8130f06239204ac99907e20fac04a83568d271a4c4ca435993320fc41ac809507d5243e4cc83f108060faa480c3f107ea268a380c401069d1a4e3c18379028e262c4cc837d12021e0c409837906da0ddc0a3898b097206ac4c7837b06fa0b8426b899110520eac4c386650d26027c10b82110a0200f41488295011e1c02480c853130e11144c6861f0c4221343b248e590521732429c7831052214a0a3c995028e1e3c4c5862b12661ef4464895112511c1648088e488f3243c4888478851b244414642d192022c1c16842539222094a32fc911121e197a335c9110cd5150e48785428ce7243c3394463921e) (ReplayFast.packedGroup 6 0x344c3af866d1a2e34ac69286730cee34f469c83930486196c14640919a8a361c42d885d1bca2664617898f0af636e4056842113022644666857f19b219c4677875f0ce619d432d8093017e12dc3f7898d180a23642888c3705e60df44768d171a5234f441f86b304a6362c1218d391a4a34446898d0703be23bc1bf80910a5e076c0e887e701770c4c1cb409390b6222a01dc9951332263c05d8573131a06a42ba803b0072085447f8115013e1ddc11680ad084210542d5896b119e1d5c3a682950522264404982a705520ba44b6805705b20e6c072840303a6071a05dc995131623fc01d8039131e02ec4ae898d022a027c34a85ab119e25ac3ab874d052a0a444c882a70552036205dc98f11fe00ec01c82e5132203ac04f80bb0d2a16ac467896b0eae0a7414a82a70552036205dc98f007603ac04f898d11fe225c38f82e5132200e43f786b10de225ac3e387570aae0a742f582a7055202ec233411592c2261a076c0fd08d503664b080bb01b103ae4b08986807732dc68e8bb3185e15ec5d0826904e6230c33088ff16320c843dd82d710362ff433182cf05da00ec2b98c050d1630ec4ca896113020cb45978991199a217c382857f19b223643388cef186e1d7c17986730cea35144b08b2f1bca15ec1be88ed1a2e34a469e883f068e15cc6028c2f1b2e36e43288da90d2e1a7c227834b050a1154329851f1b62367c3598d868077265447f8d1d12e625ec4cc877d11fe117468e8cb7185e2e8413482730cc2230c58c83210f76206c5fe8663059e0bb45d982d71bca15ec4298d45165e1c145fc856118760cb442f803b12ba301446c8c3705e632fc2898cdb0ebe19b433986751302194201dc98b1a3a15ec65b8c2f174209a4139866111862c6419087bb10362ff433182cf05da0b9466689910afe19c45d982d71332263c4298b2f0e0a2fe42b08c3b065a217c66c8cef0ebe19cc33a88ff112e1c7c39181cd1a8a1084056881308ba25cc4bd8de51b2e36e42ea83b707721d5c3e5884f132e361c01d839f0cb6045407588ff039a225c38f87cb08ba12e44cb839f022a1f043ab82e5132203b43f786cb0cce213413685490fe6043c0ac81f7037a0fe41a68367116e0c9420582950d8211ca076c7ef109a09b430f871112ed03ae60288d9186e0bcc1be88ed1a2e34a469e883f0d66367c34e869f089e0d2c14284550ca6147c6d88da706ce0d9410e80db01da03ac248477d930626344ae898b196e30bc5d0826904e619844618b1906421eec40d8bfd0cc60b3c17682e5199a26442bf86711332260c4c68c031822134461d832d10be3364677875f0ce62ecc16b8de51a3a15ec6dc89650afa2cbc382877d186e0bcc1be88ed1a2e19dc6948d3d17da1444297837f03be344c6928d3907260d1c1468d450485260e4c7822d03521ba24c0c8250e9a172a328cb191b2e15ec6dc837d11da345c6948d3d107e0d1c4cb8d870d66094c6cf8d8b0d3a090c34f8d39089e34941a58d13050a077c22a837f0ca6147c6d88da708220d9445c851906b217f65f6835a822b1d5c409898d0fde2134136861f0bfa152432a8651022925ee65b8c2f174209a4139866111862c6419087bb10362ff433182cf05da2ecc16b857b132a25844098b2f09ae1c144128bf9132233342b0857f187619c4196885f19b233bc3af86730cea25ec2b98c0511b230dc179837d11da15ec68b8d291a7a351441f834712fe262a4bdc57b196e30bc5d0826904e619844618b1906421eec40d8bfd0cc60b3c176898f132a204c26b8825199a26442bf867117660b5c4b08b2f0e0a2fe42b08c3b065a217c66c8cef0ebe19cc33a8d45014a029c4bd895f12ba301446c8c3705e60df4476857b1a2e34a469e883f068e37944cc898f1b72262c4cb8d87073e212c35982531b16090c69c8d251a22341c1f3897d0a8925ee5d08b1906421eec40d8bb305ae2584597870512f6225a4bccd45132a204c26b88250baa1d5c4bc497f931e265440985d50eae135c4128d45014a029c6f28c2f1b2e36e44bc8da90d2e1a7c227834b050a1154329851f1b62367c3598d8692f326446f289990af636e45f6851112f125f608483ba92f7263c4ca881309ae11742bd8cb7185e2e8413482730cc2230c5fe8663059e0bb44128ccd132215fc3388bf90ac230ec196885f19b233bc3af86730cea351405280a71bca26646dc85d50eae262c4ba8c0511b230dc179837d11da345c6948d3d107e0d1c5f6851112f3265c6c3839f10961acc39682531b16090c69c8d251a22344c68381df11de0dfc1b383650a5e080c10e4975932a204c2ea875709ae1f0438f882513220294053897492ef1bd433c49758fde21344cb823d0fe6212c34881bd0776099a4b9c961130d25c63f7898a92df1d0c414880892db265441484d685eb204c17a44ff93221d3427f496b873e265a4b4c1b7053a0a443ab84fe8d63265c1cf89950072248c3ab8755109a0a4424f87f3063206f622e81f7132e0e7c40984b9120e17844a081bd0d6223c24b3c95d0e3e216443645cd932a21342e644ff93221c8427f4965931a257426686df12c715cc2f5496190a626520bcc179136e05da4acc7bb1035255667688ec92a708c42e1494f842a04e448b440d8b4a1032470c49d000a23840cb494b968603d45a04949900226424a3c99706ae)) (q (ReplayFast.packedGroup 6 0xa5416182a900ae035410e807f00fa1f4410d856f0a92043c0b8899700ea192c1a9412d8076265449887530eaa04b4460898a825b00ec173899112621d5c4ca896b0e5a0edc07c8961130e08b440983b911fe04b40c186c303d6262c25c859705be1e7401e8997052a242416182a900ae08740868804830700ec4ca893105ce26443ab896b01f225844c3822d10260ee40ab803d052a1be4154839b00f6035c40a85971315055e409879d131504b622e88a10ade078208dc057073503e647f803b0b4a2634368871112ba265449881a30eaa0ddc24f812c81ef16944c686d10e22161409640c99052135a05dc3f90776185201dc911007502be41286fa81232644390815680bb23fc467896b0eae0a4201dc09100ba00e401d89950dee261c414894909ae06dc14e839f132d02464cc895110ae16f4499898a80bb02ec02e898b10ae254449989290c6618bc2ae405d851a00ec02e898b0972263c099885d132e06b41cf81a912c2261c4ca881304560c940498991047627041d9892f077210a4109872d015e03244c88997073e1cb44e08cb7185e2e84134827311862c6419087bb10362ff45f68bf70ac230ec196885f1316198433182cf05da25845978995131e04cc0f48d1d0d5602443c082be8193121402b86c3057e14040c5810d007a05da057c4b91026263c0998665015e249410b803d01ed017602e898a817726644a888570b7a24cc4c5405d89720a344c781a912c2261c4ca8813007604cc1928991076624bc07c8cb7185e2e8413482730cc2230c58c83210f76206c5fe8663059e0bb41928ccd132215fc338803b07520ecc4e08de512c22cbc4c3898f051a08ac6a28d970af623fc6dc842100ba121436182111a3a2fb45fb856118760cb442f8cd919de1d7c33986750176301460680c9186e0bcc1be88ed1a2e34a469e883f068e265c6c386b31b3e1a7434f844f06960a1422a86530a3e36c46d38da909220d941b383271016015c49f40f9891219940578925014a085c01e85d50eae265c07bc39f1096243c42340c986421eec40d8ba111b2308416887e7168603e45a040bb864a26444b08d1d130e04cc49784b9165e2c646a289950af61fbc4cb8d870cb603241cf857d12ba2fb46a289951b2e36e43a98755109a02c42b8861f0a9a1c6422e851905a20d0c6108c3705e60df44768d171a5234f441f86b31b3e094c34e8d8b0d3e090c2278d39069634941428d1108aa341c329851f1b62369c2488363017503262e5832b0e1201f442581ad04260004378405d931e10844b08987007604cc1928991125e270414681a9132a204c47f80a503d217541dc87e10eae01743aa898712ba1fbc058884d0ae225d202ec997073e212c08d86ab0e5a084c06482bf00f61fec02e88508193301458c83210f76206c4c78961130e00ec099832513222fb45fb8c0d1b0e265c65b8c2f174209a4139866111862ff433182cf05da33342bf86710d1630ec196885f19b233bc3af8673132a0edc41383a9076612e414681a9165e204c1158d450af605fc0c1817b1a3a00f433a85010a0e196c36086bb09421c4c61b82f306fa23b468b8d291a7a20fc4bf870505a203245a080f703810afe4c8839b043a099415f40f781ee03e436e428d931a0a3442b87a913150c964ca88250ffd0a364c7803b026605fc1468215007205ec4cb428d931a2654146897101250a364c6898f133226544b08987007604cc40989670ae605fc47f828d090a1b0c4c584b90fde265c13686f1109a0e7c30f85490c4a00f4280431585a60f92146c95d10da263c4cc8961130e15cc4ba898a8077262c01d885712a224cc49486330c5e15720e9c26d082a132c427403b922200ea0e3c8b7081503ae4cc83f90c2a25f41a740ad8fc6178201dc99501d600e44c782150076265c1cf8999176630bc6a281c7051a26644c78c2f176600ec0758d45038e2fb46c389971bca34740568421064a351401c8cb7174209a4139866111862fec33182cf05da0e7c6cb857b1b7215fc155829d199a0ba418c83150ce225b46838463165e19d4125865b0f760b5c40d8bf70ac230ec196885f19b233bc3af8d151a5234f441f86b304a6367c6c5869d04861a7c69c844f1a4a0d2c688828511da11541be865305e6147c61b8db11b4e36a427c836511721f9c1ac81d2864b26044c8428d8eee261c4b4896c83a730840e8c49d0685071e5d0826904e619844618bed1316379468e857b11fe36e44c68c0312ca15f4597824b0f760b5c40d8bf70eb630dc17981c71b0e32dc5fd8663059e0bb46088c2518760cb442f8cbf19b619b4289875f0ce619d432d857312ba00e44cb839f1b2e15fc155829d199a0c64683865f08f20dfc6d38da90a5e139c1b28114838f2644390882511221da424f41158a220d6424e40eb996e30bc5d0826904e6230c4cc803b17da2fec58c83210f76206c5fb856118760cb442f8bb305ae204c3308663059e0bb44cb839f1316361c42d8de51a3a263c6cb857b1b7235144b08987165e1c1404880eb1306029c05284d7104a2644666857f19b219c4677875f0ce619d432d81150fde024a08acc0511b230dc179837d11da345c6948d3d107e1acc4bc8d9f1b521a7433540eb9a8a32dc6dc898d18061d6c2be87ef0a2230dc29785cd05e60dfc4128cbf06fa077c2898cdb11da) (q (ReplayFast.packedGroup 6 0x51630f851c809b051402642fb93260bf417d44d197ee1a2c60984d081cf26543a180e68c1315d42b981c08a0b12e4409850480bf2644412874d0e4210c202cc05f00b20bea2e0c9951326204c3c189070f82135a2d7c6290b5d060e6028182897f12fc2d744df93321e5c27444b5902e1e5c4b7422584fa18244cc898b044a21743c384de844b18244cc898b126618ac3568997075e04dc1c683850b8212d411289308a431b5c29046098c12262c3138629132a1e0c42689308c13265c35a81370b320ccc1d785e308560e341c245fd930e0f0c10e8079103101ae035834e85b3261c027880b12a60b622fbc6b50bc50ae63918763057117ae231867487130e2416385568b9b0cac126452792ae149a2dec04b0425168e35a86a48b2b265441485948b2f189c4204393930e0a841c9839a8b0b13341ea871912ba1f6a2b8c6ad1182178a2b2cbf70e8e1cea2b1c3950a7d0af61778591113902264c380e11101021e0438089057905d60ba8da68abf1abc2f1417f98420cb207acb43168203d40bf455990ba233a0bfc80302fe11622a4c6b7131914ce48f89948a5f06ac374451399de0d6a275c7a30afa262a263c55f196d084610886aa896f1fa446744b5885621a44cc403b932a1e0c01d44a1813e1cc224ec98f03660294374403184fe00c2244cbf70eb5120e4c88ccd0afe248223cc6d10b4a11ca004c82712b61b84004403b811e00ea1a5c70f0ff10a161a5828488e71abc352446b813e1bb2209c98d0da218742094459928a2d0a22ac9910e4220c43b6412b890204aa227c86119b106be02883c680db06bc0364413931a159c33e8412828f051c4c8444b8b461c2a056c4b501590fc62b986810bf60fc4113443d8b46086c23f86d10a650dce2b981cc86630cc41b94439931e18ac357859a86fb15a444c42b186fa0ac2209c459143e1b9a1f8c6090c1626921f3c24b05ad0efe677834c876b34742b143b380fa17421d3c98f02661d9a1d2c24b072f25845974045808a01820a1c61d02850e4e03d85ce86ff265441484d686fb30144c688a511c2224a1b7c7550ea6120a1b3c0fd01a21eba1b2c87f17890d86348813d130d003e008800f0f910b3e167836e85db17dc176435f859e0bb21a5c44f06950cc6227833086b71d7c33943538ebe345a1a6c75f1a2909d613a88c284e709cc461432d987a0cb2179cbd1103503ae0758996822f045c4c940bb81762662173c3e713310afe061844a8553213439c42a78ab2263a14ec8c9131d0a36464898e84cb23944ca41f1835207c20b9c3a502e5094e4658998846f20944c8832b10521dec15d41ff912226420f6c0bf046d07a605f83be82731b0409c41e78f22131a0f0c33d127906f61f8899480570274015413d90a6265203bc05f00ed010e09e892e806700cc071818f008601820d6c5fd06fd00ee488803a8347192c05d4187911e265a0c2c98d0c6e132c36883b482b3261c07187a081ef1e1422e4093808a03d416c40758aca11740ac889e80bb0994127403b85c200ea02bc6c3042a178a01dc93100ae26444e0805d1316265c1cf885910b600ec3ab88c7030a263403a80390aae0a744ca82a705d21d54426896d11820efc4c386a101ed01d602e803b118e216442d88571332262c357885d012601d431485e2830b262c42d89950faa2132098c1350262084a0c1c35b06fd06060e281c90aea1bf20bfc36106be08720bbc8451b4d05d64598da8827320742e440d5930e205449640ab8f9604e202ec03b11fe169402e89950e9a233a02ec98b1322015c06a817f030a061c0c0803b0072169447f896b119e01743ac8175074e1d5c21c80b701560a5415382d881ab24c406a82e71321035602b803b132e1d5c0bf8185030e06044ca89610ea61d54409862101aa262a0b8c98d12ba1b444b140d98da2187435240d5873e10f43ce803d02ee05d414a810d03d6046a02bc183007616944b5805700720a7417484d7132a175419588290eaa1d5c4c382950552035424f898b0c520b6c3ea807f131a05c43d640d580ae00ec4b58039053a0ba42ea81a311fe00ec02b8039053a265406a82e909ae20a43ab82950552261c195809f01b1068e4c5899505d217543f087550879060e170899082e308c4116832e81ef01fc3d640d5931a257407b40578076169447f817100ae035401d898b0d5e166c314809282e326644a8885709d6233c31d863d109a26520abc4730529024e049899482731f34450412d9a3a349207cc07f0825035602b803b132a24c442a8753087a262a02bc03b00ae217442d885900eb262c35784b9132e0e7c4ca893105ce25844098755109a1d5c4c886210b2e1e7416f88c105b600f4484807f052a0d3c154810d01ba20541cd405781f206a401d85a511fe265449888d70ea61d541db805712be25443e187cd00ea04e409e81ff01aa23044c540d58fa2086c2b7899707d20eec0de898a80eb00ec4ca89310ea61d5403a88c1131501d64b0898700760b9c4c8892f132a0edc02b87cd0f8625444af88ff12621d4c3aa85a512d6235c40980f903521f4410d823d0ade1524087899700ea07b44c583e9077606f203ac1730f3a262a02bc03b05ce26444b080f9132a24c43a98755130e08b4096813d03ce07f402b88c11315015e3ab85a512d61cb4409898707721d543a98157007a) (ReplayFast.packedGroup 6 0x20a4100879b0f2a094418d85d30eaa23044c542519326097c50182f90082192c11a88c1131508064ca88290b961d4c3aa88c11315067600b885d0402015402080a5132a261c3cb8829027a135c4c9819d0f1a0942100c017132a1e5c10089950f2e005c41488630b2a135c0db82c1089a099411e833d0881099600b87970eae09941b0821313261aa2100c987014e192c10084e884cb0cec27442018c7a18ec00b80a7066e213442e82b883fb16642d141f986fa0d5a00bc0170eae07f40fc899283fb265440987830ba907e60fe8987014a005c3ab825f05b6005c3ab81f904020b8c13242db932209f421482db13320fe42d288ff096e042216dc8570573169447f88ce84cb26544cc83f907ca20943fe41fd83fa005c3ab886283fb07e41008017132a1d5c0fe88290ff907f64ca899907ca0fe44c98829049907ae474861a837b1ff41268457132502ae4ca81bd102e264c4628264802f005c4c980ab07f226644c5862b09be2652055c0ab1332265426f862b1315040e18a89948157265405580e70e86294c32140ab83d6261c4ca809f014e005c4c9820103fa07e412f80ab002e07ac4c380a705b502ae4c586af0b4a02ac3cd83bb05ee135c25686290dd6129c1d687cb0f9a23fc081857500c60d441be830c815726543f083e507de18ac3cb895f08e6175426b88ff10761b1c36c8755104224a416f834f06ae154408788b3057202ac32843158f360c92186c4e7044d0bde4ca879b077610242ea42db932a06dc16d42df90f20e3446b42db9326097c1cf82db073e097c30f42db8776016c3bf41eb802e264c10081f903d626641fc899507ca01543cd82d306fe20a42ca81b70b961d4c3aa82db05be08f410d86e5095a262a16fc2130d510b6e460898a84a310041fc85b083eb0c6401c864c83d7188c4c541d7871a0ebc1c241c9932a1e5c064417393260ff418682f6823b0a6418d811c827314240eb411d852a00f42ab8502810b12b43724017931608042a78017131a07e43608961130e2654357881309720eb430e8505014a029c3c187e106ee12c449889090eaa2134238823d0a9a216c1f2821310f60e7c042811d0caa17d208fc49f10f504763c18909062a0f6a033c38d011e0e1200bc25103f21b040fa8961130e08041db832b014e153c09c80170176262c4c389950f0624441708991073e09543968017121e24c43aa88130fc21abc25c850511820b7c0ab890905860b1c1f588ff06ae05cc4c38067023a1b5410e411d8aea019c273821d023a08fc08f822706d610441b4837c82e711e40b98241021a1c041ed4173843a01ec0e486830be904e60fe81eb132a1e0c1cf89310eaa204c3f083b706c221bc11e81090aea086c25785a511fe22bc4c586af0f3a230416d83ad02e611cc3e687cb121204e436388990d620d54459840a8dab013c06a425188b6262a02ec25100b9165e2cb898a8d8326544cc87bd09be18f431d884c8a9f26543c1854e8d1f18a4426454f932a027c4c3881306fd12965e38bc5182e3064101868f094909764cb825d1271000e1018002811b043c2a7808c8d77257c4a883e8800715f43db898d0006238c10e43c788ee180c1e3437d91760df235bc1ab03521b6a258c27909621e2426585ae8c371d0c25145d1846208cc38843eb9332257c4ae83eb0352263228ec4c50fc61f6a051c27304ea0bfc5d9861a805f257439088988023028c01780108947166428e4495933210144cc842703520faa244c58f11fe235a124c1a913162fb4244421984320922103c4a300060c120c5c2310da2081a03cc3d50e2a1e0c24a406f80de01e42e8417d831604340be46ab90f214741c689968b8b23f446743b592a21aac51c85c48487090c1da8d3a820b133408246b1913222dc1aa41898472013c0c446518dd6086a284c03d0a1105e6086818b02f111064cc844109d118e631c840c8c6f261c41484488897086c23d86d484eb09d45e2827304d22e844f18bc68743265c1d088f08727030422542f5854a0e4a026c78305e90046008804c8c4718ac0a44091817e0242232c33310ba23fc232460d8c6e261a064c0c9132917de311861d10850e2613e83888b8f17dc4c7455f8abe263a2b1c27d0ac502b6056899288f3187423c41438286263a1b3c0ff06cd116e3c3860c87c7266422d83e28b6326642e38a550b6117be2f7898c865f0cbc4c7406d85aa01b215cc59f0ca10a2619582b880970a2402543778f120dda20bc789082d0c161828d30857b0af44ac4195931e06a40ca46ab9092266200dc01b0032065a353c021003a065a350c7a50dd512fe3268996894f129c25f469d871a00a234ac0d50d2515c64c785990ae11a064ae872e8cf709042514007800e0e42182cd3306220c12048c99111fa0242339c3950aa519ae42b8660865f169c51b832e8a3b14744694669872a1e9a036c07100d916361c6858c8a93263433d861d0a91199e4ca87990649198647e874d10e1197e44e859112b1123e42d88ff091d075616481d48ca706dc40b8298810f264404382c30aad194631d83d2892b209424a4271932e09541384637847202222dec99704be220a0abc55702ad06660cc8060850f0a1c2de4621932e0e3c30fc669132d022e02d808a8c17263c35386c50bc9112e2b7844a886b10d428eca5b11a10bf642e88ff10e1))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c0f281f10402175c0fe81b91181041623c898c81b300440058bed17f6198c1af82ed01b21342009c751002503666178c2d1316076c4ca8141104a1ab42c580d9180a30446128c17183213b43438105133210ac0d48995132e1d340de4105932a07942c58201020a1d3448e88df11ce172c40689a503721b64460847283b730bc4c589950c56076c617898b0bbe2cba0edc24b05fe11c40f285d90bce20944ca874d13161ab42e984bd0b9613d421b85971236164a072c24b05fd004e23e81ec8023004c0088994802730b41af845f131e09cc13482ff1742092c2c58b2f0dae1ad42d340118026004413482730016262c5f68bfb0cc60bb426880e5057905064c68c030afa0ff2063c0e100e6031a072c24b165e05243148627109a20a40ce87f1010b13ec285402d84b6155a009c01104d209cc617845f06bd00464c880850eae03945d082a71332050400882a71332076c4ca8ba10b32004c17f802d0559004e13d85390eae085401c8471041e26541868013132a01b4415819c8027261c4b089930632004c0388315018d083e21481e1132d076e4c68479131505060a083a517fa076c1768bed09a105064c6827f132a166413982ff005a0ab2072cc2f06be128c005866317da2fea042cba1010a0bfc139800b02820b6c4c880e5072a13dc0a080e5132a2e842698639131a083c5d085990ee214a431e884d10c5083e4c381f1041e262a27bc999085614fc199899685b711c45fe866305da1a2c2688bef0c3a2e8435686d105b5128e13980a305fe26641258863165d117e005866317da2fea1d2c27305fe092c59786d313150c5603f852b0c6d0ab61258b2d165e26543ab83a51052264c2e5806d0fca08f421442a78eae265c1cf89f90072262c4ca879708321cd444a828e84ff2ff40ed868b05d9076e0058bfd0cc503960a0827f131603944ca8141041e076a13fc98d08f2262a107c133042a0c343ae84de82fb0e7c0be41db82822664072898d08f2262a072c1411742264404282ff04e6002c4ca898b17da1ab45fd866305da11e46028c11184a305c60c84ed03b6155434380e50ee2189c314884d054e093413f899281cb08ac1868133042a06a41078421084e26544c3804f01ca09fc4ca40e59326204c1db83b9046e117c1d480e4854f20bc41186ff094509fe5d081eb0a2d050604282ff04e6002c617835f0cc62fb45fd4085810a05041258b2f132a2e842cc898b005a1484313862904fd0506051814084ff20a43f84141985e09fc1af4085932a26640a0824b165a027c59782151742262c2c7802d0bbe30bc1af827f04ea2ecc3ae8085096a0ab42bc899684ff002c1538662828304cc5d98275001609fc5d081410d6a092c59786d7132a1a9418a862913150c564c58627109a20a43dc87f084ff30bc1af866317da2fea016c24b165e11ec3aa84f68023265401682ff04e6002c2b5802d05fe09cc005827f001a30b4008873d00862ecc0288bbb0cbe2ff433182ed062a1a2a2b5c35f0cc60a9e5f68bfa805b09fc1258b2d165e1d04016898f185a2ecc1af85a5054e09d45f7800b17f6198a19cc85710a9060e19c81828833265440b819c82cb13bc48a4111883215bc2fd811102c904be089812e89d7242c44482dd044d060e27581828a93237c2c144838d8a152221ec803129615ac28c4431921610f2044c987013e08b4044441b8ee61f4a0acc987013e0562089c11308610ab64cc82ad08350e1e241838710d5037e4c3809f0786037a296c86b12aa244c296457983ea264a1b4c59f11450c564c3882906d10c26410831486070c2418188728a5318ec36b85a28a0f14a428345519112289c41c454f92be25441f143b382021f3a0d2c1a50765153618d8532833300dc0cc4537999a26442bf867089fb13f45d086bd13150836099820c8a2f07d44cb450b8b521d5428b44c18dbe1302245c13f0915142629c842b0c311306240882d098113f64ca82bd06422c6427e8961132620a42e980e70eae07d44cb4471976616442384503903e2652223c07f088d12be416877487ef19ec18241ff93221c8448581fe87471c843d54217842e10841d183f6851b19b4337891319b109260d58503051a2cbc125895904921b442574503931a06a4456898a89d32644416871d0e9210c2146c28d03561b6a146c4e90dbe06a4146898a89d326340d4898f13161abc0d586d70bc90b5e19082d6896312c42f044e384c61782258c2630e0112be2d281ab08e6262a24dc91d13290ac6158873a8493263c61782490e7511c65dd889c889b213424f82b885070a0c2bc43a783520e9a220c8570b110aa64a88787125108be27185028447088c11789a2820b24143a688d28187030c4c386df055220a408242b590260ad2204c60309350ff66088c24876b26540ce84d70f3221321bbc74303390dae2b385fe86d3261c36f853686c3204c25c850a869f265418c8993036e1e3c26b4337932a1e3c40f426b932a0934409875504d6135a18ac80d09ad0c3600b8996860f0ed44cc42f78d1e24c2089c1130bb50b6e2cc86a48583089c37a84c50cf1099669883071a6508063a686ce833b174c52985d480ab1f941924017802e06744cc833b067a1a444c382010292262a011c99304be280c011805504a3010417c4201802e06744cc833b067a2654348898712c2) (ReplayFast.packedGroup 6 0x41c3c189108a430b844c845178f062442119c2310466170a288c7550ea61f5441944df932e0fe43bf41f3933218ac26f41a5931a18742e581f308160694305807f002e1c22083c9971326041c20c8368820f041c4ca444b8e42112a27ec0950509034669280d10f2513a60c982608997365c34d44519b161142179cbbb05e512be3188dae89431acc34c44518d663682211cd2b1a7d0e2e6948688856b34a469f4279856a198a005c00b0cc508366f2869e83f7379422840959bca02520f9c5cb03e617520d2c1fb071505f624f8278819f04cc0be405b80b6264a065c4af1319030e36b81a4801b029400640c18196033a05fc0bf0182030a062c0c50419026e211809a88e711cc4c741cf839e26321a6c34d132d0ab613f82ac80f303ec03c4135894204d213fc24b04fd0986130889c89071f54426447d88c619da0b9c39f08f9017e02f899080e70e6c3b0807302e50ffe3f285ca8717120c4c641079322041c02f431d89d2265a141c25f0505026e1c583ff063a0862041c09b0f6a0a040418290898f2fb42b2448b88fe076205bc39f005a05e401c83ef07361ca405b86cc88ff2d0c29d8b4080670b2401944738c4e16b42af444f90b2233a09acccb1322113c09a406180c20a521f7c39b008e08721c3ccc119aa0e1a0bec215007205f215bc23b1099053660c814d182d0086010801f1151034606880d3056d04d61df84c7061100ae09a802a815f02bc4c8436980720c6412f81f506a327e448a432f88060fba18dc95d09960d420e8c1d107490bb62968d1085cb2eec1b441078832041a15ccc050915054639088fd11420544172426b8666019a083c107132a266431584de820f041c4ca85ed09fa0c9423f87e4820f041c2f685a5065d041e08389910856052c0eb8996820f265415c826b020d0ae64cc862b09bd09ae4ca85ed09fa2094333847f0fe1049641b82ec820f2644083826b024a265a135c4791319041e2f6899509fa1abc409896104d61e0c2ea87e10656041c42688c103d2179403f830d0e1104964c985ed132201440f082b90d5e0b5416983bb085204c411a86a9024a0c6c18687e10a210ae62f682b90c52169423942b9932217b44ca84fd109a067418d84bf05f2217415c45119182179227ec6270b5a11ca180c2f906010c86435832089eb0c342f14419932a1d0c20c42ed980a303427a82ec80b7097c1fc805a85f3265c1cf899307f2097c0ea805b068501c64c9831900e20be2250c44f09410c3e698830f1a650c2665f830882c7265c2a281630e950c0e4c9825f07f212fc02d8302891720dc24544f7906e07421c8c30b032d0cb630b839086130c2419644f597da1f62276c039007a0dea274c33d0c3d134e1408384897f264c12f83f906010be64c9825f07f20be225ec94b03b112be0d480648957261c03d80e108d90d5e4cb864b06ad128e396806103a90e0642e85ab0702233a223c3d5088d12862bf83be891730341d2447d84be0a6a23ac9910e3a044a054c79b1329026604c80a9128d11c61c7817880bf23f402f418f8eae0cac2e540618eae06dc2ea4047831e011c03042ef997e0bba1adc05106b5075e19981d684f3086c13c887a88bf06d4160444b90621a021d1c3a3132110fe15387d910060d9215bc2b70afe264221bc24b08e22e8219bcbb3066d0cb61df832d12263352206c2a70a850b0e4c3807d009e0f0c04d8474805b0b0c01643eb8ec20a521d9c2c304b60a521d3c42b06660e1208fc755023e2132191c89906fa0c8a125c24b113a0bcc43b82d6874b2fb44c588a705b615f460287d886070c0c32743a3904a04ba0a7c727029d0e4e20184050ec10da644e819280d319a4034878a86b7013c2f94353932a12ac20c4229857a1a2a0e7c229039e01ec0e243518f320e8a1a7c995104a1e642e541c180fe13242658987131a08b40d481c0869b0d544fa8350868723bc035868c841f083c44e82f310ee0f9a19bc0e517760bcc2388ba107cd028e15a82bd0cc61a2c051426181ca0982196ccf106990c866788352862b33c41ad428d90c20a32184c86119b50bfe42f828c85df217c66d42ed98460cb216dcc230e7509d613a8bfa85a309d45fe400b84ea002a139c27317f50af61398bfc856b09cc00542ad85a20d0a153c2d10a2109fe1688bf884970c84177421786420bfa107c24b05dd06963138368801b00340d240cf819e13a20ebc27d03ad0836067839284030c244ca41fd841a263a0f6c2b5132907961d3898e80f3040403c41db92a20faa0dec4a1131d06e618b8216833b06744ca4091818202420a6c0d3076504160088cb7132a205c3a1819c81b3085424540a3921a0b3a008c01101462e841348273020a262c06c835f185e0bb40518ba104d209cc30e8bed17f613444ac824b165e13f42064105931a117c1af82ed185e30b44c58105174209a41398bed17f50416345895904962cbc596810503e2188c4cc41058dae16944ca8533040211cc3a684fb100205340dc8629089503660518ba104d209cc005866317da2fea051c0d904e60bfc1258b2f037a0364008898b020a028c4cc827305fe092c5978995105a0cdc4c9834f087e00e44c581db095e1d5c25f41db84e60bfc1258b2f132a20b40f2841d086d06f64c786b50b161b5c2d3410584e60bfc1258b2f165a04144ca85df1332)) (q (ReplayFast.packedGroup 6 0xba2181c3210f260b64096831485d30c0c1748284864f1bd411385670cf10b6668e82d884eb196c34b83268333361c2bf819917da17ac268865b121a1a5c46a820d077e09d20ccc265061e0fdc1648198862b196c41f831484eb1c1c13a432f8e0e083413ac83f04ea0a1218ac74f09420c5418584fc86531c1c193c20d107e0cc413ac74f040b0c2c04a410184ea264207dc4690409025e07d8101012d0b9619b80e505c907ee6d981fa810f36cc04343259b6614c218acdb103f50c2e6d88086860f362c31f43039b72146a106cdb904190ba66dc83fa85b7144c1c542d9862a0e2a163c46307150b0e28986748567144c33b42af862a19da153c8370ac10a764358d128127024c4c3427f84fe2652058ca050161068e0d18998805700ac4c5428b8c822652039c8e700e5005631986a0801b00540064289932e010c1cf831d04250a1e4ca825909450026481800884ff1f9441287490b9509d63a6882509821b7c0934271932e097c1fc839f063a010c1dd42618c521fc202ac055132909664ca881706ed091e0ef81be81232fb458c8ba104962fdc048898a84871a9c21e4239873605ca11bc98d1632085c11482371296076211bcc051632085c11483fd09160982119c55106d6089a102c4770409088623086e283b313a407040ff8aaa05840ec82590a4a047200dcb2f01fe2ecc5d08b19003611fc110401b97422cbc58c8bb301fe006c49b4131980a2c645d0824b17ee30344c688a7056204c415980fb0979081629282cb081104de25c837a80372cbc4c3801b026d024658c809083a31a440374091812208140e8422584fe30320c4c3a90311083e4c98547041d08863d184a5035902460e88591094a2e84048421f931a131433f85ee843304fc1c7808f074d083e30885dc840b2d0c5a088030a6a0d920f9c223126a268a0eec3f3065d073e4c786d10539072e2568500837f15dc121412d825a108a079c1bf030d039e12a833500cd011e4ca882901cd00de0788177059200dc02340f19b4e36a427c817706c603c407941bf8d2611720d2c79b08ad04c61078bf71632303445382db029a04c20c8c27304f105e61648178831f26543a188170339015e2c7805682fb0c4c2c640db839618b40be409381b6024c10e40ef8986112206dc98701de036a0c6c07d04aa1dca0c1c8b10a8d05f638c81bf076105ee401887481e703cc4d140ff97662c645d082d701fd05e601b8172822b0c143834021804204520a1c9950f060c9207fc7d90e7e03fa0a0c3871a2104ee482858f0aa104de4a5818281ff2c643ec8717054e10fc07f8518826314641534107932a1e5c19240e1842e10da06bc2750281005e00b80cd132902de6988d3306220c2c3f68197016d033e12f8996819b26643cb8857060d02de001892681630cfc1a080b080671e0c01940b1931e0284102409d87ea086204bc8290f061612019c95d0065024615688a6810f36e428f4017810e04f400b408d8e9a171200bc997010e005c4c9899506d220a40734017802e021c4c88831132a1d343c185ca802f021c4c88831002e263c4c98319132a1d3404b898d045606a40488133042a00e40dc87d3084e1ff404689968123005c4c78097131a06a43648991132a1d34043809111fa0d3c24f8870812f26444ca808701221c8447e844b12ba0c6c3ca80b0811b0c0c0bd4087802e261c37b40838972241a039c8110d7e172202bc8e90e8610d2027c93310ae21f415440338e42209428e402b8cfa0fb200fc99304be0c64039401d91d21ccc0454017820e265400b88290f06204c26b401982ee073c2484017930e005c0838995132e07cc00c8239003a0b84083401d932204dc112804f08e20e3c025801d101e1d0c0ce401d84fa00e405b802d01c201ec16180d70cba156c1dc4019930e00744c8804f002e0ebc4cb8995020e263400c838f026e25743ea861d03e60ccc3c180390ac609f40c6841f0856109400f8911005618743a98755119a21340be8057011900ae2e585cd055e06741448237019a0a2c40882c7058a1d840418901048e04240d2813b069a23d43b781dc803f265408387831262261c4cb8017132a041c4c68019071e04dc0bc801d132209f41d78419010e0f0c0f983330ac6109401c818d00661f5430e87530eaa2334426817d047a043c04686250d86064416c8233064e17f44808271050d0076083836d1329006611282e11321005e083813d132a041c3c18997130e033c00e801f08e6013c00b860d011201ec11c82c3013a173c48885cd0772063c3a9875505d223042b8839f00720a4412a82130262245c361859a802f265c4c68019002e050a00cc995020e261c23985170072265c1cf802b131a1f542dc861d019e038400f801d0032120c1f587570ea61d54426874502fa08f408786590d86087c110823305b217f4194864b0426095404b43eb932a041c3c18930812f025c1f544838c3a1ab42cc851105b20cac1264473932a041c1b68990819f2cbc0728987132a36e4083857b1b0e265c22d85211a3a35142948cb706d204141cf857f0066341c0bb852b0eae1d343a98755005a3334460821d0ce2033c2318c2d0cea196c2968995020e11cc241452d9b2e1a5c1068285012a147c6d8874f107e1c1c1df88d5121a08a41078ba10b32171a295c107132a1e0c4984529932a) (q (ReplayFast.packedGroup 6 0x85c0708229121a23546c38d970afe028c17f8d45165e2ecc5d082d7077e034c12280fd0cb61cac181879302ee04b4692831107150446003839f0e9a2094088866710b6216424f826d076a04840db829e835b2ecc58c82d701c20ae438b80fc81232c6410b80e1014608a44868cb705fe333446a82c30cb62ecc602832100361c1c6d38da909f2143c41f836308b2181c0d6808680370c8416d83030cb6342434b857b065d00661cf898f045a127432581a302121512003c99100be0444333894280072654066802b132e0fe41cf825f185e2c6410b80e1014608a44868cb705fe263405b89871a8a263c1168b2f03522ecc5d082d711fe301442b89510672041c4c88ccd0afe23546cb8d8704e20c7400180b7130e00ac4c7898d132a03340838991132e09c46c38d97196e30bc58c821701c208a44868ccd11aa010c2bf833912a2215c1fc839f04be028c17f8d45165e06e40d48bb317420b5c47f8c050eae1d4c47d804f1a120efc003842707ae0f34035808b060a2fb404883130566006c395865b03be0bb409680190669001e18e898d131e08b40d4849d11ee192c02e826700d6087444b807b00b215b2001c8cf0b5608841eb83cd00d6251c5f680910822036c00d872b0a32081c0ef8321055e0a7432d812d0006342402780010e3e0a2444b807d0c11000e6c3883f0e9e2ecc0df83350e4a36a4174825d095e0d6400180068443263c021839f04be08b40dc81a9093a19240ca819d0852100c20287610ca503f65d98b1905ae038460282b10572090c11240b7808e02da079c1b705f212fa069c0d301fa1c5c24382b9062902de65b8c2f1632085c0708229121a265406680f3132e088466688d501460bfc5d98ba105ae301468e80b70e560ac45f686f2816f00ac27f89611a1215fc1df80cd1a8a3014617879305b204b441f834702f6089c692877917da02da122c2c70bd60c246988d3306220e4415c422792c234246a28221048e05ea110c96109fe15340818111097e217417c411190aa02342d0805481e7265427f8829019a23fc015898f10ae013425a8797091a0ce43d881110086218c3f88757047a15bc2d0862f07a60eec44d8997021e016c47d825f01e504464ca88290f2e1ec419c848d096a25440268857131e263406681a911fe03bc43187f10eae168431783d31136265c207810f0a960f5c0118329022107a63bc817a81df261c29180ee835b1de40d68d2503be0a720bdcd87010d05764998857055218bc319855c82af11d411341179b2e12ba015c99311fe05ec2c78995005601243f5884d089e0e1a015c995131e00ac0bd805706ca263408b89931026088424f823b019a067445f87570dc600f425c88070f06140c4108827065621744c3822d028626444cb80730d7a163c47f839f0b7616d41d9815d1276093c1208569055a22c42c382450c8e0b2c0f481570f8a138a156c987132612e410784bb03360d6c2fd80d507dd093e4c98813033a1d5c371803d073e0ecc2da898700861af425c83ad100e08b44f5878307aa06842f0810d0212098c10984a302ae087403d88bd01aa1fec02882a50bf2093c1e5860882bb264c40988590dc616ec4cb839f0d7a12e41d688070f06261c1b38737099e0f6c251870d048208742788399117a1a142a04117932a264c0bd88ff0b1e235c35e85bf026d00ae4c989950f06204c066817b0d7a0d944c384b9131e05740d581a9131a01244ae87eb0056087c4268387022e00040578539008505760bd899513261e0c40980cd06ca0ab442e84d705d6135c4c986bd09720eb44cb885d130e23fc1cf815d03420e84200870106aa098c1be87c10bc10e864c984b910ba0eb44cb839f034223fc39b85c106fa061a156c993132a05ec2c788ff11ae0ab21c3c813044220ca0d0c1a1132505760ae81690cc90bae4c984b912be1f0c1e08906855b204c2df86e284f320944c687830482111c1ea8407019506861ed83d5096105ee1b28b2f11fe264c6838c2f174206841c3857f06f626544cb8d871a3a15ec3c181431a8a33341e185730afa25743f583b1196e09e44a08d9712ce09b41bb817b117e1d920bdc45d06e607dc1d08bed11e605ec21682eb015909e64c9899503420f0c1d88cb70afa050c6668d450f0615ec68e89971b0e0d941c3837b0afe2e845978d07185e0d9c6cb8bed02f72c6410b824b057a09e41af86710bd6196c268890d11aa0efc383883f010e1d3c3bc84cb1a4a08343c982850e560254453830b02f60ab21e1c1a11326050c6668d450af634746c38995070e15fc58c8ba104960d9459789871a0e30bc10b82290146243433885eb0cb60ec465b88d5077e1c1c41f80870ef234943c9872b17da04c21d8c7830e861d921d7c1a9131a25742b981ab0462174422f438b907e1de4043c451099608340438284840b21d410243879322050c4c94141999605020d0c99306f6215c4ca885503410dee40989948343264c25c878712660684027437791ae234c3aa849e86d7051446e4087812a021c6cb872486cb25844c9434d8a1a284c16e404d9266215c24682a90c5e013217bc62705ed0ca611886d70dd109d646a872b06420b6c13a865b1a121a5c2bd8328866b20fc0df83318e9e1c946d682e884eb1e4c16c812d04e90c56395830284c32654414814901860982174c69b010e) (ReplayFast.packedGroup 6 0xfe412f8025073d00c66cb8d1d00b1009e4c7802b016e26540668997006201346cb8c2f1632085c5d0824b014632dc114890d05fe000c0118d450842109c2bf8c050222333446a80531a1215ec4b08b2f1a3a0b0c6c3865b17da04c439583210036009c6d384f9006e0a7407a82030819009e0968d25107e05ec3a787790d360c441068037004d014e6178b19042e2e841258229121a32dc01589950046265c0668111199a2354026803101460bfc05b80031a3a361c2bf83bf131e26346cb839f1a8a10842138c05185e0b6c32d80590e5601dc01b8697041a0a1404a830b0e9e20fc383807b0482014a03dcc2f040e05342634077980a080c4538bed0de501662bf83bf05b6196c3c98303025a349401b883f062207a2029c133040e084406a404d932e2654066898f0046108405b84270062000c4c681a90056097c1fc81e100860eec1e6839f004a0574020803707ae2fb46a28c2f1632085c5d0824b0452243465b8107199a23542bf8d09077e028c17f8d1d05b6361c32d806b128e2cbc42b88ff026210446cb872b040e1e4c3838d25107e1de41984041931a01ec02c81c28063361c0158995019a008c4c38997016e097c1fc839f004a365c65b8c2f1632085c5d0824b045224344b08d090006064c46d82b906120bbc41480a305fe35142bf80ef02223334395879305b20c0c096865b10ea20fc188817b0ef23474692402592c220a4066879707b20f5c43187b10eae022a011c98d131e000c1158995019a06a4374898d132a03344cb80030056008c4c78025014a029c0d181e0804b261c0158023132e26344ca80cd1052009405b800304be263c0d48133037206540f2816f02da00c40db87b1033a02a43ab83e90726154a018c9190131008e4cb802b004a033c05b898f131a265406681a9000608ac09981b9032a0794374816f02da07840118043093a0eec324842907260a52012c0b7131e26344ca80cd0352000c115802b185e04cc0dc81950dd2265c0f08025131a26540668003132e07841cf802b04be263c11581a90dd207940998195037202dc0118043093a0eec325864908520e4c14a81670a8900966cb8025008612740d14025931a0fe468e8d4503c20e7c12f8b19042e2e8412580a3196e08a448682ff032615fc4c388db12c20ae40128313036e032405483e910761854201840507260cec43989a3092200c410983a900a601041de82fb068a361c322827500ee06046664023932a1e5c1cf80cd0056261c414804d0f62218c3ab80230c9a059c2a240d584ca0c3c1038873134604640c440b7800e2652012c3f9016e00941dd8251034502de01186a9017502660f2816d02de0a42046c2fd1b0e1d5c3a7872d0d3605dc10680278616025414240038006265402b8026807b02a43f286bb091d00a60a8812e804f00ac0018995132e097c06683f90b1e23fc0038029004e1d5c4fc84b70d560a3c0b54027805200ac0018995004e033442e8090805326544c7802b131a0334001802710ba001c42d80290d7a06dc069819d06561d5c426823b095a072c403803d130e08b44cb825f07f20e7c138828900d6154c351839b054a0352013c029130e00ac0018995132e097c06686bd0b1e23fc46b88cf05be1d5c05b8995036e00a44c7802b0006163c046899111fe233c46b899705be2634013832b013102de26a846f026e263c4c6822d0352265c048816d02be008c219406f80de1a4a04cc757130e08b44cb825f019a0fe435e858f11fe010c47d85bf0b6e09c40e585010a0e213413b856f001a11742fc835700a21a52013c98f132a03340158b1901c2000c65b80270052163c04683170f62034c4c38991076e34244c68997016e109c47f856f08ba365c05481b71a8a3334467875705be235c6178217014608a448682ff04be0fe435e82bd008623ec2df85b70a02141c2fc8d1d04ee0144085800d05f6143c1ab864b013206641ae871a816f08f40548987131e265c1fc898d03520f9419d88f68053000c4ca80cd005620a4014885b016e1d5c3dc83fe816f216c069885d012100a64ca84ff0afe009c6178b19042e03840518229121a32dc17f802b0006265c12f898d1b0e1af42c788ff180a235c467854905be02343ab8ccd11aa00a447388290d7a163c47f81b7076a12cc2b784a908ba16cc0f188b50a0e149c0e64029853211bc01480fb0aaa04dc2878d091a8a365c181872b114e2fb43794091932e0e7c326816b0a89009e0158003132a265c12f80cd07f2263c4c681a90d7a163c47f8857083a19ac4a887970672233c46b854905be21344c887570ea6239c24684ad0c6600540278987027224a403f822d1256009c1958887104e102c25d819b035e0372013c7b10532009c1ee83d109be15140e286830be1009e00e805b079e032c1cd4019836e1aa2001c259132a0334015899707f20e7c12f898d131e000c003801910ba216c24a8091050e075452980d2803326540668997073e00ac1fc825f063a263c4c680b7130e000c0038043045a23fc42a8019084e024447d81d50eae09ec21488cf0d2201f42d080270fca1602069c1b70769024665b8c2f174202dc4c38b2f035a00ac4ca80cd132e0444666872b1b0e263c00180071b2e15fc6a281b901a63474684857b0121034e0158995016e261c0038003132e347465b8c2f1632)))) (q (q (ReplayFast.packedGroup 6 0xf8c16a82d30376106a030c39707cd01762d581d280b325944c3898d12ba15cc262821f109e14ba029cd8700b100f63658452805706d424940238006262c011842b019a2652011c023131603344ca40238056265c1fc80031316017401e8965130e265402988f9021e1fac4b3826d04be0ccc13885f7023e008a02ec053131626544c880150fd6127c1bc4053931a00f2026c33307f2115c3cd81f9074500f601581b9000604fc0d4899706660e34029803d04fa067c1d383ab009a09c4001827d066613640ee8393134609640be403d800600ac4ca899703520ccc1fc899112161c8400a81db04be000c1c6874d007a07e41d140538352265c029802b130e01744ca800300c212d43a180aa80c320a400183f90666097c31085bd04fa009c0db84d70392069202ec98713221c0c22a40539316000c029842b019a2652029c98b00a603344ca4053800604fc00189970056014c3ab827d03da2642029c00304be09aa015c02b131603344ca402b800610ac015814b00a6075c4cb4053932a26441b689928057264c02e806106f6000c13e88ff0856262c25c813f008626543c1802b131a25744b384790fd6002413689970432014c13187370a72178405684db128224ec3ee87df07e208c437480250f82018a015c993132a1e0c001813f06f609f447f842b097208b40d48025132e0ccc10c805305d6098c2f080ad09b61f143e0848f00c6260c498802b1099018e0018997066604fc1ca842b061a21bc348820b0aea018c3618355075a0c8a030c9930286264202ec98712c2264a02cc30703f60a1404a81170649014e0738002804305043c980210f45013605a80bd0172065418681f280830dbc498400b85a2002a01bc2e505a1000e001898a8063046c15d402590261e0c26b401d89ee0e92003c83f0039000e0018479000616940018007004a189c3148997073e26540668003109a0674409899307f2097c18e88ff089a156411a83bb00450096012898c804f264c35483bb1326097c01b8296804b000c357899509ea157c0038259019a0f144cb839f11fe05244c38043004a097c138803110b603142b787f5021e1d5c2a2818711f6009a018c007000626540a489870abe03340128271132e0fe412f804311fe1abc352823109ea09641cf8041004601ac3ab884d006208ec256808b051204e4069805d0656024a012c007000626542af8149130e010c35786a50d8e1b6447f823109ea09644cb839f019a264c25c88130f060eb40ce82010eae00c4120810d07b60684308885d008200942c14007800e2652020c559056e192a01bc05b073500c61cf86af0972204c28284ed07720ecc049402b895a1e642d740278c9601bc22e402583ee15bc22e4023833a096440981b7060100761a3817a8027192c21483bb1069000e00e899500061fac24f885b019a263c0158013002a213442e8271132e09640ce881301e500764ca80030ae623fc3f5896708ba09b4009898f0056000c4ca80cd132e097c1cf83791322010c13883f9063a23fc3f588cf04b20dac3ab810f0e5a15140c3833b0c961a4c29c81d0802b264441281fe802726540018987099a20a43f5895d11fe02fc36f80ef09ca259c24f85e906e60c9a001c259000500360bb830a8007365c4c78995019a02dc012802b04e200340098027132a163c47f8025019a00ac4cb83f904be263c01180b70006005442e833d06760f2417e82df0d221d5c4c7898d03520a24242807d02da01943cf4015801a004c4c68995019a265c0158003016e009401383f904be263c0d4839f03c201ac2a2839b02d205ac0fe829504f61a42009cc2f1632085c0098b2f100607640518cb70452243417f8995019a265c02d81b70046000c4c78025016e00546848d871a8a1084213819d0e9a01dc66682ef0e5600c200dc87501e21f8c07c8818801b26543c18027002a0094066802b132e0fe412f8023016e000c4c6898f073e010c1388bed003600341e4806b0a8a0e6c0b58061051d00361fc898f035210bc173885d05fa029400684890eae1214178816d09a9006e4ca8143199a32dc6178025004e16440098b2f1632085c1398237121a235405b857f03220d7c3388813097234746c380150d7a3514602823f1006080c0ec86f3114e1cac00d83ad090d004e4ca8023131e03340138013199a25846848d8711fe005401286bd0056265c1fc825f1a8a02dc2bf8cb7000630144c68c2f1632085c1cf804304e200dc6cb8bed091221c40c882730b7e1d5c68e835f11f603fc33883fd121a23541df82db0cb601044af83c9128e007420880db036e08ba020c8ff10e21d5c47d83f9131a06a4217804105ce023403e883f00ca045200ac023132a03341e683d707b21e5c42b8025004e00ac4cb83f904be263c4c681a9000608ac47f841d0b1e0ce4438884d05be1d4c319801511de013c25384f3008203da009c6670026127c33040258056265406680b70046265c0138987006e361c0128d97073e30bc58c8217165a1dac0ec80a3196e08a448682ff12c2342441486bd04be35142bf88ff01de044466688d510e2013447f8997073e2c6459689870ed6076401386bd016e2634602802b185e21c43ab88fb01fe229c5f686f2809b1d5c3958303090e149407d811c806f0e7c414825f10ba216c2a280d302d60d440484025819a) (ReplayFast.packedGroup 6 0x402003c007000a26644cb83f904be0c644c3809f0016253c10a8039073e031c004804304e201c425f84290c9605e41a1400980122652005c999000a001c4c389950016265c1b48743013e265c1fc825f0632085401c839f063a0da413880c708ca01c403584290471002e03e89948013264400a831b093e0de2003c997000a001c0c78368800f050c4c84005800e30144c98c2f002e2ecc0048ba104d20184179800505622fb43794005985e00245d08269000e005c5d980051326018417980a305a21a2c486828d132a1e0c2bd8d871a0e351400581431325002e4c88ccd0afe04d423e865b1a3a1c1c41f80870ef234943c9872b196e1d0c3b240099326258468e8005002e264c4ca857b1b0e265c003898d1a0e30bc4cc8d451766261c597809f045a039419b803701461a2c10a8983121a1054213842102b6050c4c88ccd0a6e15fc04485eb00ae196c65b88d5077e1c1c41f80090942083414280950616365c3a7400981e2007c0bb4007932625840088ba1132a005c5d98b2f066e0f9c004800700162f145e387170c0e183c309899307aa1e0c4ae888510421844041400b985e2fb400e4007804215fc68e8993132a1e0c002801700122ecc5978337002225740038bc5178e1c5c303860f0c2622141ea88210c22020a003c00b17422cbc1f38037185e0a9c48682cf051a365c6c389971a0e264c0a1818f199a32dc09a872b0f26001a010c99302862642008c017002226544c9898712ce0082012c0e3003d008647f858f03ce21944194011813e005c4b3899500921fac42689930972204c35e858f11fe15cc01e8783001201cc419802504021efc230832b041e01441b0860501d2119c2fd40079a4a341c4c98d45058e108c32d883f000e1d3c3bc869b1a6234cc188820d0fee08141424005933200141998996800b012c4cc842b000a00e409f81b9004226640258005002204fc1ca80390eb20c64015827d02c500ae4cc804b000a004409f821500d20e5401c8759007e1bb44c84021931a06a4010819507c609f41c98672802300140258011131a00844cb827d133210ac0d483e308060c641c6825f01360a0c2c6838901760b140a982230fa5008600289951322265c3a6804c803f00d4164804480232664002842b0022018c4cb4011932e012c002802104fa25944c3809f06322664215838d04be0fe404d82830b1a1a7400f800512ca26642158987013e012c010827d071a0c6412f858d05060044015845705a60b543b98066803f016c1c283ab055600ac040801f0b7900ae1fc838d04fa06c40d9801305460a9415085bd074e07bc0184021932a00544c8831b093e0de2002c9990856264c002827d00420e5409f8385011e00ac09f82150f16043c4ca8967006607c44c380bf03ce127c10d826d028900ce4b28987013e00ec4cb402b931a06a44cb894f04aa14f2010c9970096005c01089951332264c002898d035210ac487838d0b1e06a413e8783085600e409f81f1032a067c1d387d3130e0eac118882901da01943d983c70526219c162890103b500860158999002e23fc2c78995132610ac0108987013e1862015c99911fe1adc4c389931332265404f80170ae62574039858f0f0610ac10a813f0e6201dc045818b0ba20f7c44685fa804325743c186df1052025c0a74011802e04ec482899500e600242c78995104a1e0c00b895d006615cc01e80790dde13840c18232800b26642158995002e2644412813f00b200141ca813f042a1e2c0348ba11a3a332c4c88995132615ec683804b196e00444cc842b185e351400b8bb30afa11ac03c802b01b218641668c0300de06c40d9824900c22fb433884d30e56017401085eb011e20fc1a38d250ef2265c12d834906b2361c6d387d908a212843d1832d00a501664c681a903e21f4c4c3823100f60d2c264874d024d00160258999011a264448289950e9a163c4c681a9104a264c215872109fe017c37d80050226261c028823104f2027c104844509560dd41c184ef132e02cc2ab818d08d900164c88017111226340d4882513261e0c39082dd07aa101c3eb84e10782016403f894d12ae08b40658609087620f42fd80510c0a180406f83e1000a04a4275408d932a01f64c88967002a0c6c41940599322261c240843b0aea209400a84990182086c0e08514807f04fc1ca8039042a0c64215809f0cca031c0d881b3050200fa025c9950e862664215813f00b2012c19f8341016214f4021808c809701f402c899904fa264c0dc813f00720c64215804b035206541f1839302e6265a046c6b7130d012e025899680b3265c4c8807d132626644ca804d120a209402c404d9322242c4cc81a908560e34199825f07c6257c390804c80b7264c4cc83f904be0ccc1c6831902aa054c1dd805b097e0d0a045c09f085618641d7873080fb26543c18995101e175201dc27d06660e34215813f00fa0e1412a803a80fb010c284405d9a0e0c243958d0713261c1c15a80d1034d01664b28987013e2634215807700b2051a025c215002e23fc4b28987013e26344ae857307f210ac02581bd071e186403b89670a1208c40d581b300ba095c38882c109ce0d5a037c017176601ba03dc987105a04aa015c18b005501de10a813f0c32062c0da406f985e24345f680d680cb163c47f834c80c726640d4833304a6)) (q (ReplayFast.packedGroup 5 0x18cc46786f10b5600040508433045a04f44c3400f800e00144ca800d0f1e18d44c688ff10ae002c438400d800a265c4c9800d04b20da2006c1071321002e0f88863130d002609f827d0072085404f831906d205cc063844300d20e6a003c0cd132900164ca8005000e20a40618261010a0ed2003c987000e2664004800b00da08b418c899704be0fe4007800d000a26540f58009000e265c1b4400f929e00e4021839f0852004c14d864b00d60bd2006c987001626640f8400b800a11e44c64009800e00144ca8991121600244cb874d10b61fd41bc804d1319002600b89911216261c0038005133226543a68015104a1c8402f834f0fca0144226849f0436003c215800900520afc03684dd0a9d00264c8882512162634209818502e215cc0178749086213144758156800f00e400b88ff000a16944ca89930012001c4c386d70f06007c1bf8829082e165451b81b7049a0a2c1bb87570ea6213445f88790522048c03a80c504c60f5432b8496800f264c4b089971b0e001c1cf801717662e84134899300c20bcc168800500361b4434589950f06002c17089910112244465b8ccd020a15fc338857b1a0e34742f58d971a8a196c008802d032e049446a83bf0e0e20fc3a7869b041a204c14283b9012a0564006401b800a264c4ca87830d5e0072008c993132a1e0c3ab892280132664005899303e225844c34007800a1ab400b88ff0b4a2654010802b0042005c4ca8d871a8a00442bf8005020a264c1708ccd0ce215ec6838d1d0bd6196c00589990d5a0c34003899703d632dc004822d0f06007c044801d0d8e2ecc5978037066e1a2c60280731b2e0e7c012842700621e0c6d38da902ea071c00d40318d2e0834142809506161d3c41f8707077e235449888130eae0ee4016815902c205fc5f686f2804b005c4ca8997073e08546c38d45002215fc002810513260b8466686710af6341c68e85eb0cb6002c4cc81a90d5a0c3400381eb196e1e0c00f808917662cbc01b83370d1630146cb859d02b600940bb8697041a0a1404a830b0e9e20fc38383bf11aa24c43ab802d02c205fc5f686f28057261c3b886270c520ddc226850b08f616cc1b8401d8b4a00744c94021800a1ab44ca89930f060084005899903e100864c3801f932a1dc441484170c4e0a2c3f8401d932a0bdc352401193220b844c9400b931a11e40024009863e0e74210809c800f1b4430e86b8800b001c002898d001626644c88905132a1d344cb839f007208541fc825f03520c6427f80af130e027c11680c708660e0412c806b02c9001e0028997000e002402383688017265c12c83688013005c00389950fd6) (q (ReplayFast.packedGroup 3 0x18a41a9836f033a06dc40989970a8a043408480268013000c1ca86af000e09f423c8023131a22ac1b789970666097c075841900320672003c0cd132900064ca800700021e0c0204007800e264c1b48996800f2654000898f13221d342d28825000e189c02a849b09f609ba003c001131e16942af40058c4e18a413f4001800a0004003845b1325001e0008007000a00242208369132d0026000800711fe001442b862b132a05244c38009132d001e4ca800513221d341714001800a26544cb80010eae1d0c3aa875303ea013c4c94001932e003c4a78007000a2654006878f0c6a26340d48933042a23fc42b82a90016) (ReplayFast.packedGroup 2 0x10644c58001132a001c4c888250006264c3c188130e9a2022001c0cd0012001c4c880030856263c00a80048013008c0048439000e264400189970206094a004c1cf1319001600288ac800f001c011898e800f265400389930f06008c020400780060e54003827d001210ac50288ad0c4e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400089000800000000080002400000000000040044020000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400089000800000000080002400000000000040044020000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400089000800000000080002400000000000040044020000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 77, 86, 90, 102, 154, 157, 175, 215, 228, 231, 235, 250] 0x400089000800000000080002400000000000040044020000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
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
    exact (j3.mp hpred)
