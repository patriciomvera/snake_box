import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1b616c2984b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e6394718c3)) (.fork (leaf 0xda1942682d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xd212422809) (leaf 0x121892)) (leaf 0x1622bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23646b8d5)) (.fork (leaf 0xda19431825) (leaf 0x1378be))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de3ac678cb)) (leaf 0x17a2844e88d))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021e43b839) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe6dc638a)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe17c2d81f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xa213c2684b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdc5b124a)) (leaf 0x1822e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba36c6685d)) (.fork (leaf 0xe21a433865) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa611421803) (leaf 0xbdd742e6)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14622c41803) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf5de4258)) (leaf 0x1d6334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 19 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1742d84d) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xde19c17827)) (.fork (leaf 0x16626c49883) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1de3ac718cb)) (.fork (leaf 0xde19c2782f) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd4da2246)) (leaf 0x1822c457831)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xb4d62234)) (leaf 0x1be27c4d81f))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf61ac2d83b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xeddd4254)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xce19431843) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1be33c4f88f)) (leaf 0x1b627c4e89b))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63d4798d3)) (.fork (leaf 0xf21d42a835) (leaf 0x144858))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x12781e)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x11f80e)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2402803004003004)) (.fork (leaf 0x15626c45883) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12f82e)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 1 3 (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x105e04262))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x14224446889) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1bc35867) (leaf 0x1408d0))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd0d9a244)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1a432845) (leaf 0x11de34270))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xb0d5a2b2)) (leaf 0x3705e0a013a2504601c))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfe1ec3985b) (leaf 0x14785e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe9dcc252)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e635c69853)) (.fork (leaf 0x1021842f851) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xea1cc32863)) (.fork (leaf 0x1722644a889) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e23bc678af)) (.fork (leaf 0xfa1d439865) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xdf5b724c)) (leaf 0x17a2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf21a432849) (leaf 0x12d653278))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x11e80c)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x5b036)) (.fork (leaf 0x15226444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12e8ac)) (leaf 0x1d633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 9 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 0 2 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 16 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c234466851)) (.fork (leaf 0xfa1742a81d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xea1cc1a833)) (.fork (leaf 0x1aa25449815) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1e61d439863) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xd85a9248)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1c23746d8d5)) (.fork (leaf 0xee1bc33847) (leaf 0x125643484))) (.fork (.fork (leaf 0x10ca17) (leaf 0xb8d6a236)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1021fc3785f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xba15429845) (leaf 0xf1ddc256)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ee35c63897)) (.fork (leaf 0xd619c31843) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f63ac5d8ab)) (leaf 0x17627c4d88b))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1e638c69873)) (.fork (leaf 0xf21dc39837) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe45c124e)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be35c4f85f)) (.fork (leaf 0xda1ac3282d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x120810)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x12222408809)) (.fork (leaf 0x15e2444788b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xffdf83ee)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 2 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be33c6584f)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x7a0d40e815)) (.fork (leaf 0x12223c46889) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e63ac71863)) (.fork (leaf 0xe21bc35867) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xced96242)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1c23646b899)) (.fork (leaf 0xca18c22825) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1ee3cc6b8d3)) (leaf 0x13a2544681d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe7dc838e)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xba16c2a853)) (.fork (leaf 0x1422644b889) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xdd5b324a)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1d21a433865) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xbfd782ee)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x87)) (.fork (leaf 0x18628c41803) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xf7de825a)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 8 6 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 15 7 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 4 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1e234467851)) (.fork (leaf 0x1ba1742d81d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2744a893) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021c437851) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xd65a5348)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f636c6585b)) (.fork (leaf 0xde1a433827) (leaf 0x13a844))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xb6d66234)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1021f43d86d) (leaf 0x149862))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x12b8a6)) (leaf 0x1ae33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xd619431823) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1be35c4f897)) (leaf 0x1b62744d88b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1f63dc79873)) (.fork (leaf 0xea1942a835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe2dbe37a)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xc758723e)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11620c05803)) (.fork (leaf 0x19a2744688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x102159) (leaf 0xfedf63ea)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 1 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 6 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c668c9)) (.fork (leaf 0xc21742d81d) (leaf 0x107607262))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x7a0d416825)) (.fork (leaf 0x1a22c448889) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239454869)) (.fork (leaf 0xfe1bc3584f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd2d9e33a)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235464859)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xb2d5e2ba)) (leaf 0x3705009d1342504601c))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f23d4728d5)) (.fork (leaf 0xf61cc3585b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x12a824)) (leaf 0x1ca334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x10218428821) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x10a139) (leaf 0x2023f44087d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1de33c5786f)) (.fork (leaf 0x1ea1d439865) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe05b924c)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1d61b435863) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc357f2fc)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x6b056)) (.fork (leaf 0x15623445883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfbdf025c)) (leaf 0x394368670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 0 6 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 5 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ae354698c3)) (.fork (leaf 0xc217c2d81f) (leaf 0x10d613266))) (.fork (.fork (leaf 0x820e41b829) (leaf 0xba15426845)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1e61cc31853) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12581a)) (leaf 0x1171b3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13b846))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xbbd702de)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x110a1f)) (.fork (leaf 0x2022043e841) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xf3de0258)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1c61cc33863) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3946a8c5)) (leaf 0x1b62ec4d88b))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xee1cc33837) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe5dc4250)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21b43282d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xb212423809) (leaf 0xcad8e240)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x101dfc260)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(bitC h 24 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xde13c1780f)) (.fork (leaf 0x19e27c4780f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1b42682d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xd214424809) (leaf 0xcdd94242)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c6a859)) (.fork (leaf 0xea19431825) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1b235c6a8d3)) (leaf 0x1422744681d))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021e434839) (leaf 0x14685c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe75c738c)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e635469893)) (.fork (leaf 0xfe17c2781f) (leaf 0x134838))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ae27c4b817) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xdcdb224a)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23746a89d)) (.fork (leaf 0xd219c32849) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x11d88a)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x85)) (.fork (leaf 0x14624c41803) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x12d8aa)) (leaf 0x1b63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 8 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c234467891)) (.fork (leaf 0x1ba1742d84d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x620bc1682b)) (.fork (leaf 0x16a2644a893) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1de1bc3382f) (leaf 0x141852))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd5da4246)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1be36c6585b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xb5d64234)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe615429813) (leaf 0xeedd63aa)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe61ac32863) (leaf 0x114621440))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ba3544e895)) (leaf 0x1b62744d893))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xfa1d432835) (leaf 0x148689288))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe25bd24e)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1d61bc3582b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xc658523e)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13a2444688b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xfe5f525e)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 10 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 1 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 77 [78, 73, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xc21742d855) (leaf 0x106605262))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1422741081d)) (.fork (leaf 0x16228448889) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23a4728a9)) (.fork (leaf 0xde1ac3382f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd1d9c244)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c23646a899)) (.fork (leaf 0x1ca1d436865) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xb1d5c2b6)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfe1ec3583b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xeadce252)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e636c69893)) (.fork (leaf 0x1021842e851) (leaf 0x11161b434))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x2023c440871)) (.fork (leaf 0x1722844c889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe3bc758af)) (.fork (leaf 0xea1cc32855) (leaf 0x145683286))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xdfdb824c)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1d21a432829) (leaf 0x13d84a))) (.fork (.fork (leaf 0xca15422843) (leaf 0xc2d7e23c)) (leaf 0x1662ac51883))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x6704e)) (.fork (leaf 0x1922a444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfb5ef25c)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 9 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 0 4 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 16 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 5 3 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1a233448851)) (.fork (leaf 0xfa1742681d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1722d41c835)) (.fork (leaf 0x1aa2744c895) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1e61dc39853) (leaf 0x142854))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd95ab248)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1c23746d89d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x126645274))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xb9d6c236)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xea15429845) (leaf 0x12c828)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xe619c31843) (leaf 0x11762726c))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f63cc5d8b3)) (leaf 0x1b62ec4f89b))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1dc39867) (leaf 0x1458da))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x128820)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2023846e8d1)) (.fork (leaf 0xfa1b43582d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xc9d8c240)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x15222414809)) (.fork (leaf 0x15e27c4888f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x130830)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x13a2540e815)) (.fork (leaf 0x16224447889) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ea3b472865)) (.fork (leaf 0xe21bc3384f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x122814)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235c64859)) (.fork (leaf 0xea1b434865) (leaf 0x138840))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc728e3)) (leaf 0x1ba2744a81d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1298a2)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e635c698c3)) (.fork (leaf 0x10aa13) (leaf 0x110619430))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x20238440861)) (.fork (leaf 0x1b22644b889) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e23bc758cf)) (.fork (leaf 0xf21d439855) (leaf 0x1438d6))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x12689c)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ba3546685d)) (.fork (leaf 0xf21a433849) (leaf 0x12c651278))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xc0d7a2f2)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x4f01e)) (.fork (leaf 0x15224444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf8dea25a)) (leaf 0x1d636c678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 4 6 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c2344668c9)) (.fork (leaf 0xba1542681d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x720dc1a833)) (.fork (leaf 0x1aa2d44a893) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63ac658ab)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x124898)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f636c4d85b)) (.fork (leaf 0xee19c31847) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xb7d68236)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1f63cc758db)) (.fork (leaf 0x1021fc3b85f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xb215429815) (leaf 0xf0dda256)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3646b897)) (.fork (leaf 0xe619431823) (leaf 0x115623444))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x17e2ec4f89b)) (leaf 0x17627c4d893))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ea1d432835) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe35bf37c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be35c6785f)) (.fork (leaf 0xfa1b435865) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0xc7d8830e)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x14620c11803)) (.fork (leaf 0x19a2744680d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xff5f73ec)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 2 2 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 18 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 14 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1742d855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xea1941a825)) (.fork (leaf 0x16625449883) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1181e9)) (.fork (leaf 0xfe1bc3384f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x123896)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b23544c859)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1398c2))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x11a804)) (leaf 0x17e2844f88f))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xf61cc2d83b) (leaf 0x148860))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xecdd2254)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xd619c32863) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ba3344e88d)) (leaf 0x13e2744d88b))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023c4778d1)) (.fork (leaf 0xf21d432855) (leaf 0x146685286))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xe0dba24c)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1d61b43582b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xca15426845) (leaf 0xc4581300)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x2102202402803004)) (.fork (leaf 0x13623c45883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfc5f13e0)) (leaf 0x1a2334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae35469893)) (.fork (leaf 0xfe17c2d84f) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xea1942a845)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1e61cc29833) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdbdb024a)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x128649276))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbcd722e2)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x20220438841) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xf4de2258)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea1b432863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1a233c668cb)) (leaf 0x1ba2744d81d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xfe1dc33837) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe65c5388)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1b43284d) (leaf 0x13666527e))) (.fork (.fork (leaf 0xa212422809) (leaf 0xcbd9031e)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x13a2340e80d)) (.fork (leaf 0x19e27c4788b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1025fd3f8)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 23 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1b61ec2d853) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e27c4780f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e6394718a3)) (.fork (leaf 0x1da1b43284d) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xcd593242)) (leaf 0x17e2bc5582f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1b235c6a899)) (.fork (leaf 0xea19431845) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1f63ac6d8cb)) (leaf 0x1ba2844e88d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1021e43a869) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xe75c7250)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e6354698c3)) (.fork (leaf 0x1be17c2d81f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xba16c2684b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14267d284))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xdc5b1360)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23746a8cd)) (.fork (leaf 0xf21a433865) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x11d80a)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x5)) (.fork (leaf 0x18622c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x12d82a)) (leaf 0x1d636c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a233c64851)) (.fork (leaf 0xba16c2681d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xee19c1b827)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd55a3246)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xb5563234)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1f61ec3583b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe615429843) (leaf 0xee5d53a8)) (leaf 0x1aa33462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xce19431823) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1de33c5788f)) (leaf 0x1762744d893))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63d479873)) (.fork (leaf 0xfa1d432855) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12789e)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1d61bc3584b) (leaf 0x13e84c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x11f88e)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x640a813024043084)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12f8ae)) (leaf 0x1da374668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 1 4 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x105e04406))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x13e25c0f817)) (.fork (leaf 0x16224446889) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1e23a4728a9)) (.fork (leaf 0xde1ac3384f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd159b244)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646a8c9)) (.fork (leaf 0xea1a432825) (leaf 0x11e635270))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb155b2b4)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xea5cd252)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021842f821) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xee1cc33863)) (.fork (leaf 0x1b22644a889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xfa1d439835) (leaf 0x144e82502))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xdf5b736c)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1fa3746689d)) (.fork (leaf 0x1d21a432849) (leaf 0x12de54278))) (.fork (.fork (leaf 0xca13422843) (leaf 0x11e88c)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x6604c)) (.fork (leaf 0x19226444809) (leaf 0x14c868))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfadee25c)) (leaf 0x1d633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 9 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 0 3 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 16 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e234466851)) (.fork (leaf 0x1ba1742a81d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x7e0ec1b833)) (.fork (leaf 0x16a2744c895) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1e61dc39863) (leaf 0x13f677282))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xd8daa248)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c23746d8cd)) (.fork (leaf 0xde19c23827) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xb956b236)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1021fc2f83f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf25dd256)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xd619c31823) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ea3cc5a8b3)) (leaf 0x1b627c4d88b))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e638c59873)) (.fork (leaf 0xf21dc33837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe45c1380)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be33c4f85f)) (.fork (leaf 0xfa1b43584d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x101147) (leaf 0x120890)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1322240c809)) (.fork (leaf 0x19e2444788b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1005f93f0)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x131832))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xba1540e815)) (.fork (leaf 0x14224447889) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1da39471865)) (.fork (leaf 0xe21bc3584f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xcf597242)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ca19431825) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1da3ac728e3)) (leaf 0x17a2744a81d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x129822)) (leaf 0x2023045e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b635c69893)) (.fork (leaf 0x10115f) (leaf 0x110619268))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xf61cc2d853)) (.fork (leaf 0x1722644b889) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3ac6686d)) (.fork (leaf 0xf21d439865) (leaf 0x143856))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x12681c)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21a433849) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc05792f0)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x4e01c)) (.fork (leaf 0x13224444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xf85e925a)) (leaf 0x1d633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 8 7 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(bitC h 46 0 0 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 4 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1a233c48851)) (.fork (leaf 0xc21742681d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1622bc1882f)) (.fork (leaf 0x1aa2744a893) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d638c5586b)) (.fork (leaf 0x1021c428831) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x124818)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b632c4d85b)) (.fork (leaf 0xde19c31827) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11b806)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf05d9256)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b235c63897)) (.fork (leaf 0xe619431843) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x14227c4e89b)) (leaf 0x1b62ec4e89b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1ea1d432855) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xe35bf24e)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1be35c6789f)) (.fork (leaf 0xe21b43584d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xc758730c)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x12620c09803)) (.fork (leaf 0x19a2744888d) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xff5f725e)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 18 3 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c2344678cd)) (.fork (leaf 0xba16c2a84d) (leaf 0x1328b4))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xda19416825)) (.fork (leaf 0x340580a012223846010) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3d03c0748e61c832054068)) (.fork (leaf 0xfe1bc3582f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x123816)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23646a899)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x139842))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xb355f2bc)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xf61cc3583b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x12a8a4)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023fc4087f)) (leaf 0x13e2744d893))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2023c4778ed)) (.fork (leaf 0xea1cc2a835) (leaf 0x145e84506))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe05b9370)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1d61b43584b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xca15424845) (leaf 0xc3d802fe)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x79072)) (.fork (leaf 0x19623445883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfbdf03de)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 116 [115, 114, 120, 100, 84, 52] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 0 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 21 5 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xc217c2781f) (leaf 0x10d613424))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xda19426845)) (.fork (leaf 0x1aa2744a815) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1e61cc31833) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdb5af24a)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x398370680ce18823026) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x10210418821) (leaf 0xbc5712e0)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023f4768dd)) (.fork (leaf 0x2022043c841) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xea15429815) (leaf 0xf45e1258)) (leaf 0x1d633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xd219431845) (leaf 0x11862926c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be35c678c7)) (leaf 0x13a26c4a81d))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ee1dc39837) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe65c5250)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e63ac728e3)) (.fork (leaf 0xe21b42682d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xd212423809) (leaf 0xcb58f240)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xba1340e80d)) (.fork (leaf 0x15e27c4788b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x1025fd260)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e32c6384f)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x420740c815)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1da1b42682d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xce595242)) (leaf 0x1de2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ca1d432863) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ba2844e81d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021e42c839) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xe7dc8250)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b635c698c3)) (.fork (leaf 0x1be17c2781f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1a233c2884f)) (.fork (leaf 0x13225c4a889) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xdcdb2362)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c23746689d)) (.fork (leaf 0xd219c32829) (leaf 0x13c848))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xbf57723a)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x7)) (.fork (leaf 0x18624c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xf75e725a)) (leaf 0x1d63346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 15 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1c234467851)) (.fork (leaf 0xfa1742d81d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1aa2644a893) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1021c437869) (leaf 0x1418d2))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xd5da4346)) (leaf 0x1e22c457831)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1b634c6585b)) (.fork (leaf 0xee1bc34867) (leaf 0x12363f272))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xb6565234)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x102a03) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x12b826)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1be3646b897)) (.fork (leaf 0xd619431843) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3545a895)) (leaf 0x1762744d88b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3cc71873)) (.fork (leaf 0xfa1d42a835) (leaf 0x148689510))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe2dbe24e)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be36c6789f)) (.fork (leaf 0x1d61ac3182b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xce12423843) (leaf 0xc6d8623e)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2444688b) (leaf 0x168eca592))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xfedf625e)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 1 6 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xc21742d84d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x14227c1081f)) (.fork (leaf 0x1a228448889) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239464869)) (.fork (leaf 0x1de1bc35867) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd259d338)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ca1d432845) (leaf 0x11f637270))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xb255d2b8)) (leaf 0x3705e0a013a2684a01c))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xeb5cf252)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021842c821) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x102139) (leaf 0x2023e440879)) (.fork (leaf 0x1b22844c889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de3ac678af)) (.fork (leaf 0xea1cc32835) (leaf 0x145683504))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xdfdb836e)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xc357f23c)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x6a054)) (.fork (leaf 0x11e23445883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfb5ef3dc)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 9 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 0 5 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 16 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 5 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xc217c2d84f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44c895) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1e61dc39833) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd9dac248)) (leaf 0x3642e85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xba56d236)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x2022043f841) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x12c8a8)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xe619c31823) (leaf 0x11762744c))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ba354668c5)) (leaf 0x1b62ec4d893))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xfe1dc39837) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1288a0)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2023846e8a1)) (.fork (leaf 0xda1ac2682d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa212423809) (leaf 0xca58d240)) (leaf 0x1762bc5582b))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x19222424809)) (.fork (leaf 0x19e27c4888f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1308b0)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(low h 89 [90, 91, 93, 81, 73, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xea1541a815)) (.fork (leaf 0x1a224447889) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da39462865)) (.fork (leaf 0xe21bc3382f) (leaf 0x140850))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x122894)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1f23646b899)) (.fork (leaf 0xda1a432825) (leaf 0x1388c0))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1f63cc758e3)) (leaf 0x1ba2744681d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe95cb252)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635c69893)) (.fork (leaf 0x10c15f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xd219c32863)) (.fork (leaf 0x1422644a889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1e23bc758af)) (.fork (leaf 0xf21d439835) (leaf 0x144681286))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xdedb624c)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fa3746a89d)) (.fork (leaf 0xe21a432829) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xca12422843) (leaf 0xc157b2f4)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x5702e)) (.fork (leaf 0x19224444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf95eb25a)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 4 7 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233464851)) (.fork (leaf 0x1ba1742a84d) (leaf 0x133836))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16a25449815) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13e675282))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xd7da8248)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xce18c23827) (leaf 0x125643274))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xb8569236)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1021fc3b83f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xf15db256)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ee37c6b897)) (.fork (leaf 0xe61ac33863) (leaf 0x13683c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3ac578ab)) (leaf 0x1b627c4d893))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1f63cc69873)) (.fork (leaf 0xf21dc39867) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe3dc037e)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xda1ac3284d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xc8589310)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x18620c21803)) (.fork (leaf 0x13e2444788b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xffdf825e)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 2 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c66891)) (.fork (leaf 0xba16c2a81d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x7e0dc17827)) (.fork (leaf 0x16625c49883) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f63b4758cb)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd45a1246)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1be3746d85b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x12163b272))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xb4561234)) (leaf 0x17e27c4d81f))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ea3545a875)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb615429813) (leaf 0xed5d3254)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe619c32863) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x17e2bc4f88f)) (leaf 0x17627c4e89b))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023c4768d1)) (.fork (leaf 0xf21d432835) (leaf 0x146685508))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe0dba372)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c237c6789f)) (.fork (leaf 0x1d61bc35863) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xc4d82302)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x610a212422843084)) (.fork (leaf 0x15623c45883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xfcdf225c)) (leaf 0x1ba344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 1 2 (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ae35469853)) (.fork (leaf 0xbe16c2781f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xde19c27847)) (.fork (leaf 0x13e2644b893) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdbdb035e)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xbd5732e4)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023fc778bf)) (.fork (leaf 0x12622c41803) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xf55e3258)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xda19431845) (leaf 0x13783e))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1da3ac668cb)) (leaf 0x1422744a81d))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe6dc6250)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1b43282d) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x121812)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xda1341680d)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x102dfe260)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 12 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 19 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x102c5248406812f025c13a89cc887734cc6a344399b3a08b46cf44319c4610c21f5c3eb1c5910c61f58e2a885723c44ec43b188be0ec220ac6ab14be1ab2208c65b0c450ec64ed857907610fee49c8a8f126d0fde6e984c91ba90fb670b856b1c310fae71382471c510f6e1ed89cc87d31cd439981ec87b3213c1ec43e7935627021edc6a514d61a9a1ebc3d713950f6642681ec836306c44e743d78d2629ac34843d39342268c4f343c7893e28f425043b193b607541d8436186c2275a1d8c5570a8d0dae4ea836b147e0d9a1b5c36b13a90e961238588812f025c4e842a7854e09da188c311061607aa046c08d0c7a275a04fc49b0946027c26281f0872f276c3978395932625da1c9c28103b609ca1c8c1cf04ed06ae0d589ce871b1a5c4e5438b8af214fa1afc87f06bd0e1e45c88b113cd0e0e211840906cb0e9c1d481ea86c3069442e835f910607ca1aec63d0c72272c061835981da03bc0f84355933e264c2a34353907220f40f6435193a208ac5118226807b18e401e842313950d3604a89d0834b275c42c81a510b90d0e1958333873e0e6c0f54331939610b4196c07f01750cae18b82ba864f0e941d181ea863b0dc41bb81f0862b392472c42b5856a329a183c2b519490c1615a8ca286070ad46504301856a327a12ac25517810bfe12a8bbe85fb09545de42fb84aa2eea17cc2551771096612c8bb285ef09645d842f584b22eba179c25917590bc612c8baa84bb09745cb42ed84ba2e52173c25d17250b8e12e8b9085bf09745c742c980162e1a157c2af16690b1e1578b32858b0abc59842c3855e2cba0bbc17716290a2e1458b0485830a2c581429985322bda12dc29915e9095e573825704b62b6215fc25715a90af64e487aa807b18f431c803c8577106c20442b98cea26cc3b5403d939600f405d4099813207aa15bc0e313990ad664d80011939069e0d389ce856701fc03b42b1920a241c0f6429b935a24ca141cb0d161e023e31d808f13ad09d632289d884bb2e2c0fd8b8c84b32e9c5d4813b827627420afcbc302be2f1212acbb503fe2eda129cb7716ea2d2c50a8b4c80172ce40058267055e2dc41298b25166a2d1400582af02ee2dc41298b7316b22d6c5a58b4d16822ccc1588b2284a72d8c5b08b1b14262c72005c2b3056a0abc59b826716520a6c58c828b16160a0c12a825904ba09d4129800b1cae395454d400b80162aa2129c253156d09d613a8ac084bb0974567425984b22b7a12ac25515dd0a0e1418afc856b2ce45a442b3855e099c0bb8b5d16be2d2c5a68b39168a2cd459382b1962a2c345068b0e84af095c56181f51589095e12b8ac6855f2cac0fe8b2c84cf05dc14d8b1682ef0abc158826704b6095c5748aeb15c62b5c56c8ad3158e05dc56242b185322be2157c28b160d0a6e14d829905062bea14dc28b16110a66578800315e50a2e57f81f916010a0e12a826715d9095612c825515b9096612e82591599097613a825d157d09d613a82831caa394c54c428380162a9a13ac2531569099e12a825b15b5095612c82551595096612e82591579097612e82671ca6394454b426780162a9212ec2531565096e12a82571591095612c82551575096612c825b1ca2393c54a425b80162a8a12cc2531561095e12a8ab904ae09647268e4b152109660058a9e84af094c556425584aa095c7278e4d1525095e0058aa084ab2abc129c9c71555002e4e18a9c8013002452d800a849f002452c800a848f002452b800a847b002452a800a845b0024526800a800f002451b800a800b00144fb800683ff00144fa800683fb00144f98006800700144f88006800300044f7800283f700044f6800283f300044f5800283eb00044f4800283e727244e289e283e3271c4e189e083db27144e489de83d7270c4e389dc83bf23dc00541a58f66001a0d1c791000506863c78002833f1e2c005419d8dd2001a0cdc6e5000d06663718006832f194c00341958c92001a0c2c61f000505f630e800282f7183400341798c16001a0bbc5d70005059e00385d50009054e00385d30009054600385d10009053600385cf0009052600385cd0009051e00385cb0009051600185c90001050e00185c50001050600185c1000104fe00185bf000104f600485bd001504ce00485bb0015045600485b90015044e00485b7001504462d98008821f16bc004410d8b520022070c587001103762c2800881b7160400440d98a56002206bc4590011035622b8008819f0c1400240cd86020012065c2ff0009032617e8004818f0bdc00240b985ea001205ac2c9000102be162800081570b0400040a985760022053c2b70011029615980088147051c00240a1828a001204fc1430009027609f8004813704f40024099822a000203ac0ab000901ce053800480e30294002406f81460012036c0a1000901ae04e800480d3026c002406781320012032c0750001018e038800080c301b4002405f80d6001202ec0690009016e033800480b30194002405780c60012028c0610009012602f800480870174002402780b60012012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x330a17ec56b19a10bee2ac8cde85eb0bd417d854d19810bee2b58cce85eb156466e42f385e60bd42a68cbe85eb15ac66642f38ab2336a15ac2b505e616a464542f3800e3262171c30705c616a464442e3800e325a161c305058616a464342c3800e3252160c303058216a464242c1800e324a15fc2bf05fa0a645d082f4857f057c5e5428385060bec17982e3173d0a0e0af8bc884b70b0c2a282830582096c15f8574888f361c2128d84885710ac4e6844713a912b6440887d095a0d7a1f0c5570ada15a41f044b389662742284c1f9012a1422317c27f024e0822312c1f900fa01da2a3c93b0a46275208bc1fb08c6047408b451583f2025403b43c78462048428a850e8597131c1e3416380020b4c23082ca826b07ec0b18135022d0f9e00483e68a5b0a041c844cb8e3a070c5bb8b750d7a1aec2d78105139508f6286823d09960df4296454384de28a413940c98192033c24f414b83fe131c09781b50246052a073c9db0a8e292c2a140e381c6039a056c1fd0159188e38889ce8c431c5c4e7461f8a8e276a30ec715139d0f461e889d68b5700043ca4247848e269a127c24f0b5502fe05f89ca8c371a4c4e5461983fa196230bc85f13ad185643c89d88c27216c4eb461180020b2a307c85d13ad1836001861a8c1707ec08b43cf879e275a1eac3d513ad116e116845a8c1307e403b40c38186272a05dc0bb139502f605e89ca818303044e5460783ea00a2184c005061118160ff814a8c0308f429641a98352273a2ffc1fb0dad089611289d0844f089c4e8422384462742114c22913a117f612789bc86db0db44ea45f990e627622fbc97913b517ce4be89da8bdf00244e045e592ea276a2f1c97f13b517864bd89da8bbf25dc4ed40df81be27322a0c54113b5177635589cc8bb707e431145d98d5e27322ebc6a51399175635689cc8b6b1a9c4e644cd8d522732173c0090b690b1626584cd13c90a6617382c516fe2e045bb8b7504a617541628b7f04a62dd45bb8b810d762d8c5b38b5116720a622eac9cb01ea2d845b38b5116720a62162c2c50baa175c1628b3905322d4c59d82c30a8a0a0c160825b0aea0afc56889fd15a5175e1628b4d16a22ce414c45d596962d4459c82988ba7073c2e8c2a104f1173e21488b7081511a623481ea81cb03944e645cd939603cc05e45cb80be07c22e4c93b14fe24ca2bac57515c90fb61f68e1c8b8f0fb470d42c5858a2db2141c283162115162a28b1e8b8b00dc03083388b870c344ea45c193ae1e8446688588b7f37dc2918df88b7b081c50e820a8b77147428689e48b731e8443043799a1e0de468845b79ac222146b145b3812a276447289cc8b630cdc06483388b5f1c940e581f30b5b00140f845a999020a9463f45a7867e27ec19d45a386ca15222cac59d04f106be0d789ce8b2326344c389e68b132754186843f0a4d161e16e856909351616440887d13cd160e41d883f07170e2c4ed458185b2131424f457b9396030c4fd80be87c325ec1c4c83b13ad0a9615289d086d30a1413742c982ba09ba133c3e1110a275a12ec36913a909660fa85e284ab1be437881ec82ef343c1c48d10801715ec2c0825504b20a2c5d2825d00162ce40bb8b410592094c5aa400b8592094c1338b5916de002c5c4458182be2f3a2bdcbd117bd0bb60af8bcc85170bb42bd82c516de0a2c1338b5a8af72e141628b6b16c22d8c5c18b77142e2dd2162c28b16ae2ce414cc25716790a2e12b81771685095e162857b0b020a2c14c857504ad16061418b128af71514590457593aa15ec2ba89cd15c6180c570457b939e2b8c02a8ae08aeb2b840298ae2800f32340038c8e8ad7331c0028cc88ab3335418d8cd6888715644e68d910886364a2accd910856364a2aacded0a0637ba1f6c3ed1c32156470b43ed87da276a163ce39049e38ea157ce410012390a133c177168e0abc2a28267164905de1638555050605da2aac54516450a0e58682831396022c587454d93aa32ec1778cb8844308844e845459636025c58e453f96ea2ddc36486c503e514e646488c313cd14de09d8097044114d64eb8531150e217a298c85713ad0e660e689e48337273c252819b0e210e3e1cc838f03e1137e4e8813109bd14be4ed8975150e25f2115c22b13a114ae49a8a6f127914a63c086a48a4f275418e81f1008a0daa292c15d09ee062a28fc8fd11fe07b21b1c04b06c506564e686a9032a146e35a81f28a3310fc205451783a2074c0f54515941e0822287c2310242082a285c35903e200d4062450983a601da279c4c5098e07c2277c82f106a07ca070c9d70f4222dc420898f09c1037600280e101ba0c22275c9d710ba29e442f4195939a1aa40ca86a489cb0c7419c44e190b2275a26fc231045112ce1108227013612c611981f0895f022405d44ad8e3e279a254c9470f8224d2253c205141208221e3c123078d129638789ce8927131c091849e891f131c09184a080a7014c4ea448b8d961b344f344898cc222ba1f6ce171c320fb44ca89d6890b1c5452f871288ff15a41e841ad943e06b2232c87513b10d9e1b389d488b32fec6084457988a08dc62340e781ce273222ac86113ad114e2af8208889b20b422644519c0208f4701444f946609ba226c6b911f103a607489cc889707cc3ce886081c7273450880e2889325e453a897e84eb)) (q (ReplayFast.packedGroup 6 0x1e8e044808b09c11e664e580bd141203023cac0830466082a3c8c9cf053e04e40d742838ad20a0a0f4c72d13a207a414f82768caf34641bc42bf87d6193c2188790801704a432b800b037a2f82005c2bf001516fe6d484791b5504a65cc812917350b1e2df89d484b70b1c01f825a8f2710bc4e547919c6e0aba30bc61713ad1e3e0ad876689d3057428984e88f1b272c142802d01751e2e09381888f13056c35c43b3877e0ecc05d4041808200ac30347879232245c0f940f596ee03d45ba477f8cde19cc0f6476780961ae6016860682f317740bc85d68d6f1adc35c89e68ecb275c17087618c7213823aeca6508a91cfe4a3873e85ab0b543ac4165939e01344e78521027205940d346d983da095437086d88eb30bac308442f885e23444eb47578062181a3aac54b0a910dfe1bf81f08ea715cc4f247438af21522386c09500ed158e048870c850702243a142578ac6093a129c25704a60a0a3a8cd1919da340a02bc0bf00ae02ea0decbf5037a2fda36cc2b10db11d3e2bf85790c391d3625c8a3f09791d2604184f28e7f140c39f474597ea1c945fb417b82f612923a1c12704051d062ab85488e7b241439e473f824e12820cbc455032e138239ec7970b551ce6192831f03d51ca60f181e503d51c5e0eb81d903d51c5604980ac8e272fd438e8bf68e0732a41708caa8987130c381471186b202f230ec5e1151e17da0bdc17b0c39023604686390175042e5bb8b75020a042c0f845ff8bfe07b236cc1ed0db217fa387cd591ad91c3603c86088e1735b46be4709883e1022382cdbd1b963762203c43f080d099e13381f08e0713044f24701881a291420446fd984630e2379c62d0bb518a631485da8ddf09b451382728bcf179c12c44cd8bb229a4266444b93ae0d841af86370895185e1af81f30f3a185a376c9cd0d6619042ee46eb93ae1e844ce84e08dd3190c2ed46e78df60da2372c27d052e09ca371c9cd0542037a36fc1ed0daa0962356c1e70d591b760c58a1b03211b5e2f482588dab1bcc37781ec8da705640f546d1853e09e2367c46308c207aa257c02d095d11e6484847913b51b3619c8a3b067911a64eb87a10c9506b604789ca8357273c0d681aa88cf119c23444af93960a342574587824e140416e8587149e1262365c9cb051a01f405d46c780621aba362c47708ea07aa361c501024e061c51281888d6b06d40dc81f08d6302241e846af85ba140419b46ad853e0a140a78278831b00dc0dc818c8d57276c4c788fb0bbd195633685da886710cc46689d68ca302244eb464d9202240c0f6464b93ae22dc27046499396030c50580bc860736b46c483028c8f35946bb46459a76355a31fcd3b1aa118f668a8d2a8c7733a467f455999d23412180c3010ab118ce6258c5e8c63312c6324311862230d22d7cc1f186916a660f8c3a85f30be4608456b97aa2fb20afc15f17cd15365ea8be685e70b043268d6685830b043258d5285830b043248d3c85830b043238d2c85830b042d48d168583001c2b58d00800f153416082f3000e32c22a6c54d19d50b0619382c10c8a31da193c3270c7e3182193c3270c7a3132193c3110c7630da188c3110c663082188c2f90c62304a17cc2f105f22ff2178c15f05e22fa2159c1f900260c9c159415f85be057c5eb4029801e00340fa804b062200a2226c8c7045a113203bc1f900fe079403b45758e3a070c2d74411909e18a40fc87310c8610422aac7870e710c564dc87ac84af095c32a428384ae2d9c141855516f90b7e12b82df062a2da21f6c57507d9114622886508d5315d432846a79ba2377a352cdcf1bbd1a8e6e88ddc8d43373c6ee469f9b66370a34ecdb31b811a6e6c083068d3335746b946979abe35c234acd5d1ae11a4e6998d488d23342c69046839a1a348a340c2fd19e90ad663582b48cff31b415a467b9882315a32dcc4318b1196660c8c2a8017002c60446578016301a32acb6705bd095e32a8257167d195659d8b52855f38c415742ff9c5e0aba17bce311c690bb67178e3485170a2c5f842bf85162fba005c28b00162fca14cc2bf17b10a2e32a82ed05fe0bdc14c828b1745195615f8bdc8ca70afc5ed42af9c660aba1f5ce2507d50fb670a83ec8ca3384c1f645c79c22171a327ce0f0b8d11466f584508aeb37a422845459bca15d2221cde30a890c1e6c78306860b363418244399b1610e42218d96887310e46d1464d9a9e192e69c86499a52191e68985a999fa15ae2a68ce685fb32dc17e42fb996a0bea17accb305e9156665782f28a9b001c2ac856b195a153465e456b8ad6332a2acc55919b10ad663e82b485c731ec17142c398f20b0a180cc750581001e3228301000e31cc2d48c82800f001c648464598ba18fe624863d986618ee60e8633981e18c65fc82f997ca0bc60af8bd285bf2dec141415f8aaa057c17c82f1173a2de416f415f82be2f1a2aacb65062b2cec5a7425b95a6096a163cad104b50abe18a82af058e38fa157c2af1c8d0c5618a8555058e38f22aac2af1c8911462288dff0aaa37d2228c4511c1115d62ba8dfd0aaa37ca2bac4511c0d15162a28dfb0aaa37c22a2c4511c090c1e18384431b350c1e21c8da6860b0c142218d98860b10e46d243038606110c6ca43038872368217ec2fd0606153466243038ad6334a17ec55919c10bee17d82fd0a9a) (ReplayFast.packedGroup 6 0xdfa30bc14d02a6185a33cc67913ad089e04180c48137274415082270136088244fc231041119e633c836090ff275c43f889e91d701cc1134833812620ca474c235045e2792008c01700220d92473c09301d123864e882310262089246fc5130a8d236e4ea836d1406097246ac72f0e6207b2277cd0f09de344226bc52309ae24ea34fc52113a90a46638829118dd0a2e34f828b11a62faa145c28b1805234e5fa8bf717c628ac5f048d184fe05742e946bd8d7a1afc0f948cd83a211cc3e548c781120a3410188c1945a08020c8c049004e064245ec9cb0502072a196c9cb065a07aa3b3c1610ecd22e6336867103d922d60dd81b713c9211e47d83e9130120d631585da815b07c4258808700e320d40388847015922c65e8856b17fe30040de8be10a99113e1428271889e09c2456c60f084922a621f873904e91b460e786d080ab2394215840a80a7015402989cc90a321444ec489f8f3e0fb244ec42113c9226e140826e91330824507820a8cb7196c6188c3c912f22dc42088ae912b0a040ed82788d3b15b44c7881c826b19b433882b0823f047c09a45fd96c22ce41294059893e063c0c4805909e50c1e18385fc85eb0c1c34e42c385860bd234fc28b180917f62fe869e912717f46df42fd887235946bd42fb85f61c0c17e8cf691230bec67947cf85f633c221cc4390f9d0c166bf830490e715fc4e845238a462752326c98f0c9904260a181088e2b008438a47c98cbe1f22400c8370c5a200216ac31f07360b52358c9d70ad21ac21f3c95507cd1ffe2bc87fe8f7b27442bf87bc8e9705243a547bb88c20b5239ec7c10e791b9e37a86e68d5b167435646558e5618b432a42b3801a0aca190c32110e511d63e387ba874711d41d147b590962002067c7b513ad031e06380cf096d15ae329856a911b273404980e490af215c4e848898fae1f540f6487b93261782238c47108e607aa43cc72d0bbd21de30881ea90eb263c4ed487388e21d62438cd7d060921be2bf85e290c3276c483839690bf1414127485d91f6263c2f1485b9076276a3ddc5fb0f7519762fd865c90b31ea419f461d8c3a276a42bc2a106a11d0e0f3874290a711ac23681ea909f10fc209484d8a3e14aa223c4470d39180e17882f908b206f45f043e587ca27642db89d680ab015430189ce81d327340728a0301d1211e033806b040d20e64e580830af501d66b487cf1af210e2038c07100ea081a41ac06d00e6081a419c0210032274415084b287cb35841f28d628e17008400f8b7716ea042c07c89cb0f5a2732323cd590e160c12181c647060520c645d88ae905f06444ff818e905b106c4eb482b898e04c43a646f382ae056c0f540c18182272a084c3530de5040e2618103021213ca414c20300de0822413cc39189d08362b4808904191f4e4e58b4d0fa51c162a285fd0e09209602180bc904706e40c9476193261d821f3c78507cd208611f81f08e2b0d6438a44b1846212c2257c9cb083e12bc4e5481f929e25542c2481d93b615e40ea80e687470e8c168830b0eb10b1607880f3058a0d6220ac4151399206e16883409033181c0f54747988a1d1c6234817850a062a40ac33b14720ce20e2c1c503922792409c5b10b8a07c2408c5fd1b79038604480e0901f04dc3a646798c6a07ca33bc6790cee07b2406c0890116192a3d3c42b11ca1e9c4e6480b808a038a0d6c7710c72186a045c08b0359139618784e4844b27441148a11044920261468202900f00d40f848058556069a401c6f5139d194620f83a10e0110ce21982810f3203144658650900319bc37447ff93b615fc4ec88490bc1072e05d806d0179070e5fa8bf70386072c0f8451b8d66146a3fec189013a062a3fbc2d7067d1fc607880f313c9015602a89d48fdf0a9415085dc8fd713143f4c2d909311f8e09387df80621f760ad818885df0bbc4ea47d384a60b7c07a8b608ebb155c3a1469b86661c222dfc9d713261d921f6c9d70eba184a14cc12917c6273c5e881bd05322fac5ff42c7858e0fb2223c4470d350c0e2df84470605110e16384428873111c21c46538252194a180c7030601001e094870304b6001c68242f58e060bd217dc70305f51a0638186808fa304a414c428b82520a2a188c12904b60c42160c25b0e0604a4160415f84b604a40af43278252096c19342f98252096c17c42f18252096c17842df8252096c16f42538252096c129465980161962354c2c70d51114616384508a8b0b1c2a2469f8b7e1a7a34ec5bf0d390c162238304860f111c6c183068f9f16fc6d745fd8b7e36c22c9c6630cce07b2288c8d30bf911062be851108820ab42c982e68f9b198c33382b08f9704dc305452d854214b226ec4dd0a060fea3e4c7710f6d1efe0c48059031d1ef609c82288cbb197437c82588f67275c0f687b30f2e13823ddc65d0df21b5a0b4c16902d607aa3dcc45718a51d2e4e6814d0bea06523a3c74b0e8e07ca3dbc7810dea1daa060c0c113f202fa3dac61314ee183a3d9c843108a07b2361c039051a1b0a017c9cb084600bc05d476191761d823d8c02f0d991ebe189831903d5150e14085428f5b2ddc35d8b7486571684195479b939e1e04310464d8c9a07b43cd89108f0f374c3c38dd48f570a8413947a986e60dd44f247a793aa08cc11885270f4b0c74174836c811f0b841e5808f09c1))) (q (q (ReplayFast.packedGroup 6 0x186632086189383073c49f47859382185a2f7c7850bdd116622c85a894730c3428c4a378542079c37746338622115c3194489935a1f0c472848892fb22ec330897c946b190c20a429985322162458c8b110b125d668d89749467272c01c8285017928c64ed82b1142928be23c845f142928b637985d092d70a140ab896a9457108c1a047cb8836103a3bcc1eb0e521f2a288c9a912921de42884a298a02108c01c830d0926289e18e834094431ebc3ab4a1f89e6286a50ec49303e1286e2518a1b0939154627f8551084e0a541274a198072140421187af068120d641a81ec942b276c4d7887891db16942ce85df1326276a0bbc1ff02ed1d1e50a83008b5b001435e426f8de609ba122c8ed13a109066228c470e8e091412085ac942f224c6e5427b84f609e250ac4430c650a4667289d519f60de41484a13861a2752508c2850311283e68189ee941b0a841c8471d8a060fea34fc9af0a4623ec2e486f50d3d064638e86dc831300e40c4402b805606443034a0b838a061a083c10702052826192878e940f140c24f474984aa1722162c9cb098e0b143a44a038a021f7a210c9cb0072108c21089fc9403319c17149ff88f217b2210c6cb0f5d0dfe2c5842106fd24e6093893893fb00e44dc469f8d3e273a4fdcbff10b127e649b8a8b126527de0ab81168fef0dc43fb411b82361f2a4fac501031d27ce2ba8bf693e306fc3d449ef9a3225d24f6c9db13261cc42ef48178072205a269c2110415081e2698dd4840b081450c820693d7116461249e9921e243427045c7839e18ba221c4590b5d10c622185c70861278e6778d0293c334644ba8d3e8caf195c4ba4995931e2652417c27f029e20ba0fecbf517ee070c0fe897e8fc709fc3f149df9aaa01d2161cc63058527760f8831d0611274e22c8c2518710afe2a282be872b276c46a83949393073c2af82350c5d1dae186876a86ff0a3c1bf47518ea225d226ac33f13fe0cf2193c3270601134e26984d503e11d263cc89cb00661d2406049c78502174a4e2c8b70f8622ba4e1c1ed0cab190c32a49c194ce112a4dfc427049d26f62a7861e852318ec14849bb9106033a4dcc423066d26d64d6839490f3276c4c988789363024c0f8475199f6275467283790ea1269e1af863509d5269621788bb0815267e14b82788dd718e4375499797a20e8232bccfb13aa33bc68186568bdf23bc2f749958f4213824c5c87f0cf125fe38e872503e5233608d88cc8aff15fc2bc85e28bb3146c3a585f514d217624bec88911ca22ba4bdc1310c0925e6093860292ef1cbc39887b292b715c43aa464f8c9e10c241fc9db0a9615c430f463d8a9615444f246038ada263c24d43a192b62ce430141298742256c59c812885230e8431e400792b62ce414880068d270e84349443b874210ea188cb3912b60c42160c3a112b62ce414882c082bf2ce40af43279672256c19342f99672256c17c42539672094a22cc95b08b119664ad86588017256c0058c1918590fae41f83ea886320fc2184975874234ba4b9c95b182d21664ad8c148c370e8469845ed8ada155c2ef403f8bda00fc19f45ed919617b430d46eb91961baa1a7c34f01c500fe217803e8ed7105c42c460b83d600a60188028823b047430540f7853a03dc446412b8256182a228c9b70cd61daa15fc83f08a20afa4b8c9db10821aaa318c631058525ae01c896a92df140c49a496d94820cd24b5c11d031314040c445498d8a15224b4c94711f624d24b3c31d0d990286050820a92cb140419a496393b6210443d48f1824e23c241fce1f10e638821d0cd25074234944ec883f1a4d0e864eb83a11a4d258609d88730e99257e36a87810ed5055637d8155139d25764eb88371176183a4adcc0b03ba30323dcc9d1186230f43dc49598846102224fc4a3143a127a3e9c4b10b7917f602e81f085bf2ce42fe89570fa62d2c16f4957884624aa4a9c03706ee2052272c03709c925462d2859d0bc51c166b687048da720446e54387870e11520b0c1610da5252e1e3894a929b18cc180403f807e186a4a5c4b103e2021c105493f85421bba49cc5570411166e150815d050a166c13c4931824e0a343ca492f90762762496c43f081524ae21f840e905b2144424883b105a103a178cb39139a2d843d682f0845712c4115492996720b7c3e94927984a30e447649238f9e341a298c9d7119618e4298470590e21c1248cc7c10f8e07b2125c31d04961ea216fc2df04a61eb45b1491793ae22dc22a491581160224309491386be21944368178922310dc20c840a85e70b8416e82f2913b0b642c08a1d0945105e20b889c8fbb00b43ee490183e20b6c04f46d78cd21b5a1c7cd0f071e34423f4c2c3189e318a3b0c0a103e10e4613f83908e0724042f24439839e09da0c7c27f024e18bc3df818f1052028427987e903e10bce3b089d684b7275c31c8908822f04dc08b4129852210e4094870304b60bcc6bd42c385220b0a180c29106010b8e14882e28cff0a4433f42b585220ad2485c569024e1264527849a8e23272c3fe87109213275c4c984e0920329cc2f146b793061ada10cc661117e22ba10ac219042a16f2368c27f0da10e564ed8841072923e6093827f0e2e020410148f78cbe23d63b8876a91e7049426384a091e315a410148ed88ae313a1bfc553049d05de6878d1102ee) (ReplayFast.packedGroup 6 0x291c4ed498d949629523fdc8370ff51c6e396871a835706ac4e748f994d2272a31bc995139515be2b789da8c4f189c4eb45f38c6e275a12dc25b13ad177e0a988f88893276c2f98a890bbd0c2e22489da82c70c2c0b145d58baa273228ac1d30a291d9e19487668a232634288424b8496276a32ac83d0ca9099e1338d609573106c3634ab7803a00640e14ab58046007c0e1499b939e053c3c8485590aa18a24ccc03b017516461708908863f16442f040b5863e0c94394831f0e721bcc08b409991f62aaa012c0b5004a02624c4c0371311243e4708a9113a2243c2c4498986ee1b3235bc9890d6d221e4cc899b13cd1d86291893a809306bc0248760889b221c46e844c8e3726bc3e446e18dc21b6c2ff46b1897e288c25d42318b421c6a0a5c23102950f960938569118223c2133cd6307ca099a294c27f12a602b2251c9cd0bf619c429443c393ae0b7435843c18e521742083c3c10786128a081c103020e0404279458d8b1a093a549c45d0b420c8c5494ab393ae107c03f83d0945720dc51541a783aa23a41044049835e01240d34a2586b208fc3f841a9944a06a2558c41f125508ae11589d0857f382c15f416385d6058a557c9af0f6d021e18e8249010e0812556c1cf04fe0f1a543ca8713b12aae4a3852a901f15e440744ed89da07c204fc1f105b2027a01fc5a7007d236e4ea88e10f0707c418e82e911b5139627b80190036139238ac37b11d1090e4e587fd06b2192211dc7150476090c4f245858ef61e0c2c243878b0a0e1a253c28d096201c409084a695530c6c3e18274954f18e44658862881b10ac472840c954b13cc4bdc1f1096225ea036c99500da29a2319c9290ca62fac4fd863295471cac2ed454193b6155c22f85409543022c03f80ce953f01f44044793939a2d8c07a815e8c030e14300442988521e4a2fec6dd0ffa17f254ec1dd0e5a0da2244c8bf109212220d5c1b9008e06aa12bc4ff04ad2a6e2c7859713c92a6615087290ddd2a5e14081cf0f550afe6e282be952b13dc2744a9389e213a2548c019003600742c44a8d8af22742543c42b087e1bb20b4c169138d13b627982e9097d127609284c709390bde5378070852713b42c6829305ed20260938808950b177c2f181dd0f7908861a68220950310ec34a424986e20ddc1244a7d85d20dc41b74a7b85d212da1c0c4b1070223a2126c6b503650926126824894db264c2254071896201c40f845d58baa29b42da40b9819a02e24e1c04706cd02e605c84b690f7276c396887a90bb21744ed420b80fa082a11cc2390f51189624884be84a30d4c4e1424d84a209340f8445b81e6116a097c12f036507860f08624880f0c8c2034a79936e22244574071810601c22fcc6430bf129d606584b0904f308c41382c294e70bbc2fc48e7939a03b44734a71825e131c3a64a6f846204942534a6b907627622cfc59f135e276a171cc4f05c5296623c89328ccf1f3c52c41ad9396199c0d64a698072108c05e4531950a14c2533cd1d0c35299620c84c294c71534129892914c32d8c23a8b4c927b246449e49bf937e19e2507c9d519f60de4507472386be1c8c2c249bf8f3a0fb249ec93d07f61be4158478b851a1e2a12dc8cb04b50bde2b289be855f0bdc1574a5f8f8626dc49b4a5d8ee21142515c9b70cea1fea4ddc039145518de31b89ba8c4f220c31380ce8bb305242ec43059ad20c12466c29f08711c6e0ae844e8dab224468344ef9ad60c120bbc17709dd17fe36a85fe89172ddc2458b7482b3056446642ff8ffa07c2176c2ed05fd1c6638c871b13cd06b64e588cb0bd206b2269c4d30c11035e06b89e494b7094c2a64a599a0e295e68e884290ef0d9443b4a55874e0ea413749f386ca0e2a4dec0950c11265601c8423017515be2b789bc869f0d241a749779ab635b20e3cbf5038e2fda125c45f0aae207207bc0f70985092612582490f5125ce010890f812612ca47cc151028e19e2468c9f317e921660ab811a8d4f0e8c19881ea8d272fd44bf8bf6857f224c6e583f71bb21a9c15f467f80a6175a0ebc015001a23e208fc46303ae047a17dc67f05f50ad615a82fa8d0319fc34043eb856a1a0217bc3eb05ed0bb61f582ec8c37186c34948478c363512421c61b1a850a2e145897285c731a417147d9980221623e2c9af108d1b66539897683a3235436c411b83a2046a39bc99513ad166e0f3859a8c2f059c30b413f8b422342084c13f02111c5600f87148b170c6c3ec455183ba1cda282c58b0aa10dfe282837e8dd71bac4eb46d78f8a1b5a26bc50309ad0b5623082d48e7b210c39e42bd85de0af2319c90f13a100a60ad8028860318cc18047059ab21c12405c1e7145903964e687f101c917c64e680ef1015179e1428a2c8b5b17c42f3451580fa1452085cb7716ea16b408546479a96191a15bc39d083e1c0207dc04501f60ada529cd6d1a963562172c2e50c21142604085088da3053c3684957861a108c4ab8a4b125900fe01f89ca840f081c6e9406b844201ac114403f807e0cea493cc4f0c6103de07b89cc921f30c4493490d921e24341f64a5189620812526cd4b1aa917664e6814d0bb129261ce82ba8b2b079c1508594835b06b44e54a478aae214c2a0443984fe10e2522c3c70ab602b2521c6650cd207b251ec41f06661c023fdc8e513891f9e3fd87e707f5)) (q (ReplayFast.packedGroup 6 0xad4135815b0e020ccc1c18590856b140414280390dba1ff42c0424398b60ad41218a008b23214450a89d68b031cb401c830d084626bc3e488f90396017418e81f105b226ea1f5c28513690cbe4ea88fb151e11e40688b6104a6194c14589cd053233942118039050a14044588ad7065e0bec5008c5b0e5a1f2447c86370396022c51482e105ba0b6416989d70bfa264c13586f314d6018c3258700865f2d841298653051622c412142df952e2742153ca010569089e4cb82b481a32744197829919ca03444588929169a094c5b1848913b10346150832f116203445e887d1050a073c153827717c2056c0ab822717d627ec5fa8ab50e8a1c4c2e182df13a90e2623c88fb0b010cbe0688c5b17a21f441458ad7056a2804121cc290f7103464e8872d050a00e414c8ce501a22754155802912ae0cbc12183eb0712057427b859b061e2b342e887fd13ae1ca418e842d10350fae4b582ab0532339455e8029050a00e4211830d0b96275c51788b7011a1644514424393aa0aac12143898dea0e22121c26b050a090a197c9d5050a24b4135824393aa0c3401c85010ffa162418e80d385b226ea068c71b07d60a1447c80d101a600e44ea8a09061a0dac1978371048609ac0ab85ca87d7275c38d89d5061a0a1447c80d101a6108c01c836b065e0dc4388826b125a28ac4ec429997a21f4414589d115b20fac34089b30f72316c5e887d1051630a414c88b104a624a45b18b61169a1e0438d89950f92167c37b49b39836309c42546f7938e1bdc0ad815711ee26bc4db89b313b519ee4e88c3108ae19ea562c2530ca526ce1c183651589255e2cf89b31259212e4e88c3108ae212a2d3c2d90b4d0b7e01c8929169a094c5b082df12ae108c19989db01da204c4eb89d910a2232c5364ad99862274400584570cf526fe04b86bb137d2b5e0058c290cb50f0e4eb839d07852b5622e8abe841b08340f84ad3907627624bac2850c6d138e29184e307f514261cf850880f701ec048839f03ca1822173c57d05cd20160108019050212c404181cf0b790aae4e682a111cd06a64e7852102722014155804f03510bfe16b84f705fd217e20c845a841b0494258820c8c4b27342fd8781099918463128610892f276c1588496909f073c4e8437d93aa0df41b6405180a2017c07142bb8026003419982ba8c7725d467d863a886b108c4274295886a0a5442f4445888a147417343c393ae10b41e14ad185a6126a402c9cf009e14844024acf93ae20ec2df4995851a276c0ee85950b3a056c0ab83650a2a265223fc9d7010211fa2c6c39f075221d44eb456787be0f7445a428f8ace0a3c20e858c959b26cc4b8450f851a143a51aca3513992b2e09884c70971045e394811703d526f639489bc9593276c41d887a958f33ec4ea869106f12b1628a87ae95870df438a420b8492082a560c0ef0066031254ccabb153125e617084e0844321cc110492d88460c34496453593ae14d430782e112f10a9e0a782a6844f053c0b88be117ea1b82076c0ed044d26d60ae8270932f1ee4500412d939e053c0964497936a276a137c27f04dd125624a849713711dd621487008edf006401080ac8a67265c2d7430b88f221cc299830a877f1dbc3ba89e6877b0efc1de820289b70c6c28184db0a552afe17484c50d612af642489d88c3f155c22f861e8d071a0c67d8d068a9b24a42a64aab809e10fc06f4805939e04e4402492f936e19e2122c245058520c641b88308dc32fac4fd4143925e15fa0a0c1410286051439986e094d311542128a68851302f42d8828881c3022c070474388be1d0a532c13f13a1292e14b82a313c928162138a6493e7073c1408272853b0a7407249c3817a072c2fe489d913a12c24c3c9d7106e1152425cc3d18a519e63e18aaa8367251c0d944e597ea2fdc390872713cd0c9e60d8457064d06be3b68678825b04b40da81ae836700e4281884a808f011c0dc81b2878f0f1c27b84e50fee07c2419c83313a125be4d789da909725b419b45f9909617e24b4c9f313b5136623c84d912dd227e4ea831d0a42270c29d425d863a0ba412e46198c6a186219ec37106790cde2818039066d18c648c809886230c4422b8630899b13344e6488385ae13520f7c1ef13b51efe09387be9047049444f4189824e0622374c987134218721ecc90705620f6437446b388220ac21f1c42d00721aba1e7c9d70aba0f8c1e742e5859e0b9230cc6b3110618623bec037104519e63be82b8825721841284119823204aa328c7d704b10e263e18968867b0b5c19e418b8062292c409818a828f054c0a381510ada155c2b486790712276a2e5c3330836213a111c83b0ca2275a0d8c31b0f8614644ea41af939e06bc50281b080d301a40398222872b1f543eb83948513072c2e586cc849f0a241274abb82b6113a0f7c8fb157504760f7811c8bcf1ca42f34abb93221122544c2b113b529a630983ed011602ea3d2c57908be20aa29dc7a503e10da6379836889a3077429d85e4846b08d426883a485070a341414a55839e0a043ca48ad915a0b8419b4a4b80621ff2523c55703b618ba4dfc9cd0cc2239420a43e18aae0f844ed46df83da17ec36f4529955a14a248dc28b17a21f42264c4c912350e1e1c389d689a70794269497d93ae232c4df475d906e25f2319c1d50eb90be617c8632932b) (q (ReplayFast.packedGroup 6 0x14fe38985af0e16054c29f489380ea285c1fb8a208d471a8c4494afb88360aec204839b04dd0e8657c8bd107410b2613f82c895f326544e84af7873a138a57ac9d7073e11fa54ec69705ea0c1454e45418b3a1502579c5d10f712bc64b587ae95df157c54d4aed882211d41584a9d9b8a36d41fb8a9c85cf10f42cb82e695d737845104ae595ca276a26dc4db06692ba603d81f095cf19a441843e793460f9a094c2fd02522adc1334ae5935a21241aa46b594ae1ad225dc2eb09752b8e3bf87fa8d6b1a5435a4add8c9e0aba41cca010da9201e3cc8839100d18466f08544847f08fc11c43df85d618421eec3dd07be27921e7c9d705ba10b41e746b5888e2b7204fc501013d04be35a812f03e10c7e1e9831e95b31a5c4bb82f515b1224e354889295c3196c31f82f509de2a7256fc2eb0d6128863528a2095bb1c3c56c47058e0a193a56dc64f05d92b6635088710d521b4c449c2af1bb2224a56bc6950e1e2b0e2238871153b1a843698a218d52376417688938a8a193a094c2c11ad604a217ecd6905f91a8e44986a29023204435146999ab635ba32dcd590d3116a62d4865a8017002c32d46a99c161aa2327ce0b0c9d176e04585da93630034510438590fa0e12395c0130d350426395810880cb01944e8490b953a275a42ac66510a915ae2b589d687032b0c1c044f5861a242a265c9b113990ca626589cc82d70ca40b543a18b3e0e82147c4f5051d04760ab811c937b26f44ea459f891e167a539c127029e284225eca7309791c361cf870c93f714844fd454183b615024bcc08d12f125d6280897480cb0254032835094e721cc53986b0879f0c743d48085079d1f2e23086cf0e520882331c30d0f95042633181089107106c4414ad589f2180233dc00b0cf5279e3b989e68f272d343c9423984720c72254c8fd09511b265bb86c916e927ae18980390a020b4c4dc410b9872167c08589ea959b33bc50741af8e5a06ba519c9db0e5a28ca55ec79f14d1042e55a810a955700e421682dd07c629044b24a9d8c5a20f40674a8394421b12126c06b049929f61b284e294e3264c41d886294db024c07547cf97d61f3a519c9af03dd15762ae84988c7730c431d89d094530c341bb888a8ecb27ac37b453193ae232c17085310ec923ae4eb883b11d5289e1cf811693f729c427649bd8daa26724dacced12e5265e45883828c7727ac4cb445993d611622acc5590c7525ce31986ba8ccf0de433347bd93a212c43de493393a200644b944e788f2055427389329007148c28988029367140c278852a93631b7c265cbe1139e2d844e58b4b0f5a057c265474793a230c422b8746933b295c1bc482788ae209a4cbcc39132b115c3f4444b906e112a346c9cd13a2024c346497585ba0d024abc51315a92406479890091d729b44eb48038a42200c499468d91d603a22bdc08b0d1a15ea494c4290836138248dc97513951c2e2d784430e162342485c521009e10fc53e48b393a226c41154195939a197c0ca456b91961cda265c9eb17ee2fd44e68b61099615aa30dc8b30c35240e0f8831d1115236626388d891ef2f44247488b8846222a46cc131096d234e17489dc8dbf2f8436f48cd8afa114a35dc6bb116733ec681489d939a10fc2f847bf84fe1efa2d3c3710b4d1f660ae827f04f10cee1b882d9067509b6152878104d905ae0b580408ad72f442cf4233846613cc44e448f8ad627ec3ec88d30a99027e247809e9163167418c836509c5224637a85778d86273a2b8c5710aee1ea2447c31d111700d43664847806a0bda421c16503d5206e4e68b610f5a057a3e7c1bd13f51f2646c88b3115d1dbe0a788cc8e4715a446347158a261ac21c2c8810e321c8a1c0c381070a12c21c0c71507011c462e587b8848f091c447888b03e51c0e617844288a727944748452874b08fc1d246f793a230c422b8c3905c5094e12989fb0fb2234c52d46df958a2fac3ec8bd114b519664eb87a1133a14c437542278cb2089a153c5a90b96196c3dc82a68d77347c421461b9a3e186a341cd1d108d194e44886828c672244684461f8f9e1a0a161cc51058517e648d8c268ba3246c614400b9236002a145c28b184d172e1458c288b530a2c00543a1874216a22d7c3a10b5d167e1d08c248ad724a42b543119252194a129c2530ad50be617c83108a7714ec4ea41178de6045a2cdc00d1379164645c86de886b0c3421a458195562732292c01f0edd11b630f89da866f251c19b42358abe08d208ec46d02390e5654183948447212411144e388be18ca268c31b09c50d5638189da8283240c0a0432f93b223942fc42b588f2134214cc6bb0189090e1aa844a81a3034436189ce81a327444ea82430532339419785810b36034414280390b0210b42c88243135a27340ae84f70a4a1ff41f58a9d0f021bd415a459b935a19e416e87c30a56141c485458184860a64672832f084626b44eb88b70f86210401c82850b021fcc549852a8b23090c14c8ce50f8626b419780d1139a168429587f300720a144ea8591135a1f0c2958507080a0b54216896b050a00e416e89bb06e2276424489c302b60cb22c8c9d71326210432583f5011916064eb82ff811a2422113c65b044d0ad618784f711ee28cc0e5805d05fe289a121c9d5065e03445b082530ca60a2c4588ad704862734186842312d6) (ReplayFast.packedGroup 6 0x1404022827f029e1df4427830d13a204e40a5829f113e008403387d284570ccc331406780ce08aa1dec54113b50c2e19185a104e909764ea825d03e108be3c189d4809b053c186804d0ead051e21f866281ff24a44c4404581fe16940228ce516960c4460d818f051623dc3dc868113aa0de467d869118462f846da85970b1e16742d08de10616051c1fb8bd10b0e153469a843b13a230c437b84571872248c1de89d1139230c428089d518361aec2218a9117ea2fdc55a81c7116608bc0f843bd924e1d444ec85b71b8a0d9e6ba83790d061a5c22386a1079108be0e682d90ed5051e4ec804519ca2d2c1888c1b031e0a2c47b87b90d0227541bc8cfb0d22161c69a843b01fe37141fb830b139622ec2d08de10b3a16946118db50b6e051c4e88c3108ae30e411789270d2e1d4469f897705ea1a8435482af0c9e15146ec86d3060a352c6aa430b93aa275c16e856908362bd416a830a84671fdc0e78528831f0a2c2d440fd870a188a01bc377006d01164ec89cb01fe27444ea858f0b2e03f44eb88cb1a6a115c67d822f139603fc1b38045031e16946e289d113aa163c2cb80fd1a6a2d2c1888c1b051623dc3dc85a9184616744eb86f705f62b1c21d84891aea16dc6f083f71b6a1a5c22386a10d520abc32785451bb21b4c4388d4b0e1d08be60d8b4b11ee308c6188c3906220a2c3dc86f7137a249c0a341d7896e293c25a40fd84fe049c0e7856905aa03f40eb8525113202d408b822f070201044a584f305d20b6c24c830909f20f720c7c59d13b503f62b482d501f9011607f80450b3a276a07ec1d70de5011602289d880bb01740c34045939a274422b89d5087e03fc2cb858f0b3a0d9c2d28bd116c637841fb8db518362d2c47b8c2306220a2c3dc85a9139633ec1de89d71a6a232c2db883b18621bdc61c83f305f62b1c493843b137a1a5c02284791b8a063c07e8d3f12ee0bd435086a9055e193c2a28dd90da60c146a58d54831f171c5488501046501164ea89cd01fe163c2cb89d1077a34d45a5831118360a2c47b87b90b52308c37b82fb158e10ec4eb85b719f6115c6188c3916c60fcc49389bd0d2e20ec4e588cb087e16741b385a517c22f442a68de107ee36d44e78dc5008a03f469f897705ea1a8435482af0c9e15146ec86d3060a352c6aa40458b1e165c1de8d350542073c2ce827f024e2f446f083f71b6a171c4148381031e10fc09384050f8614041b58045096213cc17484a106da148c40184e70871063e6ba8ad91a7e195c2d78c5b04d614040c7448b8df61bd450643bd839e10fc13f81270ad20b540eb83bd113108f611e8aa487931aa41578d4b0e090ef608b80b50702012c1b543678b4203fa028c9cd008a01441b340fb88362bd207cc0f901f607c207cc9cd01f222320afc48b02bd03fe07f8a9313a90ec641d89d881ff274407f833b8762276a185c12704fe14043ef40ff9696306c61889d108ae23dc6118c3901fe249c35d81cf13aa1b241e489d91076306c5a588f7184630c461c89d108ae03fc493830b13a2073c61889d518362f844e78b4b13962f44561854d088614fc55b87450e262d8c5b088b30e1623442b68619046e18ba185c9d913a2306c5a588f7184630c461c845701fe1fa462d892713aa0c3441d89d1039e30c460d8be1139e2d2c5e8812704fe14042a683bd088614fc5fa8ab70e8a1c4c5b0835f0a32174c214816f0676070c3e988291066022c2b6830b0a691b264eb856903ae0b5451646bb96962bfc4e543f397c2273c5a58bd10a9a14fa1e4c9cb1176306c5a588f7184630c461c89d108ae03fc4ec8927028d0cd61f98334828f30c460d8be1139e2d2c4e58bd1024e14042a684430a7e2adc55a8b61116607c446884f305b2051c24c4037806e25d207fc0ff13a2049c13f8a0315c103fe36489d101fe0f244ec89cb0d7612244e089cc8d7703fc4e88c5b07ee2f845a58bd10a9a306c47b8c2306220a2c3dc86f70b520bec3298de1139e33942c38ced1a6a18cc35d843b0ea2270469f8b610b5e0a444be46c993ae161a07fc0ff0b0e09fc4e881cf13b216dc4ea8c1b169623dc611831105161ee437b85a905f6194c5e883c91a96272c67d86d5160622ec3358849135a049c6f08d35133a1c3c54e8d551a7e1d4424487c3138a27345b1843f01fa18bc41188290a020c343d385270712200a07fc9d70b0d03f63a8865713a227244e5856d0aca051c61889d113aa2f844e78b4b13960c3454888b311a20c9c5bb8b750d9203fc07e870b0b7607fc29d48b393a20a840e7801f004220cc51188b2960b09fc0e7898d09c52b0e13f81cf07790f2660d8b4b11ee308c188828b0f721bdc2d482fb0ca627444ec8d4b04fe0fdc6ba81271bc236d42c38a0313ae34d457085b708761a546e28ac30e1e26f467d43bd824e0f941de83c90e01206e5a5881b13952b460ec87170d9e2b422c3c5690b0d250e37a8943129e297a581ca6706f12c0623a873d03d9269e4d381f28a7f2f4429f4a2d84fe28b257fc9cd16c21eb42994afd8b6e01d415f4acd959a34fa3efc6f30fbd0f8643983e08f6b18ac3da4ae188be216453e47df8fbe1c5c0c74a9d9b6a2a724becdc51b6a191434c8ae11a9a16dc54e470b86be25f22a4c55b0af20e742a4453f9696272c29f84428b5f274422b8c3118362d2c4e58747129a))))) (q (q (q (ReplayFast.packedGroup 6 0xcfc04a809b063904a66ba8d4b0d2a111c35086a9055e193c2a28dd90da621c43878a57124604a4672852304b61e5c3a440b99246352c35a404d80922a4c6f08379002e27644ed883b10c20fdc6da85b718b637145a583111396273420888f70eba1c441538a01009a02e45768ce50c3e33ec4918a67025a1dbc4e8412d97c20ca440d82410ea20d9a05cc04d18b6005c4ec8b4b0622272c4e688f70e2228044ed883b10c210443ae8d75054e01245498de106f227441fb8db5132616dc6e284490afe09b40ee8ce513ee187c05c8d35087633ec4918a570d2e111c35086a9055e193c2a28dd90c8e1b4a026c9d10ede273a024c9d513b6276400b883b1326274447d857f0d561cc40ee804d1aea272c2db8c5b16960c441bc830d009204b41508a65127e00a46f082db0b1e165c672817f087e0c344e8841b028e08ac1dc813709aa0894035837706e2208411c417f9a6a21fc06e8be111ee2bcc1538a010c3e10ec6a5869519f6248c52b870f10e20c1c57e8d551a7e1d445e8854d0c761d1438981fd13160b641b8842f09a904b64ec89db002e20ec4c986ab11f601241bc89d10afe07740268d75139616dc62d8b4b062227343d6826d11ee339438882a71402187c67d892314ce27dc5498de1017234d452b869717a20e5c3a88d3f12ee21c41838afd1a963552094c1dd020d03764e882a1029e093205cc41b061a00dc16e8ab909aa0ccc2078349068a2362053ca4d15f9012618689db13a215fc0ee89cf053e04e4290814f150a0b9c096806b133607a402480a7063a06ec0c0817f01720ba406e84170681013600b89cb117627644ed883b13a218e443086ab11f6073c110873113aa1d7418681291526273433c852b127e27a420187bb009908864ed88fb072904a64ec89db002e20ec4e889cb10c21aac398875d03522732083c83311b501a609c804f13f601a453640fb93aa0c344ed843f105a0b5454882a100520f5c3948095073e166c03d80fb08f20d5443987cb013612ac11740fb89e614044ea82dd0596041c4698526809b0a8420d830d005200dc07d804d0e5204c41108ae481f70b540148a27028d00de280841b061a0b543fb803715d201363638116802f005c2c389d6802f01344e882a1002e03ec4eb841b13b62ab41c8837b0ede056c0ab831305a2273c4ea843f0456113426a8a9111660c7200bc9d513a201344eb843f0052005c4ed89d901f623ec4c881ef13a201340ee830d087e20b42bf873102520b6c150872f13ae106c444852b0a061fdc48740178456005c1bd424d93a204e4186843f009e13d4290882d0afe0932094c9d10ede273a07dca65009b2754186837919f62d2c1888b61139623dc2e589d7083634dc62d89d91b8a03ec60d82270f721a44500843b009a04a46ba8d4b13a20c846f08bd1155a0bc41d089bd07aa16bc32b8d3f093635542678075006e099a190c4e913a104a64e589d901f601341908c3113aa0de469b8cfb18b62d2c1888b61139a1eb447b85cb18361ee450089db091233944918a5713ae27443b78be110360e843a88d3f0936378422b82270d2210ec1ea8dc5155a2f446a58d550b5e0a4431f84ef060e04a425b432189d2274208fc2d1064101364e789d5009a275c16a811f07b903ee4eb85871396276407d89cd13a2276c20889d5061a275c20d88fb03de07741e484e913a10f2616d82dd05aa2ae44fb8117066611fa07dc9d513a203ea195c85110920caa07dc9cf13ae03ec08f89cf053e0f2228dc9cb0fe6096a278c84513d90c3e1878a94848330c461c89d10c761fa41d08ab70e8a0902274c1cf05910e8660d89cb139a1eb45b08b4b07411146278845d09d1113647d8286863f1f0c33588bf13b614443968771135e212424488af13aa273447188d7089a250c37a84510ef60c7a226c1a913a106b64ed872d135e272c4eb89930c7206b4564883b0892033c15887cd10da18a21dfc98311f626bc37a85c912aa253c4a384b501321f041f489cd0cbe1e043db86b70bb20efc26688dd089a1c1c3768a350bfe07cc36d8630899f0fdc2674519939a12244ed432187360c8225bc3f7096d139e4eb898f0b71133e4388307096f285c51085a50d4510e62db8d351a7e25dc6a588711aaa0c1c57e42c98b420b2220ec8bf0912273421f81f50bd21be432880530dc602541eb81eb0d9e2b3c3ac439798622d2c5b0859f099d0dee15084390a121bca136c47513b6104431c88cb132620ec2248355072e2354580879710d229c207ec9cd139611d44ed841113ae18e4465899310761b6422487b30c2e17dc06789ab028a219443681d111d6146c07e85f504da16d216dc9db13221124397863082cb273c14f812d02720b540b28791022e06ec03d81f109e60ba416d8567061212dc1bd875287af0b5408b4287935a19e20aac9b515ad03f60a789cf02aa272c28889d709ce18e446585eb0bea033c1eb86ef0eee0a9440f80fc8487275c22f85790b06090a12bc41d050e095a273c9d7119623aa267cc39048909ee525827b13c912d637f87c71269126e526869887ab352c32d43d1840a0f5453a83d08933275c569856a87e71c2c4eb43dd81f607aa1e4c2d5108503ee4eb82dd01f5019e27c849b0942033426781f0808b01144ea884f00ce10dc21e814f024e27d4417855f0aca22d2033c9d5024e) (ReplayFast.packedGroup 6 0x163c47484370a7500c601b80070062276c00b80450b8627444ea843f152222cc556831d03e214ec34f8882806f272c4ec8007002e0114018803f13aa01344e88aad006d01364e686f513b623ec25483bf08ea0fa4224403f93aa273c290814f13a20a7c4cd86d103560b9c0db858f02c900c64ea89d1023e0564018850900dd00c64e88093007e077418b841b002e27644e585a102ba1f6415182970062146418582bb081201341db82d7076a2942018caad04fe168414784f7062e106c3fb83c7015a01ec2b080690f5200c201fc093002e0a3c4e88513062e106c02289d913b609fc2d0815d039e2ab447d832b0fb215a422486ab0546021c056803f05d20b5c026836c80df0584037403180622052049c4f7062e254c4e589d102b227642d0816b0a320d0a037c5090c1500fe2b6858d0102074c1e8401793b2001c00b806f0126276c2d289d7159221cc41d8879035a09a413289d513961dc438d847913a2275c4c98639107620ac346831d061a272c3e68501024e00fc1c482e101fe07c2049c9d9000e28cc2c3406f939e14044ed80170b4a001c4ec809300de161a049c9d710762b240938a150712274414f814f031a09a43de406f800e28cc4ec4017802e272c003877113b61cb44ec89af01261c6c05c89d7107618e44c98861159228bc50a89d10e9e1f340378501024e0e244ea82a1139628e421f882b085e03e41c6406f93ae264c31c883b11762574037886514f102e64ec80071466161a053c6e913b5024e4e786d113a1005e4e58007139a276c38d89d10da2273a003c9d5002e27442d289c113b2024c2db89d1039e005c4ed8007135a35d454783f7008a36d42d28c5b1b8a2d2c18889cb16c223dc38882a714022f442c382c90ede132c1788d351bc2273c12080fd1a96194c672843b02a9024e00b89db135a27442d2800f13ad023e00c88b2809b0c3427b830f00d211cc01889b106960d02003c0170b4a001c4e089d0808f26f467d4007809a276c023898f13b220ec2db8c5b16960c445b089cb139a1eb447b871114020a9c00b89ad1aea30c44e883790b4a37145e882f10b3e09043298a93001e378469a887f0876001c62d8b4b06222d844e589cd0f5a23dc3888a01054e167c17882410ca6005c2d289d1001e34d421d89d90b6e196467289b50d2e1d4469f808e800f306c2d784570ede33bc5f089731a961a5c3878871060e224c6aa8d3f0ab227bc67280071196177c349408f93b2005c2d28a931bc216dc6ba8dc512ee21c418388931a963552034c471061d01364e8876f139d011e00b89db135a27442d289d7001f0c3415d841b07ae003c0ad8031136209d41a58974802f2754186801713b6011c022898f16960c4460d818f0516276441d8c5b139623ec42789d11862212c2bf8a0105f6013421f88e1054224cc18e813f1bc206a45e889c1141a00a4245848f02ae308c61c8af90ca601a469a843b19f62a4448786d5133a14ec29185c90ea2024c45d840307ea1354166808f0b3607aa049c5b70d2e35d469a8d3f12ee21c418380a680d328340ab8029087e0c3420d837b04560b4422684d4809b316c0238b4b0622306c1458017008a27644ed883b109628040c782fb13a2115c6188b61139627343d688f7184630e43f48653131e213c1bc85b70ede273c5f086bb129a33bc319861b059237845e8804d008e09fc4e8884f0a0223c416a87e30102045a026cd3510fe25cc34b804d19ca156469f8977012622ec2ef8cfb05221a4c160864500d1024e62d804713a2115c6188c1b169623dc6118c390fd21aec4a68cef06220a2c4258a0112e6276400b85b70ab234fc4bb8633031e0bec329861b0d2e37146ba84cf00ea352c6aa406985fa0c1418382be809b283c6f089db11f60a1c6ba8438809322b4309404793aa005c4ec89d100920fdc6da89db1326272c31c883b0b6e316c6e28b4b06220de45498de1009a06a4094847919f603ec69a804717c223dc57982a714021a4421d80690e6218746a5869500de35d422386a10d520abc32785451bb21b4c438870f14ae26f44918ce5119617cc0d28693012618ea034c9d9009a012400b89d101f634d41bc8cfb18b62d2c18889db1076264c0948479008e23dc153869108762f845798a01120a06a45498de110c20fdc6da89cb0c7216dc6e2825500d227644e881a9152637841bc89db107621841fb89cb0b6e37143ae8aed1aea339405c406996c603ac09489db056227640268049002e274407d890508f206a4014830d0a0220ec4308993139618e4179888914862b9c4ae849310ca258c0ee89f7127e0fd42018163083a045c19f80950c1201a418e40eb9aea352c34a84470d421aa4157864f0a8a376436988710e1e295c4de892319ca1444465851b123217cc06781a5126e1a4c440894f12aa057c31d409397a21532037c73110aa21b44ae406980de215a023c43f09ea274415081390a42053c0278047025e01a4049874f01d6077403988568253005c4ec89d1009a06a4150804915263784186837913b620ec43083f71b6a264c4e585b718b637145a58311089227b42bf81dd127e23dc57982a7140233ec07d8ac7152234d421d81291a6a276c41d89ed10c216dc136875d19ca35d405c41298d1a04a44e881a900522a4c186850113960bcc44483f5080614ac0b1851b022e)) (q (ReplayFast.packedGroup 6 0x275c53989db132627545358285084600e404680cf06be273c4e685f50856000c44280a3089e2aec05782a513e502be05789cd13b6275c4c980cf119611d41ed86d910da1872057c5010c6e072c03184f30de61b3c16980af092627720dcc501050a108c01c800f13ae02344ed899313aa0c345358a73139e26b4325886105c21fcc3cb8a93137614ac571837108f20aac50e40a3850a108c01c89d7011a276c4c989d514d610d438089cd13b226b432587fb10c21e5c3bf400f93aa0c3401c8423050a27640dc839b073e1bcc1388a33010e14045498129001e028c18f81ca8373276c4ea89d904460c3401c8423050a10d43808413139a26b4215843d0432072c19881b7010e140416a86f3014506de4ed8a73139e28cc1f5844c835b274401c842313b627541428a73139e06b40db86f5135e074c428808113ae21e443d8479034e21cc18781cb031d06de0d689d5061a00e421189db050a29cc4e7844f1576055c0db8851066627644eb8993011a06e4496840b085627ac28086f313fa012403181ba83a7276c3968a73139e1bd44ea830d0072108c14287010826276452e8223039602043668a2909e6275c1a28349145e1ac20ddc2e106be246c270867d0e9506e62278157157606dc19989d9037227ac54c41b993b626b44eb8285139a05fc31b89eb00c6045a0dbc9d5061a00e421189db050a10d43808413139a27644d681b513ae264c0bf81cb0d9a140451484f305120d141a486b111b211e40a141b5955627520d6c9d5061a00e421189db050a29cc4e781ad0dea26bc3c089cd05561e3c21a8851010227ac4eb83c110f221ec0ae847910e6063a0d6c2a515761bbc4f58728835714f44c641a7935e1cb43e688f480232a04008403d9076264c3f387f90fea00f440f8862834b20ac46c84790ec1064e0f3824281cf15e422f80e7107e0c3421187a90f6225a440784c1091a12443b5417f91ca05fa0c7c82b061a28a40a389030a461c742d3418d84fa267a0c0c801092d05fe330883082eb276c4d6884106a905966e28db507ee05920b5c1e7071505963698aea81fb193c1fb80fc82c7230c2724137826e1dd447541618396204a080c57908be20ac4478146815b111c3878871002f37141fb8016810b022c34480ac803f00e421680a312ea007c04283cf02020312051c2dd12ea0c740918193037e028c2ae87a882bf0b840cb4159807214042d382d9066905561d189cd00720a14216815702b61bcc353807f056626fc06241538636169a0a8c5030b4d04de09b89d6829f1ffc0a3c82b09d9042e122810b0e26274a09bc8b7089504be3a287850d2504b61a5830882172d84129810b139904662338161023103fe4398354801717e400540eb820e174205cc459132a1c0c161408185ba14044b686ae808f1c3c0234011888e004203ac23f0451011e2238871002d011624289ce807f13c44ed40178da6204406e80fd15b9004638786a110e2037436980fd15b5001e00380110b3211bc18789d4802327644e8824b1396001c00b89cd13a203ac008871b0b3a2c1201bc2a50f021bba008c0070b3a274419d80070b3a00fc6ba89d506f230c45a589cb002e27343d68b6111ee306c37e83110b961ee44e8845705c616a417d8ac719f601140758011135e170c3c0865f0bb2001c6e28a491a96275c69a85b715a6263c540803710fe1e1c34981f302821b445f08533124e011c3878871060e1a845e8832713c627846aa8075142e02e4181863f052212643158630807f275402280eb0022170c4e58017139a1e0432f85d9000e274422680ff04fe04a41bf81d5073a106c2ad803f082608cc441843709f6291447481a7040a05d40408041011d03fe42488e5135e197c4eb88bb1062263c4c587d70faa05041f487b50eb903ee029825c8023274400381d50aae1d0c1d4801104dd03ae003859d13a21b444e740b981f603fc05c82ed01d60fdc6eb403793ae05440a98a87134a00da094c51d05460b9a08fc00d0e55041e36f8ac50f9d03fe6ed861081fb376430840fb9b76371a07cccef0c6503ae6f0843081bb378435440b99bc20b1a056c9991395024e23b8a82811f07542a44049819e0122028c05113a9021e2c7825680df078c4fb406b91de0f9a034c73110a9005600a859a809b260c4d08980807f09240438121041100de4d389d680530d4c2c98834802f275400b800713a200a40f389f714f9005e2ce800793b6001c4d7801680632fd45fb81c70731005e01b89cb13b6276400b8045006200fc4e689d71076217400386ab0e661cd402689d71076232c2738869160101366a5875d1aea27446188c1b169623dc6118c3908ae16dc69a804d00ea355469f87510d76249a026c9cb13b2001c00b80450062276c4eb883b007e1aac39987351a9616dc69a8b4b0622306c145884b139a23dc61186f7031e0bec563843b0d2a27541bc8cfb0eba35d46e28ce5009a2a4c4ea404d9246378452b870f099d00fe4ed89d9000e005c022803113ae263c41d86f511f6170c35581dd10ba2a444ea803f087e27442bf88e11346272c3ad808f020e037418e85230a8e0dac4a2894100a6066c31184ad121900fe09f89d0806f00c400b804513b2276c4eb883b13a2263c47d86ab0afe07744e789d50a420c344e8813913360a7c36881b9037606d4114806b05ce) (q (ReplayFast.packedGroup 6 0x276c57881170de616c40fa86b3138501fe4eb8aab13a901b6386811680af2a0452b80ac807b275c1af81f3019e00141ac857a801f140c3ee400393a20a140078057074e0ea437981e704f20a8c40589cd031a0e744eb89d9007a29cc4e780030dea27542bc806d1456141422f80b5022e244401686b90986014c3a6813b094a1e6c29186b106b6173c03f8191032501fe4e787250db901b6142800f00ae0e9c1d486f303ce09e4151880b139a063400189d514e6273c28287a501ce1c6c022405793a2138c007404580da018a01eca73139e003c4ea80030f02274415281e70a0a273450482850b2a055c1b2843f113a0aac3d285790252117c27681f112b614340728095101602d41724003801e076c001800f050a26341de400393b2000c01e807f13a100f64ec800f13aa29cc4e789d7007a2742001c9d113b227540078285035629cc4e781e7146e2aec1f582730dca2734151803d13ae264c04081370006011402b8700810329cc4e789d5001e00f44eb8993050a079c13982a30dca088c0d5842300720c34046850513d628a436685010f520da41b8857113fa01242a5895b0ac607c4442847b074901fe0ff800f050a06ac4ea8a73139e079c51b8abb07d600f413986e5139a0a8c040807f14e6273c00781e70dce264c4ea8285135a22dc02287fb006619cc33781d10562117c0a2873d0b921ecc1778523011a2814358407f80fe1c02040c9eb00c6158c1b4407f8832141402b8743140a152c31e85bb038a2b5202bc4190a0a079c2bc845f140a1d542dd8147097e158c1758116808b079c3738223135a23944e286730cde0ac42bc874308be172429181470ac602d41ef8116807b0adc1428271146e079c0aa400f801e07fc4ed89d513b2088c01e89d10556018c02b80a313aa003c0ff89d9008a28cc01e89d10556018c44e89cd037224b202bc9d5001e07fc01e89d10556018c4e6843f1552015a031c42300720c344b3404593a200f454b89cc807b276c4ea89d9044629cc4e7828513a2011437a872d135e021c549806300ae275c50a865510c2241409a859112be1db43b9803c80c7275418680c0808b276c4ec89d113aa088c14282711576055c03180450f8628f4051404580c60c6c53989cf001e276c4ec89d1050a09c40ab86fb15760fac62d806b13aa088c6a581ff19ca02bc211803906f203445b0807f0dbe35d451e840b15e6275c69a842b1402264c2db808d0c3e1b34540831d039633ec208892314ae1c3c438830713d6140439489fd009209cc01b85bf10fa2204343867d119e1c643f784cd10da17ec30e82b10e5e0d54492891f008a06740cc864d02c9018e2118a73139e276c00789d913aa088c4e8808101fe047c03b828504e207fc3808062823f275c12d841108ea1e5c0e8406382ae0a1401c86370396018c18e86f30156286203bc9d713b626b403b886115c503fe4ec8a73139e003c4ed89d10102275c4c98abb13aa088c0ff8285084600e4186808d0d9a0c740e5841101fe102c21589eb0a021ca44fe804904e60b842df86870d1e19f432e87ef03a20ac443585aa81ff26b40bf408180ae06d2007c00f13b6275453989cf13b2088c04086f5135e021c4e6843f01fe1f1c0d88aa90852275c4758993159228545178a3100062744490862d12160aac43684f3154625843af817a81ff0c6c4ea82851556108c01c8501125a275c4fe88a1132625e2040c0ff13a227644ed89d50446003c04087c3089e2aec0ab8a3d014503fe16f89cc810f28cc4ed89d5044626bc53989cf0dea0c6c38d89d101821f043e3812b14fe1f0c4ea812900de2a4c18d8285083e1c24554811f07361a6c04386f3005a010435c878d0c92072c1ad834b076e0eb41dd81030612286c0f8847901fe0692095c12b13ad03064ed8a73139e1c6c3c0828513d6074c21180390a0223e431b81cb0b62018c37985fc815f27ac54c89d081471f8405140a793ae058c09740a393ae0a1421180390fca0bfa040c9d10846003c18d89d513b200e403f840b085624b438089db04460a1453989cf089e2aec0ab8a3d13ae264c04689eb0a021bcc39489fd0092018c01b81ba80ff276c3eb87d511aa02040c089d6801f003c4e8407b920a275c4c98a73139e195403d859106be23ac01d80cf0852023203dc9050dea04d42d6825080ef275c45b89db13261cf4482879715ca21a44c3405793b627541428a73139e107c051808700f6276c4ea89d9044629cc4e789ad15260b5402b872d1286029c03b89cd14121c342f3407b8e020e6c1cf86f304e21bd44d7812900de02d408b88a9081600b435c89cd06b60d2c38d878d017a0edc1d683bb02060c2450d84d9138501de39686f5135a01ac3c081af0cea0ae43e489e680af0b540378a930252021c4ec841f050a113c55d8a990df61bcc1998729139a01ec03b807f04e6103410c821f0422030402b821d0176040c0b9816f0e9a181452c81f10a4629ea051c9d513b228cc0db844f1576055c51e400f93b2276c0d6800f13ae264c4ea830d14d60a142118039011a033c53989cf06be000c05189db001e275c4c989d514d60a142118039011a033c53989cf14661cdc4a384690dd60fac22788c90fda1fe449688f90df6273435f83fb0bea183438f881e814706e4496840b139a028c4d7887910f61e0409a89128147) (ReplayFast.packedGroup 6 0x19c4ea80db128e01ec25484b50ec20c3405e898f0f8a049c4e88873005502f612589d08057001c00181db05021e542ce855708be138c0a380bd153e0e9c015877880f7167400380a313b202b403f89cd145627544d783bd074e0ea437980dd064a00b4488859d000e000c44a81db08da291c282878b09f201ea06ec0ad135e0ef41d483a70de60d94362811b13a1036e0518ad307560ef2068c8590de625a439c86b880ab2764051883d0b3a001c056807f139a28ac15b864303f2019c04e817d13a217040b583a710b21bcc39c81eb0d72015433f40c1875620dc38040af884602ba033c9d5000e000c14081db0aae049c41480a313b202b403f89cd010228ac49c8505153e167405e889513a20a8c4e4820f023a1ce4488827b09f21efc3ee885300cd02f62ce80070006076c2ab8a9f0de6055c0ad846b151a168a057ca1300a902b60568007074e16740ed83a906d102b6003800303b616741c9845f0e82291c10989d0814f000c54f86f2814b00e436586f28147001c1e140a18b3a27541918450813b0a943c08392813708dc4e8407f80fe001a048c59d0aa60236213824e80ff01fc4e8408180060a044b58189153e056c4f581ea80ff01fc2ce84e280ff0e9c1d486f30b3a271c4e8407b814a036c08789e4801f0a040074077813a028203ac003000d01b600c89d5063a00d4211882506d5005650b86a501ba03f400a4069935e1aaa02ec28d006601743cc4047883e02fa01fc25f11cd00f6174837c807726f467d401f855a111200bca81008d005617685a5055d000e4ea8075000616744ed85a10b4a29cc5f089cf13b2352c0408db5003e264c41d85b710c22744618867b007627345b182ab113a1b7c2798af3007a34d42f98bd11412234452d89d30eca0bec00a88cb0c721444298825b0c1e1e5c00b89cd087e16744e885a513b620ec4308403080a290c4e2886510ce05d44b1806908f2235412a87590dae045c02985b30dc5005e6ba8017048a316c37a8ac9145e28540d3886d093e16140848503129e24f200bc6531502111c00b88710e1e26f467d401593b2000c2ce801f14e62f8401d8b630dbe2bcc33d89d513a20aac03a89db1076264c01e85f3139e23445e88a5b0eca0bec69a89cd01ea227461885a510c216dc2d080811b6a352c5a682f90ca62a0401f830118b61cb45648a2f142a1d3c482882b03e201b4504859d13b620ec2d28403080a19dc17289c5022e2194550801480db35d4223801710e21c3c4de8cfa807f00f469a8d4b13b2007c2db80030b3a29cc5f0803b16c61b7c579867b13aa2744155807513b620ec4c985f3139e23445e88a5b0eca0bec3298a8102ee16942d080811b6a03e452b870f05ea005c1828d5513c2278c67d403d807627544e889cd05aa01b201dc9d90006167400f89db1076264c03a85a514e62f844e78285011a2d3403f88f70be600ec62d8091007e2f442a6863b156a1c4c3a2803d025d00fe01d8c5b012229cc4e780030b4a167403a89d9003e02345a688f718622f845e8854d021500ee001859d13b629cc4e78be10b4a168403a89d91a96007c035808d169a01fc47b883b00ee35d401f890508f2264c2f9828513a221844ea86f504d609a4132872d0caa2b243c0825111721d3c48c85910bf6257c415807b00761db43b9816703361b7440f8523129e25fc0678abf07a618841ae88dd0a6e175a048ca73139e000c2d2859d0b4201d44ec8d4b003e276c0468b4d00fe23dc41d80771aea2bcc69a83110b6e02046da82a71402194c5408447002e21c438789bd19f500fe57989db1076264c2f98d35062221842db80811b6a00fc50a83551232316c4d08bd10a560a9c500854d129233ec5638a81088e005c438870f137a18ec38980a6811b276c41d88611326104423a8aed160207b41aa81a110d22a9a03fc9d90006167400f8a730b4a01d44e785a10102163c2cb841f050a023423c807f007102364ec80030b3a007c53989d5139e16942d080750102276c41d88610b2e163c01f8919136602344ec80030b3a276c00f883b0b4a0d5403a88ed13b620ec4308993116e2b8c39e879710d21cec431408d811a107c1428325005a056c3c4878d00fe0ecc4e183cb078a293c20782e9025902364ea82d5083e27440378285065a00e2036ca0900d9021e09a83d8803f27544eb8a73139e000c2d2859d0b4201d44ec808105aa165c2c782dd061a0a14280801f02ae056c37983330ad22aca040c9db013207bc3e387c111a901fe05d80bd079a0f2c0818a1a80eb000c2ce89db00fe01d403cc83b13b101d64e889d5000601d44e682ab141227ac394809a80eb275403f89d9050a108c01c808d1556000c2ce89db061a14044fe82e112121b341b98375132601244e885970b1e29cc4e7888500ea02040fc81e5056217ec04d81cb00f20244343867d018a08ec2668073054a0d4203ac285084600e40468aab000616744ed830d0a0227f417089091326012436689d10b2e163c2d28a73139e23b44a8814303ba2194436808700ea072c343867d0829026e01c8423061a1b3428089d1050a165c2c7806300ea048c2b989f1030d01d64e8831d02621ff41308074810f00e4211830d0d9a0dd428085a713d627441428a090542045c1a683510136289403180790189020628089eb00720a1421180030b3a)))) (q (q (ReplayFast.packedGroup 6 0x29dc0388031007a232c212827f000a020c03980be800b00c401e88c917ee2fd40de89cf0e4e1c8400689db11860f4c41d804100f206f44e787450386001404d8059019a2fdc5fa8575006200f446487270e4200344ed88c307a61094029883b0e260d7c017800304fe071c0e68905120e019c4ed8a771076000c13f804508f2232c21281270ada2614250853913a2060c27f80090b9a23a2022c84f019e29a448a857b02de20240798aef0089019e4e6806b0a72261412380cf0bc2189c2648085123224742c885550aa10166018803d11922fdc5fa81bd139e1c9c390800d13b6230c1e98a771196109441d87450e260d7c0178041156e0164041891503ee261429c89550bde273403385c908f2287a02cc9db1076049c001827f017e02ec039818302de01642b68603056a202202cc5e308f2016203cc5e3130a14e44aa85ef0b92019c4e6407180e224542b685c713a1009601c8189004a01c403c8073018901e62808ab517ea070c40982d912ca29044ea40258a0200e40938ab517ea020c03e81c310260b6401280c912c901c642785bc80cf122c4e8403180a600344ed803d107606f44e787450e260d7c001827f00ce213c307845501160b8440485bd0abe159403883f30f3a07f4262827f13a22754174812900620e0420c830901aa02fa038c00d13b600f441d8067109e000c0de89cf04fe1d14389835f00a6183c04585bd08aa0b8401c850112d6108c21080c50c6a01cc46840678ada00bc093800304fe280c2808ad10fd620a40e14055824e09fc501808113d61c5a029c00300560a0a017c055005e00344ed803d037a273c5fb8bf50e421c9c42e80531192230c1e989d880a700bc212805306362ad45fa803900ce274401580031261019e2808812805f00bc4ea4055801a276c01e883b13b100be00689db007a29ac006803d13b600ac4c78003037a273c5fb8bf513a200bc3d0812714aa15d41418196805f00f400689d100a60c6c4ed88fb0056263c00181bd139e00e4211805517ee2fd40108371005e15d40af84d480ab24c40e14053801a00f402089db11f600ac4c78003037a273c13f8ab7013214ac2838039084627540d9830d00f2014c00689db037a273c0208099084623ec29589450072141c01e827f17ee2fd43908727156a0c3403c816110ba23141e989d880a70b842d887a30fa62742026ca590e7d01164e389d08083057413f8188807b275c0038089000609fc1f289d0805f0cf416b837109b500ae0e789d08053148455f40139092276a006c007001a273c35689d0801b00bc00380030502076c056801313a215e40068503007a024401484230b3a0ce42d88041005200342818013000e108c2d883390056025c4e8857903b602b413184b306ee2752020c895031a205c15185c51026036403880830a9e035c062403d8ffa098c26f400d93b201fc4e680130b3a001c0578423013a02b40068149029a17d40ca88bd0f321af426686710b86014c4ea400d93aa028c4ec800708461674060803d0146019c03f89cd13b200ac320800d03e61e7c1af801313a2001c140859d131e2bdc534403d93a2167419d400d93aa0c340ff80070052076c2ce86e713b202b4140807f139a00f400686710bf6189412c86850089003601e89d900fe2734015864300ce02b4050884d136e003201ec02b13b201fc4e6864313a2167403380ad001a22240a0833a801b00a40038013084616742058959074e00341a586cc801b0034379801313a220640498858805f0c344ea402b8026167403f89cd000e276401480af084602b4140803d0a0600ac18c802f02b6020c0c5402b80ce00f4545894512820034056807f0b3a273400389d9015e128c01589d10846027405181db011e1b1434e8859116207ac1c18969066e000433a89b700d60fa4557804d05c217740cf8386807b00a403f859d139a001c4ec8013013a028c01e805513b202b403f859d139a001c05784a30026027418c802f01062754029804080ab015400686c513a2167403f89cd000e02b433a8859132d01564ea830d139a02bc21181790bba0d7c01681ff01060c743664053805201fc00389d1084602840ed859d0dce019c05689cd0ed219b428f8761020101062eb80530f1100f64e8857900520034056807f0b3a273400389d9015e128c01580130142076c04e80670146185401e89d50dce0c6402089cd084600bc044808b09d61a1c3cc86c103be020c251828100aa19d43b4866d109a147c0d1858b12761f6c4aa894f062a221c55e82bc80ab175c029860704c6137c18e87b0807b0034056807f0b3a273400389d9015e128c015861505de2744009806701460a0404786c50d3a29a41708859007901062ea80530f1100be2118281139a00bc016865f082900f645888768027001c01c400d93a2167403f89cd000e27640578423013a02b4006801300fa0ea40f088b10706025c33a85dd007200b61408299017500ae4ec80a3000e16741d5883706a625640fd87ae8053274403f89cd015a019c01588fd11fe22e4003800303b611e42ce88fb0ade036c05189d914560274140869d103a0e2c42c89d50aa60e9c1d483650e7204a437980d103ea00b40208911031a09ec029851f0b76133432180550bb600a42eb850f018610ac082803d03e100ae2ce8007014602b405081db0dce) (ReplayFast.packedGroup 6 0x27ac2118039011a0c340f5820b0d99048615485970ddd01de00380e102420a044f5896b140600e428081eb0e2e061c03e8076826b012c367408d800e159427e808c82671534021413197c20b8c37e80050dc22f443e8412f800e16840b440178a26117400b8131098e12ea096c573046904ae16a850903d504662b2824e802f001c28b850f00fa04640f5400d801a005a018c00d0061048e006896e805700340154099801a0262051c00d014500960068024801300340044059801a016200ac00d002901a6006806880af003402b4087801a021a008c00d0021036e00680da81b3003406c40d7801a035a06ac00d01a9034600680d0819b003406640c3801a030a060c00d018102fe00680be817b003405e40bb801a02ea056c00d0159047e00686aa823b00342974071801a01c208dc00d1511004e0068012814300340504115801a216a04ec00d0139026e006809a8227003443a4105801a178a049c00d012504062818039067103de60d89d11862115c02140cf8f26272a065c9d519f6339433340c58be212c203cc0c513b1016e37a807880070154006805b000626dc04e89d10cea001c4e68763019601f42f28873115603244ea889d1006051c50486ce802f01544ec8d4b0b6e005a065c96f00aa016c04e887912de0154003805b013a17b405789d08193001c07e89d0818b16dc52940af824e0a344608808811f2b34047408384a629842474079939e01d600386c2809b2744618882680871bf4026403181ea1ee441c8056804f0a04018836b0086009c0624067885623942f8405b8146026433b800280ab001c4eb80e10506073c4e8404d924e0014221403f82a224da014c4d905d21ac2010c93713f22964503401f809a24da001c007050200a400f89d1000e0154093802113a2001c4ea89b7113a000c39189d70ff62762010c4b1004201d40ee80f7012602844eb893104121f4c04e88b703e215b404581ff029602bc4e786ff0b5a0d844ec402193aa001c02d89d10042015400f807513ae019c06e85230a42273c37a8a5f0a0600a44db880308f228fc4ec8a2b007e07c447983e1159501d6093856900f2231a033c01f13a212c44ea89b7013a03740e7810513fe019a01fc03f1261019e00382f70fa615b4041814e80ab001c02a89d5061a001c21180390d9a0dcc1ba81270a02061c4dc889114520374014801f13a2016c2b2848300ce073c4e84067926207c408a81bf119900a601487c301ba275400389d1003e28a414081cf05ed00a600387c30fae1f5403889b7114e0c6c00f89d113aa15b42f687ff08f220ac07e89028043016c4e8801f00522754003802100720c3451483e300ce275c0ee81008053026c00389d5125e0a3403a81a9139a033c1f289d91456275a010c281000d007e003828113aa0ba44e88007136e276401086f5139e01d429080290226007c02089d6804303744db89d5004211e404289d905d2274400380c9024e007c08e40c993aa0c3428085a6804327540108023000e018c4ec89d113aa03744db8abf010a028c04c809b0a1a14742918013098a016c00387c314be140c39f8127093e046c2b6856501920b8406589d7122e203405f8ae310ca10ac4e6800910be23a200fc7c313aa02fc3fd842b139a007c1928362803f11844ea86cf0a2e01f428a8a9f0b7a100c2008565003e0e041b6411d8e46275a08dc285011203841f24115800e063c4ed406d80da272a089c37102b1014e08a811300a502162898084810302044e5411181c2134a073c0e7000d029605289ca80bb01744e5410f8af21d3c4ed4047808e272a085c5790286276a084c57910dd031614080c4811b163c046401f8afa007a082c0e10b8d040e14087dc820300ac4b840ff83b21822001c003000d03f6070880481f303844e440f78006001a076c0070a02286401c849301da0c7207ac227158d039e03986b080db006c03640e18006001a06ec003000d01a603489da810f021c4ed40db889a276a06cc3b113b5035e2b589da81ab13444ed40d18a6a276a067c0e113b5033631889da81872abc4ed40c18536276a05fc89713b502f609a89da817713744ed40af8f66276a056c73d13b5028e48289da81431cd44ed409d9082276a04dc8fb13b5026648389da81271ccc4ed408f811e2762048c813030d023e6a585b713bd021600385231006135c2e481528103108c4034019845e006400e852680ff001c37d818880f723a42de40798006001a039c003100a13ca038c3e913b501ae2628103100d019e001849505ed016e54989d480b3049c1468ac109620022029c13d02660a72024c0f709e501160ee88e08083049c391403d80fa1f4a018c05b00be0312017cbe114c6273a002c9d9006200140e789d0800b0014017800d13b626bc2d28afb061a2752018c031061a2752018c9d7006200bc00689db107600144d789ab1352001c2118281000616945fb8bf50816213c2a18273139e04443a287130e420e1401c816d02e200f45fb8bf5039a16942b68985052a0824272822d11d2274201eca6900920b8404589fd07e6246a018c00705020622017c005135a00344ed402b935a276a002c007000a2762012c0030056178c2b68808801316f4100856d03ba1782002c02f000609fc0188425004a00c400689db007a20ec0de89cf0e8a1c4c1af800304fe)) (q (ReplayFast.packedGroup 6 0x43424e81f1157e04b42dd402793a234d400489cd0a1212bc3674021804201d45f04021800e27440048b4d11ee2d8c56285cb01c2306c3dc800508ae032444e8055003a081c2d480cf08b20b8c17d80f7001b000c6da8dc50246194c00689bd19f5007e001803b001900264e889cd0542002200ec9d1139a03640898123023e026c08581dd0142024c022830d000e274444e81f105d2273421f801d13a2001c04d8123113a273437a80cd08460c7446d81010ec100764e7804f0a4204e4063836e8037001c4e88281039e16f200bc9d1010a2afa004c00713a2000c22b89cd11ce2d8c562801700aa048c06c80e11836004c1458d350b5227642db801f1862212c00e800713a2007c4ec8055139a03640d480e10dea048c14688e7087e227404a80090ada17b4085804503e20ba404281d7028e04d400d400993a2001c4e6809501b206a407080130dea22742798123024e10fc057808b0162038c02586cf004213fc26b800880431284089806901ae042c0228062803b16040748be10dbe02c437e80af05c615b42b2855f0bda0bec085801d008a121c1c78db519f62b1c6a5805717a21b5452d80f6803f274400388e7113a11e404d809f13a2000c0038017013636d423c805513b22d8c56289cd01b2038460d828b0b52004c69a88e7113a37140918457040e10fc2b685650abe30c4425801d00121474290850d0dbe1fc437e80e3069e0b8c1ab82fb158e003406588cb0a0201b44dd400993a2001c04b889d09e6273406c8127051a10fc0a386b1157e21cc2be821704360bbc0f88aa5001211940e081bf016202dc442845301c60d1c22d401d800e27444e688e7087e227402980e9016602c407985bb028e2afc4398058802f03744e88007139a1d9c473889d13a2255c00b81f08037001c4e880e301be02c410a4013800e01044e8400f80f62742001cd75000300ac00389d10006073c140801304e61014201859707ea003c0008035000e27444ea801b0856275c04e80e1039e049c037815b0de61b3c09b875905ca0b8400e880d0ada129c03389d8803b001c4e881cf0502038401387d28037001c4e881cf00fa16cc304401393a2000415089cd11ca2762007c00713a20004001852d139a23944ec40018002003c003842300ee170a007c9d1000602a406d876f139d00064e8800300021dbc4e740018b862744003803f000602a400981cf050200041fe83f90f562734330866f0ce6046c29589d50a0602342d381048003001c4e880a9007e000c07e803513ae027400980e1039e0a0400083f108061eac373889b13e6273415186610cde19cc00d811b0a5603044d989d5024e2aec291805d0046118436780a700fa15b42de87d30212083c02f4001800e2744054803f0006004c0e78281003a0084000800713a2000c01f801d004202a407e803513ae027400981cf0502148c4ea8129001e19bc339811b0a5603e409389b3020601fc011806b0d9e020413b400f800e27442918003139a01442964001824e00044e880070006038400980a9024e03e401a89d7013a073c14084790132028c3bf89cd152e14b428a848b02420fd42c780bb0de601fc162849f017e007a000c52b0182003c37886fb091609dc4e6877f0002020408b408d93a2001c00980a90006073c373811b0182148c295850313aa27cc151889b006a275c04e80f9024e2aec03f806a810301f4088407f800e0a0402e80330832109c505406b800e274407e80e1039e0a0401184610d9e029c03e86090ada1f4c10a810900bf0ba40eb402393a213cc0a3810f0e7d008600389d1015200d44eb809d0026000c10c86650cd2273408d852d0df603042918050803b001c21180768037001c054807f011a108c451803513ae0274009806b0ada0084003828100360074445805f01010086036800713a202a403f80fd002613cc010852313aa14ec011810480db001c4e880e1039e0a0417082d90f461f4a035c9d1000e03f407081cf050229bc035806d13a2001c07081cf14de0a0451d82d9108e0a22036c0210a4601b429d407793a2001c07e828100ee049c2808039012102fe2b682e1059e20343e94051800e27444ea815b01fa2734028851509e61b3c56f86f2807f004c01a89d7017e275403f800713a20c3451480fd0152004c27981050b4e00fc291802880ff001c140807f0aed04164e88007061a03f403b89028153000c003823113a100d64e880070502038404481cf11e1004e01a801313b100d63e189d5006a14744e88007039e0a040c4896b024e056c09b403d824e04da01ac00713a21f5c054811b0f86275418d80e1039e0a0408280350846001a01ac125006a01f42d38abf08fa12041014035800e274407081cf05021b340928035007902a600384230152275409d8105800e27441b9837106ea0ddc07081cf050203f417b831d0ada15942af8105149621cc26f413b81521f0c18d81f9024a2752080c101000d049600389d1039e0a0407080fd0f621b343678035157e0bdc0a3810f8ada0422054c00713aa11e40548423000e274407e89d5157e1f0c18d81cf05020384366803505ee01cc0a3856d1446043c0c288a5097902a64e8800701fa2afc07081cf05020ddc1ba8373063a0bdc03980e7028e04942b2897b05de0d141a388730afa114c054832f01c504de00380e10502) (q (ReplayFast.packedGroup 5 0x3f407c81cf01c2049c14685bb08a6130c27c8601047900360068c5b04d6005a006c0e1183601d45f085f9002a2744003858f01c204a407e81cf051a003400d850f0702140421180d30a1500565b081070f7228040098d35000a2a4c6e28cfb01ea00545e88a5a802b000c6a589d900aa16dc54080b9137a01e443883070e8e023c00a4017800e049c508400d93a2001c03781291412003421f8127051a276403e86cf002e274400380ef006610cc045858f01c2004c07c8055022a14040c380d100fe01840e28885016e116a00bc00713a201bc50481eb05d61b3c094800d152601d44e7848b0b4a0a3407385230b92026c00b83ef015603b200bc001000e27440378a0903d60bac36780e70a1a03f407c812712560b9420c81f1154a06fc54d400993a2000c003828d00ea2f844e789cd16c62274004852d152e041c0758c5b0916056c13081570b4a163c07080f9025200340958c1b1a6a005c00c807d0d9e07ac17580e70a4614342e487f101360d3c6da8d0f19f601340184019800e274444e8073025203e40e780e102b6273421f801b0fa60ba400c82e90a1a0df200cc0e5042a085c04a86cf0971005e00389d1016a0ffc03e809501fd002e02a89d90042005c03a800a802f27440038123022a047c04d81130212011404980a1019210fc0d486f5019a0c342118019063a040446f400b800e002c186842300ed00364e881cf0079002e003801d13b200840708c1b17c2002c4e7805b0246007c0118017017a030c013802505f630c45e88013005234d400684750d16021a006c9d107ee115c5a681330019009e2fc884a804b274422b8c1b186204c200bc9d10192047400b887310561622011c9d9003e045409184790bda274400380e108c602bc03e87390f1e1b3a00fc9d1000e276401080e118362f8400585f907ee36d422b8dc5022a048c0ee8c311096009c141802317a234d401486fd003e27440038c3103ba2f8422b8c1b022a048c021854d005e28245a680710d9e02b43cb807d153e00942b6886907d9007e17182fb158e007a011c093014224644e780c9024614ac4018023152100a63e880050dc1009e4e880e1183617e44258c310142002c4e783f708ae046c5e88013005e020c69a80f70dfa0b8c17d800c804304fc4e8401d80121174003800113a2002419189cd087e2274220829312ae031400e85a100110076488840700921c5417582a100ca04ba004c00713a2032444e8055003a13cc4e6805b0246002414080211a6a0b542b48089008e03c407980271202140c015831b064a03540148517041900ae003800113a2227448089cd087e2ac413a83af0772) (ReplayFast.packedGroup 3 0x13aa0c3400089d1000e000c07080131a6a01d45f08c1b0bf203f407c81cf000a352c54989d900aa16dc1fb8dc5001a244400c8011000227440038a930016003400c8911039e01d44e78d4b13b201542db8009006e04a407e80e1024e0a3421185010072005c205815b001e001c4e8850108c20bac16989bb06ee0d24073400f822e029403e865f0a1e003c0168187099a14340e480fa8023316c227893f0dde1b945b08a4b0b76005408381c103921ee40f88bd114022afc67d80f514b6118405c80a7137a121c6da80108033001c21384ff0231005600389d10252))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840000040000040100000000000000000a0084020000820200004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840000040000040100000000000000000a0084020000820200004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840000040000040100000000000000000a0084020000820200004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 45, 53, 59, 77, 86, 91, 101, 103, 172, 182, 206, 230, 235] 0x840000040000040100000000000000000a0084020000820200004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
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
    exact (j11.mp hpred)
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
    exact (j13.mp hpred)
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
