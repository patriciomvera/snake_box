import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x146685508)) (leaf 0x1d62b45588b)) (.fork (leaf 0x1aa15422815) (leaf 0x1fe3ec798eb))) (.fork (.fork (leaf 0x102131) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x15687c)) (leaf 0x1722d454839)) (.fork (leaf 0xd219c32829) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x114621440))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1606b9296)) (leaf 0x1121b1)) (.fork (leaf 0x10915f) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be36c6985b)) (.fork (leaf 0x11718d) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a632c61883)) (.fork (leaf 0x1021c437831) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xda1742680d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be27c4781f) (leaf 0x130e5a27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x15269d28e)) (leaf 0x15e2ac5388f)) (.fork (leaf 0x1b616c2581b) (leaf 0x5b036))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1b235c69897)) (.fork (leaf 0x20220438861) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x17a2d45683d)) (.fork (leaf 0x1da1c43684d) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17a2744a81d) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x14f8ee)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xea19431845) (leaf 0xba16c2684b))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1be35c6789f)) (.fork (leaf 0x13a2644a893) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d633c658c3)) (.fork (leaf 0xea1cc2a835) (leaf 0x124818))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13b66f4dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(prev h 42 7 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 50 3 (by decide))⟩,(bitC h 23 1 2 (by decide))⟩,⟨(bitC h 46 0 4 (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 46 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(filled h 26 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14c69128a)) (leaf 0x1da2c45682d)) (.fork (leaf 0x1b617c2e85b) (leaf 0x2023f47a8dd))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x129822)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x63e)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1d61ec35863) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f63b47586b)) (.fork (leaf 0x13e26c4581b) (leaf 0x1378be))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1656c3584)) (leaf 0x16e2cc51833)) (.fork (leaf 0xe619431843) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1a224447889) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x122814))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1e638c69873)) (.fork (leaf 0x1822844f891) (leaf 0x136e6627e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x159eac556)) (leaf 0x1622bc56831)) (.fork (leaf 0xba16c2681d) (leaf 0x12222408809))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13623445883) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1de1bc35867) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1be2844f88f) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1528f4)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0x1ce1dc34867) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1d239c638a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1dc33837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622a452889) (leaf 0x14167b4f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 44 5 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(finish h)⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 77 [79, 69, 13] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 51 6 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 48 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(pinD h 57 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x14968b288)) (leaf 0x1d62ec558a3)) (.fork (leaf 0x1b21842c855) (leaf 0x1f63ac6d8bb))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x18ff1862e)) (leaf 0x17e2ec5989b)) (.fork (leaf 0x1d21a432829) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1762744d88b) (leaf 0x11762726c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1626bd578)) (leaf 0x1762d459833)) (.fork (leaf 0xd619c32863) (leaf 0xda19416825))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1b632c4d85b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1181c5)) (.fork (leaf 0x1e61dc39863) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x133e604be)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1566a5290)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x2402803004003004))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x18628c41803) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1822fc5b89f)) (.fork (leaf 0xe21bc35867) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x173ee02a0)) (leaf 0x16e2cc53837)) (.fork (leaf 0x390360680ca18822024) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1d639c718c3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ea1d432835) (leaf 0x12589a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13e675282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 43 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(prev h 63 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 50 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 47 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(inc h 55 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14ee9628c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1b617c2d853) (leaf 0x2023e460881))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12a8a4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xfa1b435865) (leaf 0x11a804))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f63ac7186b)) (.fork (leaf 0x17a2744d81d) (leaf 0x11de34270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1696cb29a)) (leaf 0x1722d459835)) (.fork (leaf 0xe61ac31823) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x12e25449883) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1a232462889)) (.fork (leaf 0xf21d439855) (leaf 0x123816))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14e29451883) (leaf 0x140850)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x15d6b3564)) (leaf 0x1e22c457831)) (.fork (leaf 0xc217c2d81f) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1c23646a899)) (.fork (leaf 0x13a2444688b) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023045c8b1)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xc4581300))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e26c4781f) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1548f8)) (leaf 0x1822e45b899)) (.fork (leaf 0x1ce19c31827) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1722644b889) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e2344678c9)) (.fork (leaf 0x1021e43b869) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x112a23)) (.fork (leaf 0x1762bc568ab) (leaf 0x144681286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 45 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 45 [47, 41, 109] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 52 7 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(prev h 49 4 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x148689288)) (leaf 0x1d62ec578ab)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1fe3ec758bb))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e6354698c3)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x15787e)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xf21a432849) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d239c54869)) (.fork (leaf 0x1b627c4e89b) (leaf 0x115623444))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1616bb574)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1021842f851) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f637c6d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x1e61ec3a873) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f63d479873)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x132e5e27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610d) (leaf 0x1546a128e)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x72064))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ae34c63897)) (.fork (leaf 0x14622c41803) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1da1b43284d) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x150870)) (leaf 0x1722dc59897)) (.fork (leaf 0xea19422825) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x116a2b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1d432835) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xe214426849) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1418d2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 43 4 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 50 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 2 (by decide)),(inc h 46 7 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(filled h 49 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x14d69328a)) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x2023fc7b8bf))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ea3646a895)) (.fork (leaf 0x1021f43a83d) (leaf 0xea5cd252)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11be3026e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1686c929a)) (leaf 0x3643c85d0b616628849032)) (.fork (leaf 0xd619c31823) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x16228448889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x19231c62889)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422744c821) (leaf 0x137e6827e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x14a864)) (leaf 0x1822c457891)) (.fork (leaf 0xba1542681d) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c23646b859)) (.fork (leaf 0x19623c45883) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1de1bc3584f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1fe3bc758af)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1538f6)) (leaf 0x1722dc5a899)) (.fork (leaf 0xee19c31847) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x101177) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22c454889) (leaf 0x14267d4f8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(inc h 44 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(inc h 52 5 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1458da)) (leaf 0x1da2c4568a5)) (.fork (leaf 0x1b21642a819) (leaf 0x2023f47d8f5))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e635c69853)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2b9)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x1d61bc35863) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1da3ac718ab)) (.fork (leaf 0x17627c4d893) (leaf 0x118629450))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1646c1580)) (leaf 0x1762dc598a3)) (.fork (leaf 0xe61ac32863) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1c23746d89d)) (.fork (leaf 0x19e27c4780f) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1e61ec39833) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1c22844f89d) (leaf 0x134e624c2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x149862)) (leaf 0x1622bc568a9)) (.fork (leaf 0xba16c2a84d) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x15226444809) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xe21bc2782f) (leaf 0x11d88a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x14227c4d897) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x176ee65ca)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xde1a433847) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1e639c718a3)) (.fork (leaf 0x13e2644b893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1be33c6584f)) (.fork (leaf 0xfe1dc39867) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x109151) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15229c52889) (leaf 0x142854)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(start h 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(prev h 51 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 56 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x15069928c)) (leaf 0x17e2c4578a7)) (.fork (leaf 0x1b616c2984b) (leaf 0x85))) (.fork (.fork (leaf 0x720d412815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021fc2f83f) (leaf 0xee5d5254)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1822f45a89d)) (.fork (leaf 0xfa1b43582d) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1ba2f45089d) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x16bed029c)) (leaf 0x1ea2d459835)) (.fork (leaf 0xd219431845) (leaf 0xda19426845))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16626c49883) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d234464889)) (.fork (leaf 0xfa1d439835) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x15e6b5568)) (leaf 0x1822c456891)) (.fork (leaf 0xfe17c2d81f) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1be3746d85b)) (.fork (leaf 0x15a2744888d) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x19631461883)) (.fork (leaf 0x10a16f) (leaf 0xc658523e))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023c4768e9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1558fa)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b22644a889) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e234467891)) (.fork (leaf 0x1021e43a839) (leaf 0x12781e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1762b4558a3) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 45 6 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(forced h 1 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 53 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 49 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1448d8)) (leaf 0x1d62bc558a3)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1fe3ec798bb))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1887092ac)) (leaf 0x1722d44c839)) (.fork (leaf 0xe21a432849) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x10613f) (leaf 0x1f23a473869)) (.fork (leaf 0x13e2744d88b) (leaf 0x114e22442))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x160eba572)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x10c15f) (leaf 0xbe16c0f81b))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1be36c6585b)) (.fork (leaf 0x15e2444788b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x120810))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13e84c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x15369f28e)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x6704e))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1ee3646b897)) (.fork (leaf 0x20220430841) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x17a2d44e83d)) (.fork (leaf 0xfa1b43282d) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17a2744681d) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x16fed829e)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xea1a432825) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16a2744a893) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1b633c6588b)) (.fork (leaf 0xf21d432835) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13be704de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 43 1 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 50 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(inc h 46 5 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(filled h 38 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 54 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x14ce9228a)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1b61742d853) (leaf 0x2023f4768bd))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ba3646a855)) (.fork (leaf 0x104a07) (leaf 0xe95cb252)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1d61ac3182b) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1da3ac5586b)) (.fork (leaf 0x17627c4d81b) (leaf 0x11ae2e26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x165ec4586)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xe61ac33863) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16224446889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1e634c59873)) (.fork (leaf 0x1822844e899) (leaf 0x13766727e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x15aeae292)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xfa1742d81d) (leaf 0x15222414809))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1b235c6a859)) (.fork (leaf 0x13623c45883) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11e80c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x17e2844f81f) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x17aeee2a4)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xde19c31827) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x12681c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d22a452889) (leaf 0x141e7c4f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 44 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 51 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 48 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 57 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x149e8c288)) (leaf 0x17a2c4568a5)) (.fork (leaf 0xf21642a819) (leaf 0x3f43f87e0fb1e43685d07a))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1e635c698c3)) (.fork (leaf 0xf61cc3583b) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2b5)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1d61b435863) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x117e2826c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x14c8e8)) (leaf 0x16a2cc51833)) (.fork (leaf 0xce19431843) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ae324638c3)) (.fork (leaf 0x1e61ec39863) (leaf 0x121892))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ee3cc59873)) (.fork (leaf 0x14227c4e891) (leaf 0x1346614c0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1576a7290)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0xc21742d84d) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x15224444809) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe21bc3582f) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1131ed)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1518f2)) (leaf 0x16e29c4b837)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x1d639c71863)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x19e32c6384f)) (.fork (leaf 0xf21dc39837) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x13f677282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 43 7 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(low h 125 [126, 127, 121, 109, 93, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(start h 2 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 47 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x14f69752c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x20238460881))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021fc3785f) (leaf 0xed5d3254)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xda1ac3282d) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ba2844e88d) (leaf 0x11ee36270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x14e86c)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x107163) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x13625c49883) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1d232462889)) (.fork (leaf 0xfa1d439865) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15629c51883) (leaf 0x139e6c280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x15deb4566)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xbe16c2781f) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23646a899)) (.fork (leaf 0x15a2744688b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x10716f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xba14426845) (leaf 0x114a27)) (.fork (leaf 0x17e27c4d81f) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x181efc2a8)) (leaf 0x1722dc54839)) (.fork (leaf 0x1ce1bc33827) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422644a889) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1c234467891)) (.fork (leaf 0x1021e43a869) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1d62bc568ab) (leaf 0x144e82502)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 45 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(prev h 49 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 59 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x148e8a288)) (leaf 0x1d62bc5588b)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1f63cc758bb))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x18bf102ae)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1d21e434865) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1111e9)) (.fork (leaf 0x1762744d893) (leaf 0x1368bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x161ebc576)) (leaf 0x1762d459893)) (.fork (leaf 0x1021842c851) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f636c6985b)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1131c5)) (.fork (leaf 0x1e61d439853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13365f4bc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1488e0)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x2102202402803004))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee35c63897)) (.fork (leaf 0x14624c41803) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1da1f43684d) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x172ede2a0)) (leaf 0x17e2dc59897)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x20238440861))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2744c895) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1d636c6588b)) (.fork (leaf 0xea1942a835) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1141f5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13de74282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 43 5 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(inc h 62 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 50 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 55 5 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14685c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0xf617c2d853) (leaf 0x2023fc60881))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1b23544a855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1822f45d89d)) (.fork (leaf 0xe21b43584d) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1422744d895) (leaf 0x138840))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x168eca29a)) (leaf 0x1722d4598a5)) (.fork (leaf 0xe619c31823) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1a22c448889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1b232463889)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1c22844e891) (leaf 0x13866927e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x15ceb2294)) (leaf 0x1e22c457891)) (.fork (leaf 0xfa1742681d) (leaf 0xda1341680d))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23646b859)) (.fork (leaf 0x1962ac45883) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x118a2f)) (.fork (leaf 0xde19c2782f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x13e26c4b81f) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x17e6f52a6)) (leaf 0x1722dc5a839)) (.fork (leaf 0xce18c23827) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x13225c4a889) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x108177) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x142e7e4fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 52 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 49 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(inc h 58 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14be9028a)) (leaf 0x1da2c45688d)) (.fork (leaf 0x102159) (leaf 0x2023f47d8dd))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e636c69893)) (.fork (leaf 0x1f61ec3585b) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2bd)) (leaf 0x1f62ec5989b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f63b4758cb)) (.fork (leaf 0x17627c4d88b) (leaf 0x118e2a452))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x164ec2582)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xd619431823) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x14224447889) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1e61cc31833) (leaf 0xced96242))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1822844f899) (leaf 0x13f8ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1596ab292)) (leaf 0x1622bc56891)) (.fork (leaf 0xba16c2a81d) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1922a444809) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xde1ac3384f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1e23bc678af)) (.fork (leaf 0x17e2844f897) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1776e75cc)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1ce1bc34867) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16e27c4c897) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1be33c6384f)) (.fork (leaf 0xee1cc33837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1722a453889) (leaf 0x140e7a284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 44 4 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨(bitC h 43 0 0 (by decide)),(up h 126 [125, 128, 110] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(start h 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(prev h 51 5 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 48 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 56 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14785e)) (leaf 0x1de2fc588af)) (.fork (leaf 0x1b616c2981b) (leaf 0x87))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x2022043e841) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21b43284d) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1d632c5586b)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x16ced229c)) (leaf 0x1ea2e45a8a5)) (.fork (leaf 0xea1b432863) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1a62cc49883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xea1cc32835) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x15eeb656a)) (leaf 0x1622b448831)) (.fork (leaf 0xfe17c2781f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x19631c61883)) (.fork (leaf 0x1021c437869) (leaf 0xc758723e))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2023c4768b1)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1857032aa)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xf21a433865) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b22844c889) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021e434839) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1762b45588b) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(forced h 2 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 53 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 49 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(inc h 60 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x144858)) (leaf 0x1762bc558a3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1fe3ec798db))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1568fc)) (leaf 0x1f22e45a899)) (.fork (leaf 0x1d21a433865) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13e2744d893) (leaf 0x114e2226a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x160eba296)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x10aa13) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1be36c6589b)) (.fork (leaf 0x13e2444788b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c632c61883)) (.fork (leaf 0x1021c436851) (leaf 0xc8589310))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13165b27a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x152e9e28e)) (leaf 0x15e2ac4782f)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x6604c))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1b235c63897)) (.fork (leaf 0x20220438841) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xfa1b43284d) (leaf 0xb8569236))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x16f6d729e)) (leaf 0x1ea2d452835)) (.fork (leaf 0xca18c22825) (leaf 0xbe16c2784b))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2644a893) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d636c678cb)) (.fork (leaf 0xf21d432855) (leaf 0x124898))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13be70280)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 50 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 46 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(filled h 37 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(inc h 54 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14c691520)) (leaf 0x1da2f4568a5)) (.fork (leaf 0xba16c2981b) (leaf 0x2023f47a8bd))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x102a03) (leaf 0x1298a2)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1762ac4d83b)) (.fork (leaf 0x1d61ac3184b) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11a62d26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x165ec4298)) (leaf 0x1e62dc59893)) (.fork (leaf 0xe619431823) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1c23746a89d)) (.fork (leaf 0x14224446889) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x122894))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1e638c59873)) (.fork (leaf 0x1c22844f891) (leaf 0x136e664ca)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x15a6ad292)) (leaf 0x1822c4578a9)) (.fork (leaf 0x1ba1742d84d) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1b235c6a899)) (.fork (leaf 0x19623445883) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4781f) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x17a6ed2a4)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x1ce1a433847) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee39c718a7)) (.fork (leaf 0x16e27c4b893) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x141e7c284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(prev h 44 5 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 51 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 48 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 57 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14968b514)) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1b21642a849) (leaf 0x1f63ac6d87b))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1b635c69853)) (.fork (leaf 0xf61cc3585b) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x2b3)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de3b47586b)) (.fork (leaf 0x1b62744d88b) (leaf 0x11762744c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x14c868)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xe619c32863) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f636c4d85b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x19e324638c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x121812))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14227c4e899) (leaf 0x13466127c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x156ea6290)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0xc21742d855) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x13224444809) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1822fc5789f)) (.fork (leaf 0xe21bc3584f) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x151872)) (leaf 0x17e2dc4b837)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1d639c718a3)) (.fork (leaf 0x1aa2744a815) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1a233c6584f)) (.fork (leaf 0xf21dc39867) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x13ee76282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 43 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(start h 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 47 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x14f69728c)) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0xf617c2d84b) (leaf 0x2023c460881))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc3b83f) (leaf 0xecdd2254)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x17a2ec5689d)) (.fork (leaf 0xda1ac3284d) (leaf 0xb4561234))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11e635270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1696cb594)) (leaf 0x17a2d459835)) (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16625449883) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1b232462889)) (.fork (leaf 0xf21d439835) (leaf 0x123896))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16629451883) (leaf 0x1408d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x15deb4294)) (leaf 0x1822c4568a9)) (.fork (leaf 0xfe17c2d84f) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1b235464859)) (.fork (leaf 0x15a2444688b) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x202304588a1)) (.fork (leaf 0x10416f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1de39c5786f)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1816fb2a8)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0x1ce1dc37867) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b22644b889) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1a233c64851)) (.fork (leaf 0x1021e43b859) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x2023e47a8e9)) (.fork (leaf 0x15e2b45588b) (leaf 0x144e82286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(inc h 45 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 49 5 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(inc h 59 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x148689510)) (leaf 0x1762bc5582b)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1f63cc758db))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e635469893)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe45c1380)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1578fe)) (leaf 0x17a2ec5983b)) (.fork (leaf 0xf21a432829) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x13e2744d81b) (leaf 0x13683c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x161ebc296)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1021842e851) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1b634c6585b)) (.fork (leaf 0x19e27c4888f) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xea1cc31853) (leaf 0xca58d240))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13365f27c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x148860)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x79072))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1be35c63897)) (.fork (leaf 0x18622c41803) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfa1b42682d) (leaf 0xba56d236))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1508f0)) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023846f8d9)) (.fork (leaf 0x16a2744c895) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1d636c658c3)) (.fork (leaf 0xfa1d42a835) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1111f5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13d673282)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 43 4 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 50 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(pinD h 47 0 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(filled h 56 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14d693524)) (leaf 0x3b05e0ad1542904602c)) (.fork (leaf 0x1b61742d81b) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3646a855)) (.fork (leaf 0x1021f43683d) (leaf 0xeadce252)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe21b435865) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11c63126e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1686c9590)) (leaf 0x1141b3)) (.fork (leaf 0xe619c31843) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1121dd)) (.fork (leaf 0x1a228448889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1a232463889)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1822844e891) (leaf 0x137e684ce)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x14a8e4)) (leaf 0x1822c457831)) (.fork (leaf 0x1ba1742a84d) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1b235c64859)) (.fork (leaf 0x19626c45883) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1de3ac678af)) (.fork (leaf 0x17e27c4d897) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17def42a6)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ce31c53867)) (.fork (leaf 0x1ae27c4b817) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x106a0b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1d22e454889) (leaf 0x142e7e284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 44 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(prev h 52 5 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(bitC h 45 1 2 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 58 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x14b68f28a)) (leaf 0x1da2f4588ad)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x2023f47d8ed))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e636c698c3)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x2bb)) (leaf 0x1762cc5583b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1b627c4d893) (leaf 0x118e2a26c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0x164ec2298)) (leaf 0x1762dc59893)) (.fork (leaf 0xd619431843) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x12223c46889) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1e61cc31853) (leaf 0xce595242))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1f63cc69873)) (.fork (leaf 0x14227c4e821) (leaf 0x13f84e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1498e2)) (leaf 0x1822c4578ad)) (.fork (leaf 0xfa1742d855) (leaf 0x12620c09803))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19226444809) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x17e2ec5789f)) (.fork (leaf 0xfe1bc35867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x14227c4b88f) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1776e72a2)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xde1a433827) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ae2644b893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1dc39837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622a453889) (leaf 0x1428d4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 44 3 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(start h 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(inc h 51 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 56 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x150e9a28c)) (leaf 0x1de2c4578a7)) (.fork (leaf 0x1b61ec2d853) (leaf 0x7))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1822f45689d)) (.fork (leaf 0xda1ac2682d) (leaf 0xb6565234))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1f63ac5586b)) (.fork (leaf 0x17a2844e81d) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x16c6d129c)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0xd219431825) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1be36c6789f)) (.fork (leaf 0x1a626c49883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d236464889)) (.fork (leaf 0xea1cc32855) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x15eeb6294)) (leaf 0x1e22c456891)) (.fork (leaf 0x1be17c2d81f) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba36c6985b)) (.fork (leaf 0x15a2744680d) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1a631461883)) (.fork (leaf 0x1021c43786d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2023c4768d1)) (.fork (leaf 0x13e25c4781f) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x184f022aa)) (leaf 0x1f22e45b839)) (.fork (leaf 0xe21a433865) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1722844c889) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1a233c48851)) (.fork (leaf 0x1021e434859) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1d62b4558a3) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 45 7 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(forced h 2 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 53 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 49 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(inc h 60 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x147e88288)) (leaf 0x1762bc5588b)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1fe3ec758db))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x188f0a2ac)) (leaf 0x17e2f45d8b3)) (.fork (leaf 0x1d21c434865) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1d239c64869)) (.fork (leaf 0x17627c4e89b) (leaf 0x11562326a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1616bb296)) (leaf 0x16e2d459893)) (.fork (leaf 0x1021842f859) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f637c6d89b)) (.fork (leaf 0x19e2444788b) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1aa324628c3)) (.fork (leaf 0xee1d439863) (leaf 0x120890))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee3d479873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13e8cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x153ea028e)) (leaf 0x15e29c4782f)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x6a054))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1be35c698c7)) (.fork (leaf 0x12622c41803) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1fa2f45689d)) (.fork (leaf 0xda1942682d) (leaf 0xb956b236))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ba2744681d) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1706d929e)) (leaf 0x1722dc598a7)) (.fork (leaf 0xd219422825) (leaf 0xba16c2a853))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1aa2744a893) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1d432855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x141852)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 43 3 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(inc h 61 7 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 50 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(inc h 46 6 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(filled h 41 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 54 7 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x14ce92522)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1b61742d84b) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021f43d875) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1d61ac2582b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11b62f26e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x14d86a)) (leaf 0x1e62ec59893)) (.fork (leaf 0xd619c31843) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1a224446889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ce35c63847)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xd159b244))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c22844e899) (leaf 0x1376674cc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x15b6af292)) (leaf 0x1622bc54831)) (.fork (leaf 0xfa1742a84d) (leaf 0x19222424809))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1c23646b8c9)) (.fork (leaf 0x15623c45883) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1ac2782f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1be2844f81f) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x153876)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ce1bc33863) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c63867)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722c454889) (leaf 0x14267d284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 44 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 48 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x149e8c516)) (leaf 0x1622b45288d)) (.fork (leaf 0x1b21e42c855) (leaf 0x1161fb))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e635c69893)) (.fork (leaf 0xf61cc2d83b) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x2b7)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1d61b43582b) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1b62744d81b) (leaf 0x11862926c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1646c1298)) (leaf 0x1e62d459893)) (.fork (leaf 0xce19431823) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15e27c4780f) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1e61ec39853) (leaf 0xcd593242))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1822844f89d) (leaf 0x134e6227c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x157ea8290)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xc21742d81d) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19224444809) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xe21bc3384f) (leaf 0x11d80a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1161ed)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x176ee62a2)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xee1bc34867) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e639c718c3)) (.fork (leaf 0x115195) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1be33c6588f)) (.fork (leaf 0xf21dc33837) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13f6774ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 43 7 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(bitC h 60 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(start h 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 51 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 47 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 56 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x14fe9828c)) (leaf 0x1622bc558a7)) (.fork (leaf 0xb614c2581b) (leaf 0x5))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021fc3783f) (leaf 0xeddd4254)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfa1b43584d) (leaf 0xb5563234))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1422744681d) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x14e8ec)) (leaf 0x16a2cc52835)) (.fork (leaf 0xda1a432863) (leaf 0xba15426845))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x16625c49883) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1b234464889)) (.fork (leaf 0xfa1d439855) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x16629c51883) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x15e6b5294)) (leaf 0x1622b454831)) (.fork (leaf 0x1be17c2d84f) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1b23544c859)) (.fork (leaf 0x13a2344580d) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x18e31461883)) (.fork (leaf 0x108a0f) (leaf 0x11f88e))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x2023c4778b1)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x15587a)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1ce1dc33847) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1722644a889) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1c234467851)) (.fork (leaf 0x1021e43a859) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x2023e47a8b9)) (.fork (leaf 0x15e2b45582b) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(inc h 45 5 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(forced h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 49 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x148e8a512)) (leaf 0x1d62bc5582b)) (.fork (leaf 0xc21642a819) (leaf 0x1f63cc6d8bb))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x18c7112ae)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1d21a432849) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1b62744d893) (leaf 0x116e2626c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1626bd296)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f636c6585b)) (.fork (leaf 0x15e27c4788b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1151c5)) (.fork (leaf 0xee1cc31853) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1f63dc79873)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x133e6027c)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x155ea4290)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x610a212422843084))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x18624c41803) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1da1b42682d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1736df2a0)) (leaf 0x17e2dc59837)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ea1d432855) (leaf 0x12581a))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1161f5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13de744e6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 43 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 62 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 50 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 47 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 55 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1468dc)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xbe16c2981b) (leaf 0x2023e478881))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12a824)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe21b43582d) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1ba2744d88d) (leaf 0x1388c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x168eca592)) (leaf 0x1ea2e45a8b3)) (.fork (leaf 0xe61ac31843) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1c237c6d89f)) (.fork (leaf 0x340580a012223846010) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1d232463889)) (.fork (leaf 0xf21d439865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227448821) (leaf 0x1386694d0)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x15d6b3294)) (leaf 0x1622bc48831)) (.fork (leaf 0xc217c2d84f) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1b235c4c859)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x2023045e8b1)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de39c678af)) (.fork (leaf 0x1be27c4d88f) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x154878)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ce19c31847) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1422644b889) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1c2344678c9)) (.fork (leaf 0x1021e43b875) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x10c153) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15e2b4558a3) (leaf 0x143856)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 52 6 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 49 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x14be9051e)) (leaf 0x1622b44682d)) (.fork (leaf 0xf617c2e85b) (leaf 0x2023f47a8ed))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ba35469855)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x2bf)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63b4758ab)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13783e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1656c3298)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1c61ac32863) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x16224447889) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xcf597242))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1c22844f899) (leaf 0x13666527e)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x159eac292)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xfa1742d84d) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x11e23445883) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xde1ac3382f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x14227c4b81f) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x152874)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xee1a433847) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1d239c718c7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1be33c4784f)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x14167b284)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 44 4 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨(up h 45 [46, 47, 61] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(start h 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 51 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 48 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1478de)) (leaf 0x17e2bc558a7)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x5602c))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x2022043c841) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xe21b42682d) (leaf 0x11b806))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x17a2744a88d) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x14f86e)) (leaf 0x1ea2e45a835)) (.fork (leaf 0xda19431825) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ea1d439865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x14b866)) (leaf 0x3603c0600b11582a048030)) (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xba16c0e81b))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1f63746d85b)) (.fork (leaf 0x11518d) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1c631c61883)) (.fork (leaf 0x1021c437851) (leaf 0xc758730c))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023c4748b1)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x185703604)) (leaf 0x1822e45a899)) (.fork (leaf 0xd219c32849) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23a473869)) (.fork (leaf 0x1b22e44c889) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1d62ec568ab) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 87 [85, 83, 95] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(filled h 21 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 88 [86, 84, 96, 72, 120, 24] (by decide))⟩,⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(prev h 60 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (ReplayFast.packedGroup 6 0x9d662088e11a162362139c94904e3083c15b426f8e9a33cc3a5411d823a05aa0abc157188d09b650e88a30e1e1afa135cc4504d232f41d54269875e3112133c17b0c0105160a28c4884cb0d6c1aa816484c7312426684d500de13fc0b44153949e054c52a426198822f8c46b425f8596083c15d425d8fa2212a12dc9a3149d096652b8d1314a9095e5ef8a01149d095656b8ad902cd094e62289c916c22782123cbef1881090e52f8242848b0f9c1f4816482af055c51c824394c605aa120c85519f2213a11fc10f022205a211bc9ff1406059a11ac47b14be29620abcc47146a055c51c423387be0f6c0b2422f87ca0f8c0b2422d876a0eec0b4422ba22244820e5c1cb1e8d08a60e58f448443072c7a1421f83963d020c2c1851cb108760c28e568437061472a4219830a394a10bc1851ca106760ce8e4a841306747244207833a391a102c19d1c89080e0ce8e42834f069c7164201834e38aa0ffc1a71c5107f60d38e2683f3069c71241f5801638720f9c1b11b9507c60d88dc883d306c46e341e5836237120f0c19b1b5106a60d48d9883bf06a46cb41ab8356362a0d9c1ab1b1106466bd81b3032235b20eec1b31ad1025e61b8096808b30dc02241db866e31220eccbdf03af269457641d588b2111a0e9c85519ca214a0e8c7cb10a5073e0348164839b3d6c4d38f5c83973cec0008f3c838f2b6c56e8166837f302c59f41b5836a20ca01ccc43070a00e41c641bd987e20c466f882e835b36846d180958da6025462341a79c4205c4711419d9c7e1f5c72041959c5e324c718418f9cb639740c4c18f0fee30fa0c2ce4d02ea393a0bfce0f1c1a322c6f240f981f237e2005c00b1c1237e40c1800b035e06c4704817f1b76372c6ee800b0362066c704817f1c1637c46f98de51bb237240de8db88307373c6438dd082ff37e46d88c7b1b65002e0df8185036237340d78dbf035a36bc0d48d9f034e060c0c48195033a05fc005911f223a34ba005c00b1a7905fe0bf8d4a833b06746aa4195832a358a0c4c1891ae5060e0c18d82834f069c6c84185836206bc0cd81a9035637846f18dd11b9636ec6de8db31b5636646c581c7032206146b58d6d1ace356c0758d58838f35ec3b48d76837f06c40d7819b1bea37dc6f281b71bba372c6de81bd9b52368463a8da2836f37946e78c811ba106ce0d98d5702da35620d9c1851ab506c66e081731b8506be0cd81ad1b59066e0d781b1033606440c28d7d1afe35dc6b58d6d1ace356c0748d58836306ac6c641af8352366a0d6c1ad0356069c6c741ad835236720d5cd850006361a0d4cd9302de36520d3c183033636020c1c189030635c20c4c195031235820cac19d032a354a0cec19d034e447488d8d2c834f002c69d419d82fe35220cdc183032235ba0c1c1890306357a0c4c195031235420cac1950336446c88c8d2a8337002c69c419582fe351a0c8c183030a35720c1c1890306353a0c4c1890322446488b8d288323002c69b418982fe35120c2c1831a9a06140c49115222634920c4c00b1a6506160bf8d408307060c0c29117222a349a0c2c00b1a69060e6a1817f987634fa005cc371a6100260048cdd001505f60048cdb001505ee0048cd9001505e60048cd7001505de0048ccd0015001e0048cb5001500160028c67000d05d60028c65000d05ce0028c63000d000e0028c61000d00060008c5f000505c60008c5d000505be0008c5b000505b60008c59000505ae61e8c3918a505a661d8c3718a1059e61c8c3d189d059661b8c3b1899058e5bf800a82c32ddc005415f9376001a0aec9b7000d056e4da800682af26cc0034155935e001a0a9c9ad000d05464d58006829b26a4003414992fe000a0a3c97d000504de3f5800682631fa4003412d8fce001a095c7e1000d04a63ef8006824f1f7400341258fb6001a091c7d9000d04863db8002823f1bfc003411d8dfa001a08cc6fb000d045e37b8006822b1bcc00341138de2001a086c6ef000d042e376800682131ae400141078d6e000a081c6b500050406356800681fb1aa400340fb8d46001a07ac6a1000d03ce34f800681e31a7400340ef8d36001a076c665000503ae330800281d3197c00140e7800e197400240e3800e196c00240d9800e196400240d5800e195c00240cf800e195400240cb800e194c00240c18006194400040bf8006193c00040bd8006193400040bb8006192c00040b98006192400040b78006191c00040b58c720022059c637001102c63198008815f18c400440ad8bfe0022052c5fd0011028e2f98008814317c4004409f8afe002204ec57d0011026e245800881271224004408d869e0012043c34b0009020e1a4800481030d1c002407f868a001203dc31d000101e6188800880ef0c34004407582f60012039c179000901c60bb800480df05d4002406b82e60012034c12b0001019e090800080cb02dc0024063816a0012030c0b10009017e057800480a302b4002404d80e60002020c071000100e60338004806f0194002403180c60012015c061000900a60158000804f00a40004025804e0002011c025000100860028023000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x7f41e08f2883fb001c79b41e5844207941e08f2683cb001c79a41df843e077c1e08f2483bf001c79941dd83ba086c0648e37040d07760c78e62836706cc10c820503fa38d20d9c18f1cc106b60f2837f035a077c0d981dd0729114e1648143049d0d464cd835086d321641b4407d82de021403e430588c20c121b7cc3f10ba0dba1a7c16d069d0c860008329092a0c82097c1710326056409742a582de0a92136c16f04d90c0e111830288831d3c6748754887f0adc64f82ba887716a466585a485130a24622443591be3102219c8db188110be46e8c40885b23646204429906630fa202c405188d109e4f08c4482fb05f4316442182e61c0220fca3b188d029e3758c3b014d10760008320883728e4623441793d6311220ac9e31889104e4f28c4488231334624440f82e204ba205c40b188d10262048c46880f05bc03e4385870a310a201c16d0059100626a8c4887ff132c62443fb89a231221fbc4cf18910f462698c4882f305e42c241c3838630fa036c00300d906e60dc8c3e8383070461f43b182e21ee21d4c3a918890e361c68c4287170e2c6214387870e310a1d3c831187d07fe4158c3e83d30ec462241ab874e3112004c0091855060e0b786be819307fc0648e171c1a1e6c70740c987a207a46fc818303d237e41e880c9035637ac6e981e506fe06b40ef81b3072a07746b28c6b1acd060e6f28de9030606aa064cdcf019237421fad00304ea40120ddc1bb187d0fc606d80d702c9095e4d28256812f025404b43ef9d1e218474843ed893a05920e8c85903a10f96120812510ba05aa1cac3951af107a60f48e00866f0cdc87243d3866e438a1e8c1e91c0506b60d68da486ff0dfc6da43cf96b22d1a128c24d192a09421e6d0bf16ca43021e4c14100ea093a1e3cfb1077a3eca1e2cee111da3b8a1e1d00314ca40120fdc86f03f605ac002816887833c841118f1e877f235c62043b3888a31fc22743898712310a1d7c56916e231121d6cc43071a0eae6348388874b09142d643a392aa31021d0c44b19821112029cc4506ae11d4029439b98920ccc2e684cc87333104374826085071fec40081668447259c62041f585a20ada0f8c225044605920f0c6e90f0906de3ea884a8363104c5328c46835f1a5434b81a7875a31120cec8111026059a0cdcc49093214cc266419582da19ba0c2c80d100a059a07cc2831881002e0ca8399030a06740d48e3d034e07c40f0800b033606bc0d88e1d1c1a387c6e781b701f23744707872d1b4503e66d48dbd01f2374470787591b6503e66e58db91b92377c6f880f91c0907860f08dd903ea05fc6f641f183ea05fc0f88df11c0e002c70f4399831e399a0cace7b1cf20e6473481951cd50e660d48e3904120874100c18f1cc906a6100839903d2381c0d481f11be50e6670d81e91c0237e470c8e0f191a38320f4c1a91bde37b40db81ab832237520d4c19103c2376a0c8c1e907320e6c0d481ab072a06421cdc1ad1b4d0e661bf8db6872b35dc34b8d74800f3cb40038f2e87273da40028f6a8723310c7bb83631ef10e3e81e8ac5207d0e0e62490b5061a42da19bd0e1066e437a1c0d10102fa440a0f9d1090012442a0f8c1e11bbe07cc1bf81af1b7507860f88381035a07821c0cdb906ff36c43758db286f3383470787af0f5205aa1bacfab1f7e3f047d88fb31f4a33147cd437382d60dc60b9816886df19e441943698f9621421adc00106ba0d6a1b2cbf9169e2d021adc32906410d4e5a38d1516810d465838af6860b118c22c83050ea10d3e38286750cdd0d36381870502cd0d2e6228b6b04ba0d344d0834a869b0c5c4f0434b84ba059a1a4c9c31392111a080c84f024a04040b54347988e0d1c68d8a3a868f28cc623412590960494427434587aa0f2c0b4434392c21f3c4254339968234045a443378b7e312219ac95b0f09014e622822d02d2014c1354331905a30fa196c46118850c963c48311063f1e540b5431d81ba11d4224431b98860e3401c8c4909aa1334046806f02d10c664d28a58847f08fc0b4803b01ed0c5e4e089c702cd0c566248495099e0c4e27f850102d10c463c4810d0f090c3e15b82c11966249a125c24b18e6093a186c549188504fe6248501027e134a017c02f188509d65378a6b02d5045e2e684048217045c13a810b021a1d2a185cad315a2059a182c6cd188d0c061d58c4485ff3a5475542fd8fde097217dcbdf142a0bce4d182f194b233bc52942ef947a311a176ca5919e2295a08ccc4112c21b8c4518280822f046408b874a85d71f4457642e5a19205e486542e3a12642545838b0902d50a8e4d28bdf054509ce499827285c32ae412c42d98892331c22242d78fea2d1216acfd51fd505de825817720990afe87582be85a7090c52942cf8932168a163cbeb134a2942162ca0f143211120bdc17b21e90afe0bd90f28563258462042a985521e2a156c2b919520ad2154cce10f1904ae61f882d025620aa143cbdf050d0a9e563869504f90a061408c40854b1c0c35f42a384ee293a14fc5c10b4d09fe5f5827e853b2d146918b428537216c42f8c56851f424c2819094851327ac67289e8850f2694527417ba1de05ec87842858faa2bb2141c96105032f8413fc7d511ad09de50b827684fb1e14679878684f7228c44f816683b32b3c0ec42798f9e059a13bca1502cd) (ReplayFast.packedGroup 6 0x116c15f85c28b7f16f4107824a82c710b468283be82c305840b18af488f7226445082c781a60b2c30b843e83bb1ba45608a65058d002e115847b03ba39f42e485bf001507760ee800a8b9307bc73445c7a0b22b5482d422b9c5e051471841ad8b8e06b433d822a8b8f30fc621822b008606b22e2d02f08d640b22e1d0ff03e516fe0d480c88b6f1c6c37181828b6b157429445b187de39aa0cac167030a1c7c34781948b1f163c57a45af88ba1142075c0f301fa1e1a074c0eb01d21e12282c78b01e21e120aac1550a0916b63cb879918ad16ae6228b6b0d2a06140a8404f8f261b743c5402f805e013c20145a58abe14a22cfc1990b3b0bd4156459b861a312214ec547061a30fc141829c8b330cac2c94595988a2dac34a84268b270cfc20e446b8b2611ac6214593954e311a13ec6e904f9164642c87cb1099163e0aa8aec80e701cc0b4458b90b21f240e9458990b205aa0aeca4f02ba296408a816a8b0f2f8c2c2c6e9149d160e84f90a1051e41fc84345818b9205f22bfcee111ea3b8a0d9c3ef1d3106462a185c702f905fe0c8817f036515f67dd857b9f1e3e922bbce8f10ee3a420f7ce8f03de3a422bac24305e209644ce86df02d515ce372816682631f2c57a813110a515be53186df14a915ae83990868ad3080410e4531836e1f5429845659d6e3afa2b0cc410f9210d409688528aaf050c12445558b7a16b229dc2830a75153e77088f91dc515360a183d0824f10bc09383be85d30ba417c850c8a930db41b38164841b082c10681648a8b3a3c4338e908a833d240ed8f4a8a1b13f4286453f94b20454527453b8f760ec229ccbe30dd20e64093842e8a6f1f545b181b70a6303cc429452f9ff64042080c0d5019603d40804341868210720aecc45133229640ae84168a5b140c1218a548a0733c437085028a5711742234527969a2d3c62b452396c606da290d08b213d145e0d881688a2b13141c7817b08b6080415f821c8a1b13ec62a450b85ee3152284c44b1986111a283c7ef0fe6059a209cc450d1a2dac209450582be295a08ec6e914aa054c08e878a89ff2b0427f4503848605ac4cc8a5889ff1ba434a878485770ad464e82ba826f04dc094843489f31e4c36f878a89eb17042d141f58fea203c0fa8c3e89e331043ea86e917d60efa276c93309d903462e88c48819b0334068816489db1fc449344eb900e200c0b34151884e104c0a8810089d3125c24a816489cb20245b58b3e870f0e1c65c838a89c71b343c9875089bb1ffc49343ed89360fb226dcc490286151c199839b199e0ffa26cc92712ae310226ac5bd0426168a256c4ad09560592269cc3f0a8e050c0dc8c9b0375079e0f381eb02d113460488404899f16ec2d644cd8e32060a0edc1db1885132e8379088899341bc8414219a0be40cc10c44c7a0124072241cfdf1ff111fe7ef8ff288f33edc7e643d99f163e820efcf8b1f4d072e0ef81ca87ab3b9c77d4217842e3b421e5cebb1da10e5675d8ed68407080c75543939cde3a1a02cc0591d010e467378e8087070dcc1ca8ee886e7085c1c98ed2842f085c1c88ebc842f080c1c18eac8407063c10b8e96831f01641018e8280b307e40c78e70805b003c006816d00b209940164309958a11fa0fdc3d513e627ec1e5837283ef219c0fb81fa80970c24025438189060f62055c48301550dfe2bb8574834b15dc0d240998bd6026219bc6250ae506460c88478836706446fe81b3070238520fcc19103f20dfc6ff42e585ca0cda1e0c3c1066d11b6172846c898b0f0423644c1a122429225fd08f214912f684890a28973423c85144b7a0ce41f225ad06720f512ce814821e8963400480b44af9ffe405a254d0012029129e7ff9014894b3f547f6449f9f5a3f0a247cfaf1f8512367d78fc4891707347cb40079e0e001a244cf09000d121e76f8ef489033acc763447d9d6a3b22005c00b1d4511ee0058ea088f337f40fc419188f206446eb44799ba637aa0f9d0f903e5087687b81f2841343e487e4201a1ee43f2064c0c91d1507760648e88801703240058e8c8353077473940c988f2080410e8209019206a471d447983ba39da23bc1dd1ce907ce87d81f282f743b40bd4337a1ba0cda236d0db066d0f4e86c83d288b7435c1e942e5a1660b921e0d0b105c908a68578228871f42b41144221a152088210fd03b043d086e81c821a82ef40dc0bb838f208905de0bb9052839b3d5c0e642079eaa081a102cf530409072e7a781ca800f3c6c00341fd9e2e07f20f2cf1503c9077e78881de872b3b3c1c9ceb907233aa41c1ce93042f39fc101c18f1cd907e670981b2831f0e040c78217040638cc70881f8831f063c72f43819bf60dfe6e98de6835b359c0d6422b9aca06b20f9c22b03e60e0488341f383e6443a115c22b06fe0e04882437f83e64432172c2e5218e0e0c85e42e585ca4342114c229218a0e0c85d422985ca433a110c22121860e0c85c422185ca433210fc21f071e412210fc17720ad086e10d838f208d086e0bb9054843308641c79042843305dc82841cd8432086c0e68f6684370e4c7ba421987223e0a103c207043207347b2421987263dca103c3911f0108161028207039a3d8a103c3931ee108161c88f7e8397072c10281cd1ec108161c98f6e83970e447be40078396001c1e08f2a800f001c79c41fd8452))) (q (q (ReplayFast.packedGroup 6 0x297c17641258d2a256c09245b99f6227ec7d944ff92c213fa0bec5b902f91ad634984268d6725843ea88e28d63427483584c887e7424c84a8b0907e51abe346885d109d1ab6312852c8c1f183c623469990b2311c42e86990b111aae002816a81ef022c07b46a98486199c37082588d4f1b943c2460f8c1e055a352c68f0cbd1a8e00b801104891a8640787f50bf20b2461f469f8446255412f419b988631240cd814107550c361868c488d3b196466f84e28a833c3416f8f0a81931504064869b1d0903260648e9c8d373a3c7488ca51cf90fce84983f3212914ae1ee852a8d331b340ab468798822f8c3748592883b267c348816686770cec20e422f845e13d2342c7190e3a059a341c6c703051a065278d1914a119fe5a48cff167d07c60f88649081d19f61118695109d19de20d846388c6310a330c3570cc119ce5f380088ce3061442544dd981a255c38384dc833b30340ce89570e0e249a337ca1504b519b655c866b958a1122334c7d516c62bb2333c24302d6267452c434f81760d3a332c45f18a9198e16580d3056d198622c844e8cbf25840db46598d9a1e4c3a9461d958209f21a7c283069d17fe77082931dc51026623840918ee102a2fdc9cb139a09ea2fcc2b719060af2243c4871db23b2a2f8c2cb096f083c160412f827604ba25acdf90bae05fa10fc21f096d081610f84b483cb0794102454181923a7a25bc5f9096d081e2fc907882ef05dc8049022839b081c2a081cd1f3116661038f948a87081c7c9417782ee17ea10dd02704350f6e06f8658836b19ec0da42df85be252461f43af84d60eba14ec53305390d9e1b383db0b31134662385cd09a114e606785f0895714e462041f5901207d2233c88d0d921332193c4ab064d0fe6347861c87e714442ff419188ce06421c3c387188506ce0d9839384560e4a136c6c70dce09b2030c54300c22b141fc83f315822ae46228c89089a0d5c6214635988614f431a454380c20fe41f9854282c7058c6204563939a272c0b3454395722b046228ac5089e0d5c621453d8a8614f462a40fb81f605aa2a9c5530ac6077232ec0e1088d195e38a84ed92aa2274276406180c23102323d025043511de56a8acf0b45106650186e504b1101e0cb83fd80b6100a0eec2cd05863152030c3fd08320fcc030820f0dd2191a030c3f300c2019420c83fd07f207741078363080e185c22380e108ee28042d186491891191e4fe865b0c8d11de374825883bb083c62081dd07e60184032841907fa0fe423b840718821ba432d8657189107760ee8c448cb728045f18a548cb303840b246578c2e14242d180e10c91195633d83848ca7163c0b546518ba20e322d5cc450b561652327c6170b4d16ae4cf85aa88ef1c2423b464d90ba2142325c99d0a6e05aa23bca9d13fa2a5460586211882083c23b46498942128c0b2464788ee185a322c47508a111de2d382470dd22952203c0df080d080e23b84b483df063c10182ff03de39f2318c6310786311a321ca9d188d0146028805f04991906806863f8bf640840bb463d8cf60e2231dc75119be1d4a2c4c85d0b1118e63ff89330c66249a31bc957124d18d662189cf13860e342e88c448c67226c44c81668c63400c20c9004898f3ec46628fb28433131c10c462f957618b654e8a9484a731144d28252838730fc0e18c6d0381075e5b081d68c57061c0c5816486c70d8c62140638492018c1274629a13e0e3a1bac3750b95189e0f581c48c4b21643e488528b2731042828127023909fe13f8c4084c3310437388a304c10f8e5068a1102cd0c9e1f1832706aa164a311cef11d963b5230fc2bd18fa0ad230ec7f3069d099e53282668bff143c0b48b070bfd18462fc90768c1f1b340b5460d956a293a305cbe317650eae6218c490a660d6411683ab063518264ab83be8c0f2bdc67c8af08c0b000c0b443af860209a41d789a715d9180609d82488bff000c0b545fd98863124199831a85b70b6c12445c78276104218ccab5063117167cd8fbd1f0e0f6228ac45d07c2142218fc793063d053e62183330a660e12035c24900d60932099c133029e103a167c5bb059d12ce19783fe891730fc0a1823d806a062c0dd4239847a08e420843cd879a14521e0c3cd078111de2e284b28433171c2e2821884430f3411041778b8a05da115c22b08ed072e2a081ca840b150410242078a82081a10bc541091506a611581a8819308ac06441ad845606b410b4373845606b41b94059835a08ac02c4383835a08ac1c18efa840708ac0d68202831f08ac0d6818e83f308ac0d681f882ff08ac0d6817e8903002c240447d801611f2262c3cd09890b961e682e488db0f342364229879a08a21c7c3cd071d12de2e384b6896b171c25a421b8b8a086a10fc5c52056087a2fdc5c720c517e62e39064806f06ec01b81c08bef064c0cb81648beb31240b48313065e0fda2f9c19f034205922f8c0d50d120c922f7c95b1012249a269cc3f007e0b6c26945eb988600cc1c345e9988a1a545b784268bcf3b8414b8ee28bc71884606843e8bc30d741b081648bbf1b8452945dd98822f843ea843489cb303427245db9c1e1e6c70645d79b9e1c2c6e845d5835a08ac0c783ef05fd17461db83b918a9173e55a8a948b973e746228fbf1f820f1c7d28f851f1d17267dd8fbd078e3e141ec45c382f6) (ReplayFast.packedGroup 6 0x514046836f02d503c60158bdf14022b3c0af8717187e1fd428c851318162ae454a856f164616241d38c49028a1bda072cc45158215bc62289a51582199c33c87950d16110420a89fb075902be60589c30b9d00ae38b8c3f005624cc77b8e6903520324394893d1d6e3b0c1db851f05be102c25a81b30e4e37e410786651bca176c23c8ec1052e3c0c0fe80f11f0e150c28e846b0a2600e41c68c4308fa121c00381cd072a146c15e82230a3213d47ec827301c2406486a8fef0e7e02bc1e18e7d048a0fbc1b981711dda039477f85b5078e0ed41cf81e520fe123c39e8f9d08263e3c16a83d50e560dd425381cb1fc61c841ec8ff71fce0f848068ffb08fe18fc808821920ea191c3119087043e081c84584c1214208a2078c51f0e2e30fc0158933041e199416f8cdf0cb2146c15e822316c61cfc3fa80f107d607446208beb0dd214dc32582d281e3146c28c820f0b4616f462440e58622041c36382a4815f11ac01c838d070a30fc32a85a10e5a02bc0114093933a0bc2025cc3f0fea106c0ab8a5d14c219e4198874d0eae2d345a787ab01e2315c111895d0c3d008e235874b0e02113c072802301260c24022804b090902764cf82888057083c62081ff17d6146c28c8717187e144c28e851f16c600ac62085670a063112015c7f50faa31242de85a90b46104420080af07d20f9c0a2813b02820274050816506de179401585ed16360dfc2c7808d0ae205ac0b986cd063611ac0cd438194c6177a0ffc51b0a32144c0de41fb91361a0a0decc490b7a1aec2d4419b988631242de84110282066c116863d0e9902363e58b0909e100ae621809d187e07fc0de86550cf6216422a84230712100c046839d005631142b881fb0af20e041eb43b7841e0eda212c65508510ede3a98c41153a1464289851d0a3e146c5b18c490b7a16a42d18401015e027405084d708b6310c21e8425056e0e341db81dc88b731144d2845a8ea731046088717187e1d4c54e89fd15722a523a9cc11139a272c4aa8638866330fc42e8679066116c673e85b08e9f084444e82c9056d15f623884550891104e7ce8c4518863e1c1e3857c8203040420942b185621a5430e474b88d62a742234747953a1d323a2c9a50df51a0e37386828e2f1c5c62445b180b216c23a1c9fd0a591d062358a9d08910c461888c448e7f159c37acc450a063102152c6e514060a922b4c2e507a615a22d8c2ff0b6207ba2e4cf9d188a3e447d285c880132b0c004467193fa1bd2090cc45020e0484338473d9dc20a4c7714739863e14e4344873599de1e3a399c5630e5f2ae454a4107988a2b0434a8785020e0c4618b831081fb2fac0eb40f181e203f442744f587ba13d2317c1430bad16ae60589c30c5d0c46622869515820c442d546fd8dfa1d42396c6d7089d1bc657f8b0518ad1aee26b84008d6b27cc0b5446d988a2d8c4d28ac108d9140e4d286f088db311435d8beb0cd22ccc35a830a88b731144e189fd156a2fac54a8427082e293c59880f50a061f340eb4229845211b422d856982f60afc2b446f195821ac63748beb0d01188e83f90870d61181e22d82be8baf034420845d58de2181a0f7c6f10bae07ba23cc6f10bae17521e6c62307990f861f08478894b0f8425242d587c20b520d6c5d70de206b21b9c5d70de20dca02cc5d700b10e0e2eb86f1070505fe2eb817e85ff1bc417f44818de21202005c6f100163acc764417b8c4605ea15fc623057d1cae1f08fd08e531bc475847278de23aba390c3e11fa51b4662186d107191bd64e186f48e3f31145608691084d1c6e185858e8e2f146428986f88e232fb43404701888e321422746d188d61b42222c47501ba111237fc5410ca11bf62358384827304e420746fb97d619a237cc1430def16f420845959582165237aca9d18221c542e745c38c4611b42e1438b987e00fc37a4323988605a4116832307151bd661f81390377151c0dd46f39f36131c7ce4623a1ce2fb487443e19f8e0f847e38a051f910f8662383e11f9111f63788eb108f90a5e76d862285270a5c14981688de33a941088ea68ddf16ec1ee85a28ddb034c2308446859f184c1ee82ce8db72b141d946c58d8a168236cc401192a0fea36bc39707191b56308908a8da70f540e540438cf6010c61f46d180861d32303c5d707de30fc2ed81ee8a9b12642de854c82bf2674303815f05e11b3e0c9819704891b2e23a80c7089107e61f58444831f175c6fc85db031d056e2eb81f8829b05340ad86068d93150c7d4454d989214d42a646c599a6169a146c22d051a17420fcc5db03f11b0e5a38d1716890a2662281fb0511199630b866289e32bcc6898af488af11bc22b8448806331044b084f0805700c401583888c771d4c3a8863b00860b7c0dd454188aa19921a2cfb1068a3eca259c1e51dd63bfa205c20f0c2e17e2038cc3f059231240a18453006e07040318071062612cc0b44065880a019420541e58a8207920e5c541039507f62a081fc8913150424440078a82001a317c7090c5d0ef61de838c8d83310c1ee84590691015e06d805708051afe06e870b09fd182e507860a84af1ba4560825686eb3eac1ba46bd82860b241068089049119c606080bd0d2a19c2346cc49028214041e845659dde188c1e285648c9b1a3432646bb97d61b9c34046b99d1e21f474846b79332)) (q (ReplayFast.packedGroup 6 0x180c22f810285133a6439341f783ee3a4212bcfbb0e55079677581e484770e4417f4213842608540b241e59f4a3bfc0f28f8e844f089c11d85a6847b0bfc760422985fe0f2a10fc22103ff0f4c15f41e39f761cac7f141d98b921caa0dec689109906ce29880e4835b30fc1648181038506a6324819b987e0b2424541238c224354091417d847a30fa0afceff03c905366f28df90bb606b2091d08b213e0e3c2e14121988604842a085808243310c1ab86fe8213269c134410385ba05f2080c3db058103e6209872a81db31242de81430a8e192420840e58262194a068cc490a8e012a059c4b90c2214841e640af81ba1672050c2c9081500b6019802c813f00cc201409b989216f42e340998dca119a04bc3c71f09023662283110d2a2b04353404b8df23122024c3d907c1011e06582430dbe0b82022cc4308c20e1201cc62f189100ae18b871e8047008c38380230e16147c28d802b041e0adc15680b30a32147401c8c41008a0fac4fe81f90b4611c423a85b308da15440ee40458a3600ac10785190a2606f428f851b00461c2c15682230e2e30fc01c859f0fea2d8c0158c410c4a083c15b85190a2614740db8beb0faa14c4076885304861aa442d8ac50e82011c3878a8715062adc556830b16962bd40228526808f112416c804901a216a4023830b0212040c13f404784462d8c0db86970faa2fac28c85130a3a03f41d78c450136011c2a940498cee1a64363871a808f02840904045960a048201cc51b0056083c28c803907d6168c2de8c488073008c015820f0a3e146c38582ad0e2e30fc28c803901a216a412380470aba31141588c408073146c28c802b041e144c0de851b0a3200ac107802309ea1c14381851f0e160ab438b8c3f04e6144c28e87f50616088c5b181e3011a01143a08039158a311434a834a808b31242de85a90822091c0a2815f0089011e382870304462d8c18580470fea057c0838a630ade0bc43b789a305fa0d32023c5670de901161b7860e807311ac36b87408057008c383820f0a3e146c011870b055a088c38b802b0abe157428c85130a3a2d8c15b82cd188200e45008c3f0fea088c622858b17c6312409082e9008a270c55a81010a5901162be8c42807300ac2ae8c450d2a1872015c02b0ace311412b8c408057146c28f871700462d8c61f8acf0fea1c2c38187070e0a03e415a822314022f7c0af81070ade298c3b782fb05fa059a011c02b159e0114107802305be01142ae814d0a3e146c2fc80ae804714742898717187e012c23586550a3e2a740a6851b0cc611042af855d188a1a542ad8039071a0e145b180231582048c18f89f313321052022c0450ace31142818c40808b012c0a68717187e039449e874905be144c28e846b071a027c54e8c4300720e1432a802b0a3e146c5b187f501f20af415b82230166037c0708045008e012419b80990ae21cb41da8c3f14322f7c0af810702e605a41ee858d012e01aa072c02b1402066c28e85130e2e30fc0158b6301c9066e0258a9d0a261474235838d0e2e30fc32a802b0a32146c5b1872d072e28643a080d308822f7c046815f063d03966228bdf03b22694072812915ed053638b8c3f005630342768c40821b04ec20740f9842203e462086dd0219049633c8795088104365f089610faa163c08340f1913a1372025c04b042200c2025c02b14021c5c61f85190a26147428f851b16c6012c16f893319be1cfc15e85f904461fd405785b5159e2f7c0af81070cc61962057cc4509fe3102025cb630a26146438b80af00562b3c0468bdf035230fc3fa80f114021474090804b01a2175c0a2836f024a26941a8810c824b1c5c61f87f50a26146401580f1035202bc02585d7028a0dbc5b18c4902820344567808d17be2804622815f033605ac0b983aa80972d8c28d851f0a261c5c0158519159e02345ef8c3f0fea28042c683dd0822012c0a286cd06de05ac121814d05dd02360468120815f1c5c61f87f501e200ac50085190a26147428f851b0aba15442ad8c45015e312409084fd024a06cc2eb813b188608a20d9c0f10e2e00ac61f87f50a32144c0d9836f028a10442c641b3835203c438b802b024631240ff813b192a2d8c28d851f0a2614640d982430242135c5008c3f0fea0f741d2804b0c1e0bbc0b686c7130e071c0b3821f188108a63518b8d17120fc4187857d03b9087e44f87cf076107fe2898519005610442c641b3828a10442c6412589fe3102091cc3f0fea144c28e851f0a362d8c2ae8c45187e216409286950cfa0ab44288423024610920d4c717187e00ac50085190a26147428f851b16c616942b38c4517be07643e580e4821b310c121816b14a605cc08683050635066e0af869d02d5048636c8c4881e31c5c61f873f0fea00ac500851d0a3e146c5b180f105be24cc15e85f90446066c28d851f05be30fc49985f9057a088c5008b630aba31140908ac10d0d066e5678bdf02be041c27c81570d3903c638b8c3f0056280428c85130a3a146c5b180f1188a066c62485bd0d7615520cdc1d917be1f2c0724157958a2ae41d9410783a205ac34483e481e300ac28f851b0a32147428985b517be2b3c38b8c3f0e7e1fd45008b6302be03c40838c3f0fea2d8c4ad81d1063e31242de8411028a0dbc0b58c43060a1cb2083c66309c631242de84110802) (ReplayFast.packedGroup 6 0x906344885d048114565008515188d14c65f58c4084b71ba45f5825a858f083c1634527913a18da290c7f5159e2d8c5a343f5958a1ac216bc547061a0b5c61f407b87ea000c03d42b98446255415c42ed848626644fe82ec83e30d7c0f8451f86be1bb228dcb6303a1146618683fd0a663122289cacf09ff2d8459f425386ae094a074c6e901d110863708a6317c62804210865a882310442d344b7859212da26ecbeb1881053e621835f029d11e63aa83358086310a017c02f02c908ee0ad823a83df11e40f78c3e823f31243468cb90669045608f8115085913562a78c4088a716f4107845289171c2455c82a8834706240d1433193fa0cc20cec89d033902f605e8512805702dc015433589ba312209ac00f02690c861aa832083f7287427f41cf91f2122a0e0ca0303f50266501809880f70cd4801403787a200dc0e0402980f600a40e7442b9892050c2154443988600f428c442b8a8e0e6a1adcc41151610ac28d8c43150a10f42218c4906b60f6c0b884d509fe158a1adc35b134e14765f585848a37037c0708649189114661dd8386847716c411d4517845a07a6622826918e207a2215c095087a10ac28b820f01be038421e84430a3a1b1c28c89c3188a146c624451d8716312228bcc490a2e310a28dc43d06c6158c621817107b60ca4190834117be0baa28cc0df01c219246244517988e0ccc08b4335a00a18c428b40738d1e1c7419a4037806e01ca268cc4706661342289c7c50a7500ae6228b610055142e62385c107ba1012282cacf0a090ff61fe8b4286430cfc190450598162d844e1867e847739f461f8e6907de08ea280c6191816168a175cad316c60baa27fc8a30b6d098e6248169065e098a176cab505d9096e55c825a87130eb41c4431b80ca0c6a0b1cc4112ae058a1fecd1f168109960b282650bee0ff227acebf18823b6c2b244f186661032276c5bd0926168a275cc4112ae12aa0e5cecd03950e7e1cf909285b7021416d434b95720d2a0a7cc4308b2053a029c9a50e21007600c801b003a014a271cac508ea13e226bc36b09ad13760a0850107ed0b6e0a182da89b327f439744d7989212642b38613033214a42998c4280ff0c0403f81aa898f2ae425a44c185aa129a145c3b507760a2a25ac50502390336066844685230b9c285428b85220a2a1c0cbeb0701024e121809302d512966208633073907c60cc861b0a51052e2bb86b90ccd04d609a814b03e10a563eb839c85230a541488168886710b42198d09188101f610a807c892f1ba4121899d17d6296a0f0c95703c1031630a80c503320bd42f844959dd607f2245c8f50d560a4a1a8c3511891122657b8cfb15e50ebe6208beb075d12161ed83a087e32e845cd8b3e87af3efc1eb414d9bca37e40a685db078b1b4c1e283f088db30fc29a8c3f059211b223ecc410faa14c409bc3bf026e10d2238c47503f10a066208be10faa0a042ee8531026f044c09b446d82860702233c54f03ef179c0fb445f88c21c02214c5bd041e168a1a7c99f069d0d2e3748a54856331147ce83c7056107ce2c1834a826f2bd42c7813702d505ee0bd81f286871a54560842909fe0d0c342445b988a269456085e88853256c40184eb0d0a1a9a1c6c0cf0719086e806821a818f031c32242e9831a082a0dbc955100e1a3c0db424797be091c14f411b9d96310475b8e7d1cd637940ad839105d20f2c08d442589d6059c3498955036d08763ea858e8403080410e44239f0a0122210cd0f0701105627a8cd5053d104e2f081d4882333542d143e586ae191208dc6d30afe179c1f28e0f1c1a0de408d80050e79103e0bf839088173efc1e9429f87ba0a7a126c5c101220932201c69512c218721fdcffd20210fc675b8ecb03950a362e985b308750a2e146828b0ba107ee38681fa87cb39ac61f86d30396153c0fbc1f71d1d0f8660585fb0c150f66344884e83e3005c00981f0842f005400686bc81e324cc078420b841e1992097c497041604ba0e6c4890399001e00381cc8413122410b417b82f60822100c17b04010f5e39084a487ab1c847f443d38e423f9a064c0c90e5107f678281fc879b3a6c39341958ac606521dbc21109b10ec640983b08767281c2d5434f8b2a3112081c0b7069d030e2a58102805b030c01641b58a9a31220a2c14503690d9e24a836687631a4c4aa852285df0bbc624427f9882226c373895504fd0ebe3e9839c875708540428248874f0f7422e8508873f1bc484a439d98821ba430443838b7a168a07ec7d301f9072e1c181ca872f30444e18b3e87131b441c4430587ba0c121c6c0d50e7107561ee81d4871716f41bfc6490b4500ae62289a500550dd636f8420864b0c7c39a832486e342541718adf07010dbe2de855686a3192402542ff85fe0e5218ec3570639011e06c8046869b0f74330434ba1360cde1c782210ad10c3e6228317061d0cc654e87090e650c465f589a315a219a2187cc45134a1652184cc4117d61ba44b087d502c50b4661f82d1030e0e2a182c45908990bf6849909505c61444287837085f718ac15b42f18c921bba177c3fb19a60ffa174cde51cd6175417f42dd9f0e310c6228f9d078e0122169cfb11f6616e435a42bf86ae311207dc74d01f61d4215ec72b098e1712158cfa504ad06ee61f803f03750a9661f854702f90a5e78181fc8207)))) (q (q (q (ReplayFast.packedGroup 6 0x14e560805285a7083c27641f18a6607c2022c3cb079a0f5201fc35d007e151c1948044805f152401740cf9dc612c477040cb8196033c16940198032006c1a243079f0e0e8a0e5ce69039502ae055830687a7191c059d0d50165075e6088330825326945b08af70252075a1c3cc4306ae0eec1c340f388ea03ca1e2c6eb00a50e8e7c783a2842b312410a838285ff312424c8c430a660d7c1e2423d847a0bfa1d1c3a307a5010e01f80430919101662383330b76101219ec33d1ded131e55a84c68a2f1734278451396c6157428943e587ba11641f2412b962604aa28ac5d90ba6315212bc257188510f621e90188a27202459f448f8d2e123a27fc583066d13be5608586878b310c6248c470b7611641e2430f9342285415acac10a3903061118957056902fe05f80c1061d03d607a8c44809714d4025428597c20a12275cc0716be19ca19dc16504660cea274c35f08bd0b4e1698c43078e31121a2c3451885139e6218169045a0e1a1bac15b06ea39aa1c3c461070d0e6e624816509d204ec1cd441f9cfa107a1e9c40b07a60f363798fa48753069c66183a8860b310c1da830485131c1c34e426f86ae310a131c33504dd056e0ad8289079a1a6c1c8413f827e098a07acab501e90e1e01d838689a3251c49d8c56899b0bfc0af822880b337e42ed8058891f0174425448189ee06aa114cecb045111366208955077d0f461e88cb907ed05fe0bf8289079a1a6c207441f875a3a141e683751cd6103a003c481000d0f4e7e083d287ab3f041ea43cb9f7e0f521d1c5991f550e562a1841e83fb3bb40fe415f9dda057a064c0c91d85002e064800a83df07bc1ca439383de0f2a176c1ef1d81056e0ad83928457056c115417f82fe0e4a112cc0f0cad04061128100818f0d5c063415982b20e8a073c0e705d910ee507851485af14cc16b40bd818202f20ccc011033104d6371889b099900266048008802f003c00b402b817200aa081c1930269001e243848f000d015e4e38102806700cc0cb836100ad0eb60bf822a82071a4408143738dd22fac3594305865e0eb2138cc4707ba11a212ec2c904e1072e1b981ca81e70d5c18240e584ba1f4442980f301c9057628d824281eb03d40ae442796de1abc0e8816a878b31246218c4706660f7418d409b8946026a0e5c3c50395084e22685970891036606c80cb0d51005600a800d04260b6a1e7cb4d079d01d603a824a884b2dbc21242f393fe0bca15ec6e91572293a158c20f087503d607a842684af0ac415e8256898f270c50983dd0c862a52063c461018d11a6623846909a10e6662089610f9e0e621acc165006a0992080c0150026185c0804199989200540cc4215989208541098199865203b208bcc470112045a09cc359033204e2075c0eb0d12215a25dc6af19ee1932258c8f51881106e1f58a010b450d1e2738346812f3e74622841f093e025c2a14417865e05a21a3c4ef0355076e34a8416821f11841ab86ca80730d1c20d81db007103de08780f686eb39f41f78374891f13d414b448d8e2a1d1a17dc2c905f511e62358508847708ec1e54463925a24dc62b43a38fae0e8c425444f934a183221bc5a315aa126427f44358b7a124c2d4441f891a123c3798fa88723056c1c8441795821e421cec1db083d0db61b68c44872f27f4316419d982206721bace850511033662185e108c20332155c3dd0c9d06561ab8c4282c72bc468f8aee81d30d640b140bb817625840ca8ab901d1088655a852c83ff3e742cc8fa9091a172c16a83d31ff612c410184b92022191c308908b213e0e3c172820103fe088484d908720e618fc80682ab1fed0cf60008c4881eb03d420b432592ae1ba426342b38dd22ae40a941279882255c3748126827b08b419e81a68043255c31c401f8042007c61f813d03ce06b204cc6cd013107ae0d681eb187d0abe3cc8ab30f150aae7c782aa80132f944af8b5f00110aae1588fe28003000425084a307b50a8684983f30976018a14acb61072d093e62283570a2d06a661f854719a6085c0d441bb987e050c0dd419d90122d8c59f4001988600041ab819d188600041b18c4506be30344048512833b000415982ab086e0e0a0b1c5330b6900060008c4705660aac377880900021c946218c0d02c6311c499842b187d058e2938c40827314cc2b3852881df11e437e40238a66008c29440998f26298c1ba400181de058c62082b3055616f42a68c41110624c407082b3055e0aac04c839d0fae04e41ed8245000206742d140ef81c20acc0b182af055616f40778c0d12420e0c2d4824517da0a52077c2ab054216f40b18143049202542298c4112ae037407082b301a60abc39280ef0e4a10d2077c6e90a9615340778c410a96038a077c0ef0fae04e412285a3113a13ac2c9831f158a113c231824e81df31043748957073a10b448588f911ea05ac192831f01dd0a5614a813881df03bc220454d97da2f8c2d440e381c603540738beb0125152e5008a050705093e12785471885093e31d8c4282c731042de86e912b60a8439282ab055e0acc0698c3f1266049407880e1070616a41f5824517da043409d87d702c610b412788f911ea024a21ac9fd0869150601e8626806f018c01b4435953a2ae41ad8a94802f04ec00b82130b7a018a089c43502260efa29dcbed17be1b12267c3dd099d) (ReplayFast.packedGroup 6 0x2d8c3ea848f008e03cc21a40479882311c02380e48253310462389550e0e0e34374895510122d8c3ea8beb036e214c21684a5025a090c17940f389e61202072c0f508ea310c1ab8ecb1882311c0e08fd91bca08ac75b80c906ea13d40058f87041225544048003214e31245b187d517d6148c29b848f02520cf410781f901e60e5416a80e5007a10d431284f309ee1aa44ef81aa825331044aa8b63101203d43ea848f0a6e148c5f5847518860d5c62381c11fb237941158eb701920dd427a800b1f0e082462480030b7a429c14b839505aa0394249820f086a152c27084f309ee07bc0d5814313be1ab461f40f39d6e37941ba8ebf1daa08ac06484f5092a033c2a7809281cb25545b188090faa123c29b901908ea310c1e183c71f0e31242de906b20fe07dc7ce86c908163fbc07983cc80132d8c4aa88090faa214c5f583110dd21a943838009055e18cc18583730366058447888f708c6315c5ff85ee808f27f45f58b630382255440486a503ae011c18580e481e70d5c3ea82e305fa0eec13489a70df62b5411940b38262039411b809280f30d5c0f981d480733fdc0594003988203cc03886e912c206145f18c4901ea310c2de84930006302c5078ab90e1201e4623833308b2164c5d185fb06720f741ab82e4800706146248493041e16f407a8c4306ae061c6f2822b1d6e03241ba84f51d7e3b2c76a80f3047607f462084031f3a3e1c3648e7d00b203d40c2803d07de03c477b84cd1f1e03e402287f51892406400581cd012e310c1e383d712c22f8c853906b140204a4500803d0fea312462183570926083c16482d30a8e06841b7800308860254235815d007104a6734814d05ba3f940948fd90a6e146c2ba8ac50699061e62381d506660c9c26783db027613841fb4079981609b41984071913e0e6201ecc4306ae3124249820f0b7a30fc0a182c908a6151c06181a103de0a94038803d088613ec0c381b908aa0e9403c851481e703d462180f3188e048e06e83e481e703cc6208123141e2f8c17d41a19892124c10785bd02860b241554123988603cc0c28c490926310410785bd187e06a40a182c90a8e311c03180710246203c0d0801c81e73124620818501ea11d406e85bd17c6310c07983570742311c16286a307d20bec6248c3f02860b242a381c88343302c5b589c3034206fa0c2cc4106222d8c018811904f6061435242ff804a0e6a17dc9610fea2d8c120865f0a361e04354423b9bca08ea150c2e305420b7c09241a9987e06a462440599bca0162178ca9d0e12258434e810685a731242e684da823741ac6248c471fb20c1c7f1833b1fee080c1a2864702f61b5432084bf2006401431882ed14ee0f4c10040619cd630fc7658c4102360182155c06302450136624820f03320b2417d804d06dd03d66228c410a0603d210ac6bf1892083c0cc80a105f6062c1f4821505a62b543a2428f86e20f3211dcdf90bb608ea119cbeb0702106c1088112840f102c1e641f78e8a0ec4185416b897605aa0e4c62b02f904a630b812880c30aac03041c796de16420d0c9c3034104a61478483068a191c7f783c3067611fc320821920e6080c09441a1956a09b40e481c682fb05f41068070833f41fc8358c491fde0f0c19d82068337312461f819b0855018673e81f6804711641af861b1892173429984910666008c2fe81a1033e018404782330819076e383895b0dbe1e4c0ed41f7829a07dc36942ab89aa1b4a117c3790725081e23f82030c82086425f90730c4613fa0f9c0df01c20bc207ac0f5188a1afc6204129840e132c1e881f281eb185c62182ff1892311407a8809041e04a207acc4718860bfc62286c1189208bc10780f507d906a60d4842a8253311c36085cd07da304409440f5987e1fd46228b6b01ea3122094c3dd086d03d61078c470b9a311415583dd0dde10545f6843715aa2a3409489a501e90fb6623833303aa11641ee836107be0dfa17fc2ff0c2d066e61f85330b9a066c10b83ec85ff31146248c471886173417f842b09b62b543a28c4085ff311417f8c43187e141462381d506c6116a1efcc4707be045a264c61705a5119e7658ed5188212cc23384cc845f083c2e6825d042e062c0c38649045d0dd61158374898f0b442f041c98e260e5a0bcc1c902f10d4e62383530b760b921aec6d5214e0d7224bcab913fa125a262c965157a13aa25ed0a7071d096e506825a86ff16ec1bf44af8b761284280448d934e0af218dc9fd01e902ce10d80b285cb166c18d417ba0d60b9209fc5bb09e1048e6248547027d01ee7f1812321264254288833b04063fdc1a286470daa12fc09182ed212a05ec584818300f6123215ac9a505690f4e0c183f30c51048e19d8ff704060d1425c864702450b9683982e4879b129c297820307a50d76176909f06ba0802151cac10ae60a8a1aec38f03050b968358c4906ba160c1c7818304020b9425f83cd051e41fa246c641071e41cc2c14487933e161a0bbd00d02ed0f56264909c840f081c25e43d1840e42321e6c61109790d76308908c868b3ff4809433b9ff612ba005c00b090d0bb686a84c48307435430340bb812a060a05cc715098d012e0258c48816f02dc05c80ba81d31244074409b813631220f7c3d11891039e17681ee81ab035407342ed82b60bb2194c5e1067507c6248855f03e1)) (q (ReplayFast.packedGroup 6 0x39a401c901900f20d5c7f783c3009637e40438eca8097012c0574039988a310c77b80031892013485380cb009218646038a89151a00e47f780cb0786311462183c71f3a37941158eb701923bdc734815b000e127c27a82971f0e1b241eb84a7151a2a2461f8709153a1a7475f800318920134853820f009218642de85db20fe41ac09181f30dde091c6fc818f087e03640a582df099a049407c80930796033c297820509720bb41008183071e427c36a821b1fee3f9416e86d307263b2a01ccfd9004741ac7f783c3188a310c1e38f9d1bca08ac75b80c91cd2056c003849f09ea0a5c7c386c907ae129c205852f040a30fc3848a9d0d3a3afc83f800318823b2c5f586b106963b540a589a714ba036c01180f91fc600e206dceb71bca056c75f8c45096613342f385ff031e11d412740d98e122a7434e82a0819731240018c451886012462381a9188e1864107807906660d5c22c83dd07be29fc0f98405095e0e2c2fb8095080e09cc1314049973a00c200cc019016e07fa00cd06b1fde129c101907f0a5e191c36a84bf1f3a311462480d70da63f8c7fb8641033e41cc02490870b063ec40658019066d035e0af80f8816f179c26a83f2814306041648c490286151c2a0807a810f3f647ce8f871bca08ac00580c902fe13d4104849f05aa41fc8358297010e1b248498206810f3f647ce8f871bca08ac00580c902fe13d4104849f05aa41fc83582970d92102c1e69095160e021c06b4099866a0992026c6150099021e0bf8ebf1bca3b54259815f019e08ba03dc2c91892050c2de820f0c9203b4031805980b2105a038c26d159e2f842fd8a8515220f842b18a5502a603645148061817a03ea02ccc4902820f240f7404d893204e2025c6cf0889000e0018616807b31242a385bd0666085c1a8402385c6049449d8947073d002e064800a801341fc8358c49060e01ea001c0f50006002401e8c4918860ccc011804b008b11641ef403d8012000c624806101ea000c0048c49008a126c24e83db00b2310401e822515aa1f545f08a0f009a000c2928044809b2d8c1568285043a088c4d1807104c20adc02682df050206cc13d86e1022a19d412c8a790215018610782ce807b31240018045093612741ed8ad518821f545f08c3f031a0b243a78b6308da0ae401e813680b30dac02c806080e331043ea826117c20844106811302da162412a8853050a268c2834045988203d4001836b189200242e68c430a66066c22c85fd02e6046402240619882258408c8be105b22b1413e80710dd21a3c337816680b3037423a82d8809731241b38c43029e03a429982fe801331240018c47006e1264107854b0a6231045b187f512c21f5429b800901c61894354810710a62a8c5528ac3013223dc14d40379892126461f804b036a021c29a81430b7a083c0c682c9006d013e2718740809b141c59689a3050901164b087d517c22d8c3fa86a504aa06ca00cd07f20d6312484d83d505fa086400c83bb084611fa01ec86f037900263fa896116c6038c32f81070d3a1dbc2b740038006083c02784151892000c0278fef01ea310c1e38de504563adc064837500123bdc00384f5052e3e1c1ca8c410142100c7ce86c907ae3afc7658ed50476057c7c780f9008a0cec10784ed0bb637e4853906b1cfa311c7ec83c31fc614bc01e8ff7040a0fbc10d817b0c8205dc21e847f009a072c16e404f9882028437489611886000c1078c4901ea1f545f58059035201e43fa80b70e122ae4245851b009e0c7c32582eb02c60f8c0aa4059a0fe03d462183c71bca08ac75b80c906ea002477b800709ea0a5c7c38395188202842018f9d0d920f5c37489611cfa016400190a720d63afc6238fd90786102c25480610e122ae4245838d009e0b8c0848545099a03e47f183fb040a12e4176820103060e3c84f86d504363fbc7fb4061a0fe03d462183c71bca08ac75b80c906ea002477b800709ea0a5c7c38395188202842018f9d0d920f5c73e80590006429c75f901900c20fbc26680f280c341ac07a8c43078e37941158eb701920dd40048ef7000e13d414b8f87072a310405084031f3a1b241eb8fd90816311c1e184a9040639f402c8df90006429c75f8c3f08ce3b2c7c7823b00c2036a084c497063d03ce7f780d781f2046a050cc4301ea048c6248003041e028462385bd1882124c2a6843501ae27f462184e103de050c17d8c3e81cb1df421340a1801203943fa880f014230fa072c00901ea31045b18c4701ae310c00180e501ba11d41ab87d516c6083c62485bd042a0aec0618453009a088c17c828b08ee123c08486fa81cb30fc0728961188103963128537092e0bc206dcc4707863f647c381df04ae3f8c1fd864702f619047f78ff681af37941158eb701920dd40048ef7000e13d414b8f87072a3f6416a8c47078603d46218003041e310462485bd214e41ac75f8e7d20320d5c23a80dd1fde11140fc84a7009a080c61f8e6907de1fd41c884cd074614bc323817b0c823fdc7f180f916d612ec06b84930a9a0bea06bcfef078641fc3a28beb051d011e16685d08013310400180470012011c07a8c431892000c06b400998920f7437485bd0faa2fac13f844d0012084420840d787ba0f9406d80d7041e0dfa023c129000631044aa80e5041e311c33880f508ea310c1ab88091892) (ReplayFast.packedGroup 6 0x2ae427c4001800600046218009187e06646248547028616f4107801f059206040f5806302fa00640b48ad5065e2d8417789a51882143c24440199892050c2de806300b20342004c20f0011002e60880b8801300040048c491886002c2818c408017185c5b085bd188e008c22c83dd059e1bbc0f9834908ee008433f8c41151a0ad2004c0010012140c62040099892002c249800b1886311c1698c410012312400181f1004604bc2f08459187e000402b8333006a311c56782a307ba1fec1a940098006310c00580011892008c09785e1188e11641698c3f00ae0ccc62086e9181618845608c49188e173414389a51432006403284470036050400483da8017310400585030001002e620800116c2310c623845918920ccc15a830f00162b044d28a170d2200ac4e3825313da0a741de4035958228542434023988e0ccc02240218942128c1ed841280331ba45f18ac11a4613bc5288a19173209dc2048065017a06c4302827480172b3c18780fd0545000600180010016310c00c8c49092616f4622856d025e083c1ab82b10992185c01a828d18822fb42ec83e907ce091413286e90bee016c0118ac50d02269c1d483b906ee00841be82c105ce0482011c1ab0602137c1bb837d0801006600180011886006462481430a8e0b240c08541034100666218001187e002c0018a01189204bc00c8617041e124c2de8a01188a04bc2b6869700ba016c12283a5064231045f685d90ba60f6c078843f05860b340108023158a11bc13e81dd0a7a14340bc80c0804731141ab8023091a07a200cc039158a00644d38587188100666228c49025e280410784930b7a047c01a803908e611bc56286170ada2f7c1d483b9045a310400c80f10dd210fc52a82c3059a008411885150a1a099a01ccc45006a185c1ab856d035609ac4d3833f18822f8c15e802304260fa41bd8264806b03841ed82450641008e190848480430b0c0234019841e312424985bd03de018c27d84fd03b9002e0008003188a15b4005805518860eec00c8c4718920ccc22c83df0bee04bc1ed802e8033311419f8355034d002e62380010006312462183330926116428583df011e31141ab8c49066617342b6811f0bea05a4005813b00b60ca2005cc45027a05a2004cc4906560c52000c001188631240048547028616f46228003041e0b240c08453054a007c0f581ad00c602840b481ed065e0ffc052808101860404127846f052100060058c43189200242a38c450006050c2de820f05920604229836f00c6150404a80190e0e24cc000861706ae030c25b82f705160e2419781e702d207140818335006a010c3a6824508f1006600180090302310c30b825d01be0384050400b8006310c0048c471892151c199809b0b7a0664622803d042e03841ac40098c2e311461f80030012008c26b90a70e0e24cc0928c4918861ffc01c83b700420d5c80c80191bca08ac75b80c91cd2056c27a8ebf078e176c83f8f9d20d6002c6208ecb12ae3b54000807900923f647f78f8705c60f0c5f58209093e0b541e6840b0d9212540fe80cf0726024c2388df8804700243838c3f1892311462187ff007224cc1db8021003201e46234009988a310c01083572032006462480031bca08ac75b80c91cd2056c27a8039078e176c7ce8ef7009601341078079000e0a5c6fc90a7188e3f647f7849f01ce0f0c16a800907263b2a004d07f20d631240af8009060e07641e680b70da500860208039187e1c240118ab9072e27344e58021188101060118c3f1892310c01c80191882311c19987090ffe24cc1db895704b618e40b683dd0716116408b4023841e000c6248c451886010455c870900720e5c1ad843f05be27f402690a71dee006462084c50dd2008c1708fd914ca28b422c83dd0dde04fc3a384a10946022404c4041988a310c0018c490032311c199820f06ae11641ee81f3053e1024228843f014611bc23982cd058614f43284019987e00640788c4080333bdc0208003188a310c1ab804b1bf239a46f28eb70bb6039c80c8c49009a429c11580c902b613d414b800b1f0e08247658393009e00647ec81d507ba312402080e101be19246228c4300060d5c0278c41009a30fc01c8333069a2b14358834107b6026c186852080330f0c62283c71f3a1b2406b83cb02be3fbc24f83d720fe41ac00c8c48809f3114621800300820d5c624804d187e00e42de8c47066611641ee81d507be038432482e50a410106384820f000631146248c43009a30fc01c8c4117c2096c5078ab90dd20d2c159835700822a741cb807106b6013a020c4c5159e311c199845907ba1014204809514de29a453681fb05060f3c2688acf079e07ec2628709008229f42fd80610ac501061fe83650b360102027c2df087d01062d680ee8073032c6248003188a310c30c85bd041e00e43838c110002243c490835700f6050c164818108a6151c25b80c306de018c02082f7012a070c145804f03cd01ee0658c49188a310c30c803918220d5c490890f000230fc020404f865e0e22024c707009e0a22020c707024a31041d781c117d6049c12182f302ce19d42208793063e024c4ce83f503f100e61078c490006310c30c85bd0072050c16481810a8e097412485410082038403d40399dee000c6228c4918860134853820f0196012430c83c71d6e))) (q (q (ReplayFast.packedGroup 6 0xb438480010b820f74069820f0c2e0b1c0fa825f044600a423b8b6300660d8c3608a85139a16bc622853909c6091c0594033800600041638b630b82185c10783dd08ee0014016870901a607d412f8223167e06fc5468a89053e14e45f68131023a3102016c00108ba0f74069820f0c2e0b1c0fa825f0446001429583a708960d8c6228ac5054e2dac34a86df02a100a60008c4304e23122013cc410dd2009c0398278804f3104374807309490096620889d0955002e1c1855517da310444e81268007000c00080d3000a185c011838d0e0e082c17482c70312090461f400380020c2406980050c2e00dc01280230016009c1ee83e707d60fa462385f304161c1c014836b09ba2d8c01f8093065a000a014c20b07ba311c1f58023188a076c34a84dd038e024a013c0050052009c6204029988a100c62040279892126400083090c2e10a401b802701e20ba2013c617000a0004012836b0dd2009c6248499061210a4069843b041e15545f680370016008c01487091572122c25a873702561892014c6170002147c62140278e621cec154848b0db5009600083091892126401b8617058e310401283dd00c6311a012c0f10851008e111895b04bd001600080051891002e40787f10415001600286170016031c621400b9882002c062802305d230fc10581890c2e037434f8c450b160014107849907062f8c621846909d22dac25d8046804731040028617041e002c24c838317c60374062869f0b7a2274621801d08d2031c1af8809188a01245b584210ac205aa00ecc4306120b2c61f82d103760b6c0c5802102c9002e62080dd0c2e00742de8617041e001423b8c4101ba310c23080c7188a0d2400580050c2e031c6228b6108c203741a484690b7a083c23b82cb00660bd426985f1031219fc14a85e307421b141c58ac5078a01f2005c00b09ca05bc26481f6803b0b1c12f8c430c2e0c24107822300462d8c06e81f50b7a001423b846908c2031c6228349003a31142348223002a01f461f80ff0b1614ec4d2831b0741007601280dd041e185c0fa8461000a031c6228349167e11a42de8501037e2a3425086c500b22fb400e402588be0e8402084c7158a0e2c2c5804c80170674272804107150016621846101ba0c24165800b000a01a4122802501ee009c1f4802915aa0f9c0c485f70be60f7462383eb041e185c5b1802d000a2b5462484930e8a3102016cc4508ea0c740168c45189211841da85ea805b0d1c3618c490b360e141c384e7098631040ba85bf0d3e1f545f58023039e1bec3548a4b0859001630b8531000a043c1f383e9001617dc230862b187e062406e802d188a26941ee8c4707d62b1411a86810a7e1df4213402d88920d8c22d400587ce0fa400585f70c5630fc0c483dd188e0fac29880050632297c01640058612083c1f383e9001617dc62485bd007600140458617087210c4230818901ba311411680570bd6091403381ef010209a434b804b1881015e6228c490872139a025c69f0a4500ee6248057028207ba002c30907ce0fa4005862b187e17dc62485bd0a6210e4230818907d6083c16580dd00ba01ac01280f7047e00140168c45045a17aa016cab5134a113c29f80e4803b2dac2c584bb0441002e1f4820f005a003c03284ad00160434624400b988600b401d861701ba0c24165820b0be2088c17a8c41005a019410783e9001e12b4099806f1886002c3eb880908c201b400e8ac508922ad4025401d8c2e037418482cb041617c411182f5188200b4032820f07d2003c256813300de310c0058809003a311423a804a80db082c40481d3188a11d4025403b85a2312200ec61718820fac1ee8c4710ba2164032820f0a5a2fb45f184351891002e3eb880908c205c41ee8c47022200ec00e8b6b0b16074c0e0800b02b2218418b86cb08921a5c3498ac500da02740b3404b988a04cc62485bd002e04ec086831302d21f5c1fb8083009609aa037c02d0c2e03742f882f5041605c4620827f032a311405f842480cb185c62080dd0be20bd4105827f00ca0c2430b8c4117d603742f882f5041609fc016800f02e2088c1ee8c4707d20fac1f3820f0596310c087806f041631240dd88090a3501be62486490b7a202409d805d0a6e30442b1824b012a090c354851914f20e7411c406580ca3112016c3e9005a1784621402d848a185c06e85f1005a310a032c1f7041500b61058461005a027c622810500161122001c00309c61122031c4d70de901864b087d501d61aa202ec20d0c020592022c17f1cfa0fbc0224059859630fc31581ba802b16f400a405780de01d2000c001061101563918324809f31145b5834f068501365f183f10a59012e5b1848e8093035406984610dda11241f58ac50d6d011e55a874280372584312801a808b103c0224023804614da022c23d0452057a021c41120fd01061b0865c807f0da467081d0806b40643238fef006900f61e184d91f0e270c1d18f9d0a5e15ec10281e3008100d636a8ff7007e190401a856b0402426c01e40398d92102c2978205097200e41008183007e1b54323821b20323fdc60881e31dee0792020cff70972086c1ae403fa13e12f201ed0a7043d00e685382ec806b429c1e0402b85aa0cea011c8090d41008601f8c42803f02b431a401b87b2090a00ccb6308f9002603f82928007) (ReplayFast.packedGroup 5 0x124c005805501990096560836d02ad007e30b8001041e31246208beb000a034c0048023000e00a41c58a01004a015400f836304de013a00fc6ed1885002600f86170002034c00485f10326065c1228c49000e083c0028c4112ae2fac0168c41005200bc624800106120b2c107808504a2185c6208beb000a1ba40038957003e034c00485f10326065c1228c4308c2142402a84b1005610b2017c503188900b61c5802500aa310c2f086ec803f185c00080d3001217c40c98197048a3124014820f140227f41c586c500fa1bac0298c450a1211846214009800200a40698617188200241f589fd0a06311428484611885002630b80010612083c6248c4117d600143748c9f044616f400382cb01a6007c0b7889b0e3210bc09380bb0b2601541288249158a2b0414c813b188a15240ab866d08ae0f9c1228465052200bc02d85590011007e003800518821ba4111802b077e247c4858433003e00743ff8c4900020c2410782cb01a6185c62184610042293c25a81e102ea12c4096841d0b7e0944622813b028a022c042838706ae0c8c132402b8faa3102010c4610081007e6208007000211ec1d7401d800231242de820f0039001e021802907863fbc0008309189216f400f8fd91dee3adc0028df9075a0324163841f09ea0a5c105820f188600e4003802d0a5e39a40228306800f185c002800101a611840208049078e007c7ec8ef71bf20eb41848eb701920b1c20f800709ea0a5c02580971fde00a41e184c120d600ac7ce8c490b7a000c10781f504be088c1058f87070e008473480450af6078c01a84930a9600ca01ac20507863fbc83f8b63007e090417e84b9006a1c2454e89fd151e15d45ef803c8087000462485bd041e007201cc6170002034c23080411892083c16381f504be088c01484a10a9600ca015cef7000a37e41d6800106123adc06482c7083e001c27a82970096025c7ce8049189216f400f8fd90c2e034c12f8223041600a4001820f18863e1c00e83c70d923fbc205802b007200847344039a0d63fbc62183c71d6e37e41d680c9083e13d414b8f870786118402083f907de0d5c62483870b7a07d473e840f047a2d8c01f824105fa090c20c830b167e0b5c182873d188200c43748beb173a018401c83eb00850086010802c809700142018c408093001462284031881011e03b805f014e02ac181404195820afc33640378dd20d2c3358a5480672d8c298803f048215d2016c30905b618aa00fc0010612185c069825f041e0b2c1268077012211741ee8029005a1c2454e8c430066105460583b3188a0d5c2d784d9016a11bc62483330a2e064400f4033800a)) (q (ReplayFast.packedGroup 3 0x842f080370ade054c2c48b630035001600183e907d60f9c30b80010612083c6248c4117d6001437480d30012008c2de800700520b2c122864900ba05c400b8095026a00c4490891f011a310c010803b06ae08b4340802703c2269c18881470292144c0d740038c2e0004184820f189231045f5800501a600240118003000e00743ff85bd0596002c0068013010a01f400a83ab04a2014405380a9034a068c2f8804701620e941138ad50926227400c400b8c2e00046208beb000a1ba40698023000e00a400f80250016280c38c889b0b25002e00f8011001e185c000820f189231045f58005000e00a401389ff0622) (ReplayFast.packedGroup 1 0xc43000a003c00183e907d6185c0008c4117d61ba40698009000e00743ff802908c2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8900080100000008000a000000000080000084000000860000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8900080100000008000a000000000080000084000000860000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8900080100000008000a000000000080000084000000860000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 59, 86, 91, 115, 157, 159, 175, 204, 215, 228, 231, 235] 0x8900080100000008000a000000000080000084000000860000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
