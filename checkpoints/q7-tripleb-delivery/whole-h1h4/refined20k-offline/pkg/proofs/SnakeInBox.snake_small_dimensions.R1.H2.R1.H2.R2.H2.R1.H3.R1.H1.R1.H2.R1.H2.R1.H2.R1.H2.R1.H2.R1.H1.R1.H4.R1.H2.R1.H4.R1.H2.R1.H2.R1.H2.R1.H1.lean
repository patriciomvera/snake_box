import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ba36c6985b)) (.fork (leaf 0xd618c2582b) (leaf 0x10d613266))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762dc59833) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1a626c49883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xda14426845) (leaf 0xdbdb035e)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021e43b859) (leaf 0x13b846))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x11d80a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x5602c)) (.fork (leaf 0x1c629c51883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xf4de2258)) (leaf 0x1a233448851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61dc39853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe615429813) (leaf 0xe6dc6250)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13623c45883) (leaf 0x13666527e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xcd593242)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x150870))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x101dfc260)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 12 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 15 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 23 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xde1ac3384f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1da394568a5)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x146685286))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12781e)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021fc3b85f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x11f88e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x18620c21803)) (.fork (leaf 0x1161a5) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfbdf03de)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e639471863)) (.fork (leaf 0xfa1d439855) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xb5563234)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148860))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xed5d3254)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023c4688b1)) (.fork (leaf 0x19e27c4780f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd4da2246)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c456831) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x107607262)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1f636c6985b)) (.fork (leaf 0xe21b43584d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023f44087d)) (.fork (leaf 0x1ea2e45a895) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x13e2644b893) (leaf 0x143856))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12689c)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1de39c718a7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11e88c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xf8dea25a)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2023846c8a1)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb155b2b4)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xe95cb252)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19a2b44688b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xd159b244)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x103e003fe)) (leaf 0x3d86f0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 20 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 16 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 23 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da394668c5)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722644b889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xe3dc037e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x13224444809) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x120890)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722a453889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfedf63ea)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1dc39867) (leaf 0x13a844))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb956b236)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844f891) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xf0dda256)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f63dc79873)) (.fork (leaf 0x16228448889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xd85a9248)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x20230440841)) (.fork (leaf 0x1762d4598a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x10a60d418)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 14 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 22 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 11 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be36c6985b)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62ec59893) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14267d284))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xdcdb2362)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ee3a473867)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc05792f0)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x6a054)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x12d8aa)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1e61cc31853) (leaf 0x1378be))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1d239c728e3)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14685c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xe7dc8250)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19626c45883) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x10c145) (leaf 0xcf597242)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xf616c1d81b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x10c15f) (leaf 0x102dfe3fa)) (leaf 0x1ee3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 15 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 23 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xde1ac2782f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1722dc5a8b3)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x148689288))) (.fork (.fork (leaf 0xe214427849) (leaf 0xe2dbe37a)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x18622c41803) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc758730c)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12f82e)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xf21d42a835) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11b806)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xeedd63aa)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1a224447889) (leaf 0x141852))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd65a5348)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x10960b414)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 14 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 17 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1f636c4d85b)) (.fork (leaf 0xda1ac2682d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ae27c4c897) (leaf 0x145683286))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdfdb824c)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ce38c53867)) (.fork (leaf 0x102a03) (leaf 0x12d653278))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc3d802fe)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2b452825) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xfadee25c)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce394718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb355f2bc)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x13e25c4781f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xeb5cf252)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e2444788b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x104147) (leaf 0xd2d9e33a)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xda1ac1682b)) (.fork (leaf 0x1822c4568a9) (leaf 0x1528f4))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x105e04262)) (leaf 0x3786c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 16 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 24 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61d439863) (leaf 0x1368bc))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee39c6b8c7)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x1458da))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1288a0)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x19226444809) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xcb58f240)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xea1541a815)) (.fork (leaf 0x1d22a452889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xffdf83ee)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1dc33837) (leaf 0x125643484))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xbc5712e0)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x7)) (.fork (leaf 0x1c22844f821) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x12c828)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1e638c69873)) (.fork (leaf 0x13625449883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12581a)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xde1ac2784b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x15687c))) (.fork (.fork (leaf 0xf61b435863) (leaf 0x1338b6)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 7 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 22 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f63746d85b)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x10de14266))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x20238440861)) (.fork (leaf 0x1e62dc59893) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2644a893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xda17426845) (leaf 0xdc5b1360)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x128649276))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbf57723a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x5b036)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xf5de4258)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61ec39853) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b627c4d893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe75c7250)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19623c45883) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x103145) (leaf 0xce595242)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1762b45588b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1025fd3f8)) (leaf 0x3d06e0d81aa34862094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 12 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 15 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 23 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba36c6685d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee39c5b8a7)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x144858))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe25bd24e)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x12622c41803) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc6d8623e)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfcdf225c)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e639c718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xb6565234)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xee5d5254)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x14224447889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd5da4246)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1622b448831) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x10a163) (leaf 0x108e0a264)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 17 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 10 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 4 (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1f636c6585b)) (.fork (leaf 0xfa1b43584d) (leaf 0x110619430))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1da3345688d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2644b893) (leaf 0x144e82286))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xdf5b724c)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee39c71867)) (.fork (leaf 0xf61ac2d83b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc357f23c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12e82c)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e639c728e3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x138840))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb255d2b8)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14785e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xea5cd252)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23bc738cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xd1d9c336)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1318b2)) (leaf 0x3d86c0d71a43184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 16 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61ec3a873) (leaf 0x115623444))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be35c678c7)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1422644a889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xe214426811) (leaf 0xe45c1380)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1d239c728a9)) (.fork (leaf 0x19224444809) (leaf 0x133e604be))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xca58d240)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622a452889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xff5f73ec)) (leaf 0x1b235462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xee1cc33837) (leaf 0x124e42274))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xba56d236)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x5)) (.fork (leaf 0x14227c48821) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x104159) (leaf 0xf1ddc256)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1a22c448889) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xd95ab248)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x10ae0e41a)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 14 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 7 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 18 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 11 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x134838))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x2023c440871)) (.fork (leaf 0x1722d452895) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xdd5b3364)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d239c63867)) (.fork (leaf 0xf61cc3585b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xc157b2f4)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x79072)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xf7de825a)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e61cc29833) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ee3cc738e3)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x129822)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1da3946686d)) (.fork (leaf 0x15a2444688b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xce12423843) (leaf 0x122894)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7a0d416825)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1035ff3fc)) (leaf 0x1be3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 23 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1bc3382f) (leaf 0x114621440))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f63cc5d8b3)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13225c4a889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xc214427811) (leaf 0xe35bf37c)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x18624c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc8589310)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xba1340e80d)) (.fork (leaf 0x15229c52889) (leaf 0x14e86c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfe5f525e)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3b4728a5)) (.fork (leaf 0xf21dc39867) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb8569236)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023fc78881)) (.fork (leaf 0x1c22844f899) (leaf 0x149862))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x12b8a6)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16224446889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x124898)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2d459893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x109e0c416)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 14 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 6 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 22 3 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c23746d8cd)) (.fork (leaf 0xe21bc3584f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x17e2ec4f89b)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23d4728d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe05b9370)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de39c53867)) (.fork (leaf 0x1021f43a86d) (leaf 0x13d84a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc4d82302)) (leaf 0x1141bd))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x12620c09803)) (.fork (leaf 0x10f1a5) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfb5ef3dc)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21d439855) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb4561234)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12a8a4)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023c4778e9)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa212422809) (leaf 0x123896)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622b454831) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x106605262)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 24 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61d439833) (leaf 0x11762726c))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1b235c6a8d3)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b22844c889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xe65c5250)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x11e23445883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x121812)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x130830)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x104177) (leaf 0x126645274))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xbd5732e4)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x4e01c)) (.fork (leaf 0x15629451883) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xf3de0258)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13625c49883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdb5af24a)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762dc59893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x10ce12266)) (leaf 0x1be3746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 15 4 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 19 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 12 3 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ba36c6585b)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x10d613424))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xdc5b124a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1de3a473867)) (.fork (leaf 0x1021e43b839) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x5702e)) (.fork (leaf 0x1c62ac51883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xf55e3258)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be35c6785f)) (.fork (leaf 0x1e61ec39863) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1be36c6b8d3)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023e4748d9)) (.fork (leaf 0x17627c4d893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe6dc638a)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15623c45883) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x102145) (leaf 0xcdd94242)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1025fd260)) (leaf 0x3d06e0d81aa34862054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 12 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 23 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x13583a))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ea3945a8a5)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x146685508))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12789e)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc658523e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x12222408809)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfc5f13e0)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e639c718c3)) (.fork (leaf 0xfa1d439835) (leaf 0x139842))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb5d64234)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xeddd4254)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x12223c46889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd55a3246)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x720dc1a833)) (.fork (leaf 0x1e22c456891) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x1328b4)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b634c4d85b)) (.fork (leaf 0xe21b43582d) (leaf 0x110619268))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2944a835) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16e2644b893) (leaf 0x144681286))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xdedb624c)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de39c71867)) (.fork (leaf 0x1f61ec3985b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc2d7e23c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c868))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xf95eb25a)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x202384688a1)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb1d5c2b6)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x14227c4d897) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xe9dcc252)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3345686d)) (.fork (leaf 0x19a2344580d) (leaf 0x140850))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xd1d9c244)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xde19c17827)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x131832)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 16 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3946a8c5)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b22644b889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe45c124e)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x15224444809) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xc9d8c240)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xde13c1780f)) (.fork (leaf 0x1d22a453889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xff5f725e)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xfe1dc39837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb9d6c236)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023f460881)) (.fork (leaf 0x1c22844f891) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xf15db256)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1a228448889) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd8daa248)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0xba15426845)) (.fork (leaf 0x1762d459893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10ae0e264)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 14 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 7 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 11 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1be36c6585b)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xf61cc35863)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xdd5b324a)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1d239c638a7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x7506a)) (.fork (leaf 0x16a2b4528a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xf75e725a)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x116a2b)) (.fork (leaf 0x1e61cc31833) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3cc728e3)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xe7dc838e)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1da394668ad)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x122814)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2b45288d) (leaf 0x151872))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1035ff260)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 15 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1de1bc3582f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x17e2ec5b8b3)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23dc738d7)) (.fork (leaf 0x110197) (leaf 0x148689510))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xe35bf24e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14624c41803) (leaf 0x13e84c))) (.fork (.fork (leaf 0x9611421803) (leaf 0xc7d8830e)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12f8ae)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xfa1d42a835) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb7d68236)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023fc7e881)) (.fork (leaf 0x1822844f899) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12b826)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f63d479873)) (.fork (leaf 0x14224446889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd613425843) (leaf 0x124818)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x109e0c264)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 14 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21bc35867) (leaf 0x11161b268))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ee35c5b897)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe05b924c)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x104a07) (leaf 0x12de54278))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc4581300)) (leaf 0x3783f0600bd1682b04e03c))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x11620c05803)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfb5ef25c)) (leaf 0x1b635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce39471863)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x11a804)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12a824)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x114a27)) (.fork (leaf 0x19e2444788b) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x123816)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x105e04406)) (leaf 0x3d86f0d81ae34863056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 5 6 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 24 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1be36c6789f)) (.fork (leaf 0x1e61d439853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1a233c668cb)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1722844c889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe5dc4250)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1922a444809) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xcbd9031e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722c454889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1005f93f0)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x125e44274))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xbcd722e2)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x87)) (.fork (leaf 0x14e29451883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x12c8a8)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1e634c59873)) (.fork (leaf 0x16625449883) (leaf 0x142854))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12589a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x10c611266)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 22 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x10de14426))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xde1ac33863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1aa2644a893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xdcdb224a)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfa1ec3585b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x5d03a)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x12d82a)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1be35c4f85f)) (.fork (leaf 0xe618c29833) (leaf 0x13783e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f63cc6d8d3)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17627c4d88b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xe75c738c)) (leaf 0x1de37c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15626c45883) (leaf 0x13766727e))) (.fork (.fork (leaf 0x109145) (leaf 0xced96242)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1762b45582b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x10aa13) (leaf 0x102dfe260)) (leaf 0x1be3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 15 6 (by decide))⟩,(up h 103 [101, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x17a2ec568ab)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc214427849) (leaf 0xe2dbe24e)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14622c41803) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc758723e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x168eca592))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xfcdf23e2)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ea1d439835) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb6d66234)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xee5d53a8)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16224447889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd5da4346)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e22c456831) (leaf 0x154878))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x10960b264)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 6 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 17 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b632c4d85b)) (.fork (leaf 0xfa1b43582d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2dc53897) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x144e82502))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xdf5b736c)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ce38c63867)) (.fork (leaf 0x1f61ec3585b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc357f2fc)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12e8ac)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb2d5e2ba)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x110a1f)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1478de))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xeadce252)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19a2b44680d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x101147) (leaf 0xd259d338)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x620bc1682b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x152874))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x105603262)) (leaf 0x3d86f0d81ae3484b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 16 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 24 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1cc31853) (leaf 0x13683c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de39c678c7)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722644a889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb615429843) (leaf 0x128820)) (leaf 0x1a233c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1d239c72869)) (.fork (leaf 0x15226444809) (leaf 0x13466127c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xcad8e240)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xba1540e815)) (.fork (leaf 0x1722a452889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xffdf825e)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ee1dc39837) (leaf 0x125643274))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xbbd702de)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x85)) (.fork (leaf 0x1822844f821) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xf25dd256)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f63cc69873)) (.fork (leaf 0x12e25449883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xd9dac248)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d459833) (leaf 0x185703604))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x133836)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 7 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 18 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 11 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023e440879)) (.fork (leaf 0x1722d452835) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x115195) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x12681c)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d239c53867)) (.fork (leaf 0xf61cc3583b) (leaf 0x13c848))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11e80c)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xf85e925a)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x2023846c8d1)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xb0d5a2b2)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1298a2)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3945686d)) (.fork (leaf 0x19a2444688b) (leaf 0x13866927e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd0d9a244)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x103e00260)) (leaf 0x1ee3646b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 20 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x108a0f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ba354668c5)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422644b889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xe214427811) (leaf 0xe3dc024e)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x18628c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x120810)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xda1341680d)) (.fork (leaf 0x1622a453889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfedf625e)) (leaf 0x1ba3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ea394628a5)) (.fork (leaf 0xf21dc39837) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xb8d6a236)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023fc70881)) (.fork (leaf 0x14227c4c821) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf05d9256)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1a224446889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd7da8248)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15587a))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x10a60d264)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 14 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 22 4 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 11 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21bc3582f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f636c5d89b)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x145e84506))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe0dba24c)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee39c63867)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x11f80e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x14620c11803)) (.fork (leaf 0x1131a5) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfbdf025c)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e6394718a3)) (.fork (leaf 0xf21d439835) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xb4d62234)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xecdd2254)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023c4778d1)) (.fork (leaf 0x19e27c4788b) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd45a1246)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1822c456891) (leaf 0x153876))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x106e06262)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 17 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1e61dc39863) (leaf 0x11762744c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ba36c6a8d3)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1b22e44c889) (leaf 0x14c691520))) (.fork (.fork (leaf 0xe615429843) (leaf 0xe65c5388)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13623445883) (leaf 0x13f84e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x121892)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1308b0)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x10c177) (leaf 0x126e46274))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xbdd742e6)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x4f01e)) (.fork (leaf 0x15629c51883) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xf45e1258)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16626c49883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdbdb024a)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x10ce12422)) (leaf 0x1f63746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 15 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 12 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x260a1bbc7630eca26620a2c14504290cfe19f898486df071410a436d8fb229143e94367839e08521b2c75514761d4a1aac6cb122a21ca1a9c26b130d099e133898686a326142ff834d926218921a4c5ff13190d062938984867f17fc199427184e2261a19ac21506221b4c3ad42e985de0ba20d8c7d103621f5a199c98512661892197c5a904090cb636e87d086531f6451c87d6864f24bc3c387d0864706a44c143218012253446b892d12d10c7e3ab8a370eb50c764c68905148e240218cc97d00ee09dc06d431790c6219410243118ece1d8410a430f867a0ce43e8830d925e26320ccc19910b20812181c4d50ece1cba180c93f13090bae3f082ea85ff0e9c1c882f186860d1410142eb8fca0852174c2eb04050b8e084810b04210b863c2878904090b7e19d833704050b7603680d685b70bb412c42d986820cfc10142d79c123862122c24518dd0b561228c6c85a7091463542c9848a31a2161c24518cd03ce0798b84858303cc5c142bf81e62e0215ec0f316fd0aee0798b7c845f08bc5bb42b9845e2dd2157c22f16e50ab61178b70855708bc5b7423384662d62154c23316ad0a961198b54853b08cc5a9429b84662d42149c24315e90a461218af2851f090c578428b84862bba144c23515a508ee11d8ac284ff08ec560423d847a2ad2123c23d156508c6552824704622a5a137c247152509964bb859a84c725d415f425987420e42127c6c7116621da124c6c711661bda080c10112fd0916631800118c908fe31986350c6e18e410a87790efa266211cc1a5130508de036806284672d3410d8b4e845f2dac5b6822d8b562612115cb5b139e2d72114cb87171205be0b7898281e72de410f8b7a81cf2c840738b228017002c5998b21164608a4005824104862ccc0798ae515ea2c1c0058b3516222c6a114caf9138e2bea079cb2316422b6c4de8adc80170924079824315ee0904574823f15b208ec564822d045608bc11982370452002c70b8e1514b1002e0058a66845308a453a4237846e29fa119c233151908be1178a9c845708ac556422d84722aea079c243048208d411d823d16162c3457c8afb15ea2b945738adb15ba2b545618ab501e608c41168a95152e2a4454280d1150503ce5528a9f154203cc122424996222c7a123c2471502085c5414247845a2a12122c55512fd090e575821d15d9090611a823f15ad08d61208243046a08c41168aa715522a8454a8a9715222a140678a82848708f455b424184762b1211fc23f047a08e455c423f84762b1a11ecaaf00062ac211dcabd04322afa11cc22b046a2aaa115c22f04562a6a117c233045e2a2a119c237046629f211bc237047238547098a568473002c5324237845229ca11ac22b04622a62115c22f04562a22117c233045e29ea119c233046a384c7088a54846b002c5314233845229c2118c22b045a2a1a115c22f045629e2117c22f046238447078a528463002c530422f845229ba116c22b14ee08b41178e0d1c16293a117c00b14b908b61148a6a845708ac1168e0f1c1a2942116c00b14bd08ae536822992f229a2005c97514b500260048a130015089e0048a11001508960048a0f0015088e0048a0d001508860048a050015001e00489f10015001600289a9000d087e00289a7000d087600289a5000d000e00289a3000d000600089a10005086e000899f00050866000899d0005085e000899b000508564bd8977132908464bc8975132508164bb897b1321080e4ba8979131d07fe0058971001107ee4b3800a83e7258c00541eb92be002a0f4c9450015079e4a1800a83cb250400541e391be002a0eac8510015074e427800a83a3213400541cf8dea001a0e6c6f1000d072e3778006838b1bb400341b18dd2001a0cfc6e7000d066e372800683331adc00141898d6a000a0c0c6b3000505f6357800a82f31ab4005416b8b7a001a0b3c5bb000d054e2db800682a316d4003414f8b62001a0a6c5af000d052e2d68006829315fc00141478a7e001a0a2c53d000d050e29d8006828314e4003413f8a66001a09dc531000d04de2808002826b13f4001413189e6001a097c4f1000d048e2778006824313b4003411d89d6001a08dc4e9000d045627380068227139400340ff89c6001a07dc4c9000503e6263800281d3130c00140d38982000a068c4bf0005033e25e8002819b001c25d80048197001c25c8004817b001c25b80048173001c25a8004815f001c25980048157001c2588004813f000c2578000813b000c25680008137000c25580008133000c2548000812f000c2538000812b000c252800081271284004409189060022047c481001102361e7800881130f34004408785be0012041c2dd0009020616d800480ff0abc000407d85560002038c2a5001101960a9800480c30544002405f829e001202ec14d000901660a5800480af05240024055828e0012029c145000901460918000809f0274002404d81360012025c0990009012604b8004808f0244002403f811e001201dc08d000900de03080008063015c002402f80a60012013c04f0009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x115c4c6444f889e263222cc459131915ce31689848ae318a44c2456d8c5626122b5c6271309001e00386b08acf175c4c0456580021ae22b1c225128d158600286f6893f089c24f40db81b625f22afc685130d15763408986864320e41904085868225e404242b180020ac2092c21b0249156610f85c08aa7086403140d581aa25f206fc0df12f9035e06b897c81b303644be40dd81ba25f2012c217004906ae0d5898282ab087c0aa41a7834e260a0cbc197130115460c8898080b7000c02d418d831a26020cac1951301102e205898a880b10144c544098812262a203c4071315150610d8584854f001c153440d881a262a29fc5d3130114f62e689808a7717544c045398b9e260229bc22712c114d6480898c8a6724144c64009801225a2298c8fd131914be34389868a5b241c4c6452b92062632294c8ff131903f607e897e88a311444c6452784da261a292c56312fd140e10c85028a2b15744bf44fd8aca25fa26bc55f12fd128e3448986854b1a0c4c3428f8cfe261a11ec009094500d601a84d7130102a615280a916822d0c59c8b37162225f40888b21164e2c5411e8af9016e2bea054c28f164213f44be8b11162a08f457c80a915f5144669284751a4d063e0c7898085f30bcc17c82028a1f263449885ff0971143605f80bb0405141e1d5881f07250c9e36f83268207040c4bf45019316102c4fd840889db13b4551428f851e2caa26cc4d91bb913fe26c8dda89fb0a3c596407980f22b3a262c4c515bd13ee06181d903490c96669832519a9069610c833b034913e6606863b181d13de69287e71a4d13d66068641181d13ce39987311196260401a897c89e3312411a8c4689df334c3b48cd489c318944c244cb871e270c1cc44c192fa035c4df80d4881f152c33f44038d221a02022c04509c225fa1dfc98b07ae108c19843b78622130410a41ad835a260a198c40b13ea100a150c7e30fbe266214cc97d01be26b406d4289873a0edc1cc426b930a148c199424388520574207424189a21caa11ac23504820a844c142418d5225fa11ac98705322614355897e8467261c13c843483db07bc0f68202845f0ef41df897f0457148c2ae422984d62632096c217099503ce09685991301039e4c285a70c6a18a2071c7910f1a0812063ccd306623352005c22b09de03cc117823b16d208cc1448229001608d4120824316922cdc5a58af91622038c57c8b371596031c4be40e395a62b9c0738afb15f22ce459b8adb15ba038c2a9897e81cf2bd45718af316122c6c0738b2e845308a45818b1116310a26588828916362cc40058b4a89df05945c9422b974e2e942778b9504562e5a277c23b16ca0ae416082a982ca2e4211dc2a909de0a3c598823b05122c72277cb47051e2cac5908b23168a2ce44e58b36851f08ec5888b18847b08c457f423b846208a45824231851e13bc278823b047a13b411844f180f22b42277c4c515c113b6276897f153e138455044ed953e011455044eb98aa001c62b44e9991e001464844e7993a1bfc64f44e589ca25fc6aa83c31aad13966aa88471aad138e6d788cd1b5913666ec84671bad0a4e6fc82271bf50a4670080091c050a261148b09052613141208ae484530a441148079051108a62628ae280f32b2c4be8079159905965c38165170e08a44c385c7171105964c08b8902ca262a264cc810dc2320a263c983036e00e419144c595b60d0456e41a9999a33846718cd319aa331c4fe8cbe834b01bc03140559306069402a81a88987263448b85ef120913063628732897f18dc31a8310897b1dac3b78214897721dc51988788973263447e8a41120912de02780490419115622a898c896b17444c0416f82de171c4c344679232119c4c644b3922a215448344b1818212541c944af8dbe1f6a256c98102ba260409581b3032912ae14380da8953029c4bf4045808a260a253c3df07ba080a252c84712fd12863bb8781042909a6134827313de1a2a216c7db085a1f4224ec07701ad07566c988b71b2905f60be81d5133112664c5840b13f21012244c861085d12163d78cfc8907178c2ef8998890317f42fd84798e02081223bc9870d4617fc34244758fee1fc410a44738b2621f2237c6471331114e45c88bb133111361bf88fc888f2f0c5ec434d930a169c1a644458a2e18aa219c5a90865110e50b856688831f6c50c87d4820b04144bf443f93160f4c21dc423085d10de3ed8a1b0fb110d61348986886724c418b83e7914a28dc45443b5930a26041da83e70c5910c62c68584885f100c4c542239b82088c6e1442d827e0d9a1f0c6df125e0f82215c10712fd10964808a2d120d10761c989ff071d106e67b8d0c844335841108d6287ff378c1ff44159402115a208c62f13090f2e1e58dec87ff0f2c6f543fb916222bc4cc426b88b2279c2274267930e09ac4f2826687f3260c1f683e903550fce31a862e87d71d2c3a0872c82a326042e881510b9d0f9e0b381530b990ed61da898087a324bc1e843e186fe1f421ecc46508a90dbe1ec898a828305041b743d9930610a419143d18dbe1f421e7c72b14761ca21e6c7f313310f2e6f382251bd10ed60a5814d0b990ea6304860704090dfe3cf837e87131a0c5168688870b26143cb8333126606c4315814f04290e063028603040904de09b820486ff1e7410241af835e)) (q (ReplayFast.packedGroup 6 0xac208ec11d01fe135a37ac6d30fb607343ae46f38d560bac3eb46f186220854369875c8d57286c28d86aa8ddf0e941c846ed8d8e1cba090c539024214ea375c8cb06051ba629084e08dcf362c6cc46e58a4625fa371c3bd09951b861b582108da313b427283cb0b320aa41ff82c08263046c09884d68d8700d41e746b98c6e085235bc39513ee0e4235acbeb18011ace2f2853c8c27184c4c546b18e5a28bc39746899316108c344414592fe148c3eb81b1028a1492357c6370ad9142e28587c48d5b18dc28d856c8d570bac10a86d30fb51aa605983a507291a8636581238e56048c3994699931a076c34bc46508a11a1e343898a8d17147c2814689931605b4217468782da1a16214842e8c5f188c31746278c4e2612341c0ad0162080a340c8d9080d19e646c84290ea510c63618430825f04bc29e46438b4e15ca21dc15d0875175e18886430bad19c61478a270abd19be0f081df0bc1198e30989828cbb17142e182048cab1344096465180521272327c1290c9b04f409246478252055c092413b8276050c2924641924e1b2c43a43318b860cc21f9c9850b4e0fca31dc21506221b543ae462f90f621e436385950429072e43c81cb10e518b640e882307f518ae42b8859040918a635f8564894705b40ae89810d2205bc25146278a2e18dc312c411144a15b230dc8570c35188e45988b50429188635f84308c3f119423385288c3b0bb4058802a8c371b042184613880a2774206449d92fa0a0424e460f8d421a3c1c4460d856a0ac22fcc0290162056c01245f7931a11940f08454831f1a8c4c2418d831a275c0c745e7836606dc108402b805605c401245e38a86140a2f0c2fb05fa080a2efc85d10be08122ebc3770c7a0c422cfc85d0b231b642b2458b92fa037c4db80d88b0b01cc06d42c99ae2353416445839a5234ea2c0cd011a3515fe6808d148afb3364677427f84fe330a2bdccaf198513ae6578cc889cf13ac27345799826309a2bbcc13185913c62018bfc89d32f9c5fe44e397ce300a15dc2bb17b105960b28bb489b32e6c5da44c982ca2eba24dcb9b175d0b0e15685911a550ab6156858b1a2d0ab615685851a050ab6156858319e10ab615684f119b50ab613f84e9198909fe24d827f055a0b0c63c449b899232c213fc49b04fe160461f449b88fa15fc614447d886615f460a4433880615ec5ff4403880615e45f44403857615dc5ed42bb85560aec5e242ab82ca0aac5d842378432004c16c823682cb0a6c0b28b9c878f05b44c3815d02e6100c4c043c590860f121bac09b012e10ca113c699044e20a4468892512c10a8e46d859e81170a8c04542c7878e0b1a16bc49b08f9091e24d8374846308c4593824709c62cfa14dc23105360b5c5944223844613622cdc2230b3513b6276859a8bab36446cf45d39b1e367a2e8cd911b39173e6c78d9c8b9b35dc6c245cb9aee360a2e4cd4505a9171e6918d368b83348469b45bf9a4634d22decd211a6916ee67b8d0e8b73333c67245b799a233922dacccf19cd16ce6688ce68b630afc65d4245986609122d7cc35048916b66048c1e8b57302c61045a397c22fca005c00b17a116860058bce846316841188b008b432bf458b42919be20a42160cdef05210ae66f88df4855337bc6fa40a981522ee2137c0a9176d002e054800b177508ee1378b9e8153168415482c1057202a411d8b668b4309bc5d1459d84de2e82148cdf305210f2e6f283ca89b3375426c459b9ba6136227fcdd109fd16666e784fe844736ac11144ed9b52088a272cda509d913166d184c485ab354c16a42d39aa20b4a110cd4f044213946ad42218442359a2c8cd130b1733fc2c2cced0b07335c278ccc109d3132465642bf98fe0afa15ecc7d05790abe63d82ae89cf31dc15644c98586139c2748c7509923212274c4e91925139e2738ca0848b3114122429d98860a72145cc41051513ae61e827e8587160416184eb187613c462544eb89d631622c0cc250aff30442becbfb0af72f942bccbd70aef2f0415dcbad055705945cc429b967a091a0b2c4e302ca0aec1558b5f16760a6a0b2c1651715138e59282d795fa2c4a03cca9100f10a4e547807885230b5c14882931bfd0a461488e0685af0b5c27182931bf9138e1488e048447088c6df84e31b69088e1118dc889db13b46de84e31b6513b61118dc6898b13146dd84e31b6113161118dc485ab0b542728d5e85ab08846b542d385a613946ae42d3844235a2164c2c909ca3562164c2211ac90afe15f82c909923232164c4e919350afe2738ca8857b0af415f84c919150afe2748c98857b139c65342af855e0af42648c88857b13a464b42af89ce3292156c2ad055e132464342af89d23252156c4e71945091612282ad09e2314a156c4eb18c10a7616a829d09e2314214ec4eb18bd0a2e169828b09e2313a145c4eb18b909fe164827f09e2313213fc4eb18b509be13782bf01522d8c157426f82ca2e3a123c247057a0ab414e8b60848f05945c640798516131403c827f048e09bc27644b3806a25f2252cdb711b236e2218c0010e0a1b6c35c4233930e05841194063843201ac03143c388620f0c25244318ffa0e52198c21b086109b6259898c8493001412441078662262a013c97f0062009c0834193930e10d44ed826c832326040c889cd03250e261c4898688af) (q (ReplayFast.packedGroup 6 0xc6211bc00d046d0b3e17982ce808f00f402345458f321512289c3d70c99141643589828a0717b428285130a0519c633889868c371e3430d44d98b3a13622c2c58512f917262f685c88fb31f644c24969925e14b248dc91b0a55259e499852a92cb0f541eb820292c72634253845092c3129c158495f922a26324aec98d0f0e24bc3be42cf87aa0b3a4adcd4105a525663c389330fad0316062820292af1e1c4c6495592fa02cc06d494d8c46165443a49478b1e15022e4c5090c9504161de839a816f02dc4be410392fe040c4d8810482b717242e540478146056c3d9403b8076011c10742638d9e098a4a2cd2d009f195c69e822080930124027820e928717f42fd8204907334941b88d268f87008400f871d12f917566bc8d7b1b1a175427683cb0f860ffc2cc883909c92506351897e854b0a94515855c927f334c4fe8cd48b07160c16444798e0611e2447c88f12f924b64c28bf709f2300460b429b92fa2c4414d492992fa00cc14080d488b70ce4232845a8ca325f41d2897d01621942492c59310e518164c287ad029e0512199c9850a42181419949218f2a1e64102464b8f32148428144f5981a303c27a864b1331247660e8bf7180109b6497826c8eef1ddc32482148ca730343298c0e814302840518202923305dc6bf45378d26231c29b491380ee0d72488c54f0a9a0812484c3410fa119360b4864c920f209440f835c920b20d43e848ff8132025447f898692071a8c2704901922a215447e48ff8d2219742ae48fd90ea288443d48ef8bfe24c448448e58dba1592470c917121106b64c181ab136206b246fc1290502082a46ec7010c51236e02e82e2909f261c11a884f0ce112be41a84ae91a7209440f835891a31b5c3ea48c990aa24bc4844137846a0c8a07dc0fb031204da3c5c4ef19b91a2e1d2833d0d6d07363998123039a08522a2c5450d1517de498853088b3261c24a80b30f150176105805d041d0436086810f132d115e4c6845707be17dc2534457931a119422b845903be0b622fbc2d90bed0a6e118829b0f762c82460c2df0ddd17162a385c509be195245fc46506b11f1e4c18139036606aa368c6cf0f9a1592252c4a51b1a175441c86d084771f145d5898313022e5c0dd823b17662f1a39ec4a50da1172639e85c885931f1c39e82c8898b129426242218e7a08822cec7c50b39139e39f84e6855f1cfc157447d8f8a01e423e8c2c857b1cfc15e45b18e7e16c2137c7c504dd22f63e2823a82cb01e43e2816481531f14054427f80f21f1439f827e89e31f1403c84f088671f1403c8432855b01e439f87c50559132603c87c5099122ee03c87c508fa309a15dc7c500f20aea155c7c500f20aaa14dc7c500f20a6a118c7c500f208c2201c7c500f2100c60145a38016168a276c4a509d9088e25282228b3712942cd44e5894a13922e6c7c70b99172e3e385ca85a71cf416942d58e7a351c16a46578f8e35ca0bbc7c71ae905d60ba81770405194e32b8653042922e610a86230daa229a454c8d9085d223e06e89ab01b51d4636d87509117108c09e8238911324c43bec9150ef9221e4bf80a702052216043821090ff26042b38a21096921ae0d389dd035d21864c5842902e210ba429cc0d04ae303a428c98d0bfe24cc298484f8bfe2612426c51b0fa9212e4c3827703252126311885507cd19fe4c385ff130e11dc3518a270cfd211e42a862310f120e60ea8d9890671b2410a482d80f21f145d582ba90531014503840690430a0406b480b8e0e1ff641a881a81b325f406c89b501b91fee4be8033075e12723fcc325198e32ac65947e1879616641ff87c28fb315ac51484e08f9f0f9c36f83fb11ae22823e6c6f90dfa08123e0c0b304ee12440c945a1908620d420e400b8f8a16843e68ba90f921f0400547cd84de002a3e4c1bb17291f1e6b6885b1add1f165ad80f316b901e603c897c8e7b1cf44be47c39bee0a423e0c23b015100fe01f803b01b51efe05986ee8f7b25f4328874c8f772ce40888b368f7300f441d897e8f6f0e941cd47b592fe15262a285490409067e0e6819f0fa51b3640f86cc8d5b1ab44c2419b838a066c3ed47b3805200923d8c0d1019e14523d6c52502261452357c9850a2e1aba3d4c98702da1e4e14a8266859f0b3c15847918db608123c5c98704f205841a9478189ba260c14a897e8ddb0c4437682148eff0c4410a86c70e651df642a85348e471c8c399432b8656084209fc7d10dea1f6c09f82148ef724cc3bcc5230fa107265de81c9177d1dde6068645181d1dbe5d5849a888b261418884bf088908c65888230852700d406b4079852600d403c47379966331a2eecbbd0bba2efa017c0db005e035a0ddcbbd03762efa28cc73713090ca6175844106521b5c28c82148ed71f9428c87d68ebf2f8c5f54649981a1924607414f8ada053c27047518d7a1592366c6cd02451d360eb81d904051d1e3ab8a350eb11d0e26e87568e7f31c43678c728e7b35241d98d4a8e6f146c3eb81470ad91c9e3ed813f0fa1161e2c385408e4b24cc291826b029e15b2386c6330e191c8e50a87308e43165445a88708c87261431a86428e3f137c18f471d96722cdc38cc119023e0842389c21505d61c4636987dc8e1f05bc4c0470d8c722662385cd1d1a611c2629082048d0f262c17a86868def01042fc42d185a2) (ReplayFast.packedGroup 6 0x13141e584ff05720ffc1484a6f852a09ca362c6c50ec21cc2536c6270c86085245cc4f917f11d56002856e819703fc3aa40b9819a02e406588b8881f1a8c2074947857e362a2f5c5eb128d1f166698cd50ee21f1252bcb971302260c5d581bb14ad1e2e3c58a1094d3331c52d494194d2029c4a04a6b8e9a09ca534c0b701660a3a533c21f04212996129815494c730bc14e4a619b2622dc6ca4a5f978e283252ec95b1a5a246402785d494b733745084a5989ba1d5252bc49b088d29560ef81e10405294e6638c2b051632ca2acc5a7116a165431a8558939b08344e6820e94a3076c6114a4f888e2fb2526c44709d1292627f83fe948732d46634a419a3228fe66e8a111a0928ee12b80050eed1e4e5f6879293f30a2c5f68c2b0f272fdc4968c0113f11cf6615828a80cf019c2a946e78b9e2464373873c8183261c0608792928f16a44a3402b807a028c015428d92e2081426f812c82030a340804a39808e0bc2519c0cf040928be10285e38a3e178a192c325195515f62bd857c8d7b1af4472475183b61d444c24a29868225ba426c7e5109924ae4958998854f28941534a2183ba17fc21a8275130d16460a3831083431b042c841918342064250cc51f12dd27ce0268210935f077c4f948458f0e26ba004c84500110a9e05c80cb140d080610082a6942b02bc05e8a06942702bc05e8595108d159636086db0ac9095e6068257181d281e31188ab07ce1b544fac5a7042927ce094812493df169c1f34697931a0ce434b49c9843a08524d1ca07042909fe13f857c8f8b1db410a473f8dbe16664208523065724e44b742c99b0e362419542c38b320ffa110c9f313de2724110407993e627244f789a305921cfc03c87c5058634ea2eac9f50ba912964fa84a4905b27bc4e4882c8e7b27d439e457d93e615f223ec9c913de11f22ddc9f30b75106e4f9841a82cb27240b2427f939227bc13f44f1939227bc2784433939227bc21942ad93e627bc4e489a3055913264e484c8917727244f788ba857727244f782ba855727241554231939208c2223c9ef088d100e4f789c90805168e4f785a2801727bc0058be117e90f2e4fa83ca87ff27d41ff4a1193e633ca507c9ef17bd28364f78bdc84f727cc67a41b584f606d40ca4a078daa18ec50b87588887110c2924a05908213743784a018dbe22aa4ffc93b12dd27161c889c507311ae631a86b893fb14341c747e193ea166c3f049f998322f8c27449b3936601da4fbc9ef1392132422387c9057515de2bb828a927f24fc65f49f59bbe24ec6f049f399d20cf467549f1980e247212bc25704a608424f7cbd303ba2f52300c98b0832184a0eec1dd130e18044c249ed874e27524f5c9191b1527a6382870704092796459887a8af315e427349e3916623f21cbc39713f60e524edc3bd014e0e4a4eac3bd014e0e5a4e9c9c912fe2c8c3dd82aa93a31f5452187d2880f233420349cf840a24842b249cb868e0e3a14dc29b13932be405b8afa938f0b4c66545f3874a029c1ca45f18be217cc10249c190860ef4372836c937f106420344918922213a4dec16902e20bc24dcc97d021626e24ddc28b182e30aa31ec63d0ab108864d182210f8a1cfc03c82c31a7d0a2e4d1828a89cf268c273429d93460a722d7c9a30b5d09164d1824484ff268c13f47b9890614f23abc04500821ee43ab4461816625f205fc0bf007a009222ec45d08c206e24dcc97d005a162a240c703090126de4208326936b26344a987970a611d7e60d891d09f21d7a4d9c467122e082a4d8c9390a4225ba451cbbd0bca2efa3b8ccd30ee23352450c8a11492228a195c1d51b2d031e6698cd5018e0caa4d7c91511911a3e3478695133126b600282149357254c1d488c89353254c47744a199a6128466a49a78b5215024d2c98d0f4214c24d1cc39050e30da054c0a917562eca4d0c48d133f0ce4377499d8b2e1b2c4cdc871149221ca4cac467122a0d722b7c56f0aea08524c9c5230c09264611a8267031d263e29187ac9313207c412890712f7021c1ac42dd92fa080c34182dc859b0b3415849798bd226124bbc98d05b21a5a4bac97d075e00cc2604973814208da43cc875146221e24b8c5430a8e08120dcc1b9036a265a4b7c7d1147a1f4a4b6c843106a0e624b5c8150dfe0e424a6c49502da09ca49bcb9709b226045e38bc903762ea424d4901926e0022071c6bd01c61592445c79d06591fae27b8d2c879b1fac1e6488980ee082a435c2eb042a1b5c3ed484f930e09dc05984349067245431188471202164c4194821930e03043d447b5981a094c607478f88d6127a343c98b092a1a1a3c6c91f0ac516ae2d58c0517ed195e48b88728b9b207c3c7881a8b9709dc16ac1db04e509a6134855c82ef0b540bb42af85aa172a145c28b055d09be1378bca815302a45e6417782ee173215fc1771b010af615e873f057e32f21a9c2bd19710b4e15e8cb68443088432b40c59a860b4a061c0c301890a1e143897c816b24444c380b506a60a543da477d815e25323a8c98d03ba17da392c295109d134e4be84d109a620844c046638df21d42327c169111519363be898c8c4322244c6460f8e4a2612218c857086110ee21d898a8bdb198c4c5459f8f3a167a2f1c5f30a12178a0abc1570c9d0c66307898685df215c310402b85de00aa179c97d074a)))) (q (q (ReplayFast.packedGroup 6 0x233e2c988b510ed22ee2e282e0914f1cfc4c242c18a461eb449c876b028a188c2c9887105820774302464d87be1932240c6710902206a3b7c15d137d0f2614380d6831f07740c7867084871064121431b89b21dbc506422b8d4608aa041c48f014a0f22040c08101060c6a3d8c8cf08191dde2d285868ee305bc217472988522184304842e826304c44be46bd877a27f2304c1690405172e020861c879305b414a85ca826304c4246878711961af442d807f08920f7c1aa86830b1a24544a986cf0c0e232418383c90c1220d44bf84790a96173235ec13105ea12343c386cf0852103418486079196245440f89531192182430384790e561af4268847c82630bd42468429026211244de842e8263123417a87870d9e132c42183bd12fe261449985ff0a461a8c0a7876b0362181410a80b709aa04c435b83071056232c39441c3837a070c108464d8d060bfa239c86b0c4611ca312c55d143a14ba2daccbf0b7216d46698cd50ee2332c3b682d30eee118e60b829c82b3125c4c5407b80f60564246898a857322ac51288a682b305643c3898c82b301ec0ac8985151a0ae203dc07b1315117e4c2893915050fde1698a9a8403092c0aa41b5815e165450041a392fe1a8c3d841958c4a2612080c69f0ae5032e291856c80f71934065807b020219343c180ca820325f41fb8347020227141d24101930a1cfc4bf407b8c9a032c4c184290846261446c810107fa0f741ef878314ba1e2449c86df0b4e16a403d87cd12fe14344e5884312de1d7428d831082031e1c1a389dd130a08a4202866f08a225f4231845f05f619bc49e8347084e107c4ee8981050206542f0868300c60d043c1873f147a1b7c4bf87d3143608744218101132e06e40d18201036920ee37d89850bd220ea326c98d0f0e26144c6893102b217fc32648658e9a25323eac97d1622274a39dcce104f505664c28983130e262c24a815887030e040a4826a89cf139c27884f90af1188614a8b2082b326044c3815901821cfc4bf45bb8d961caa2bec6fb0e761cca250ccbf09de15f21cfc3a7138908761cf83b90729031e063821d09410fd66bc8a0f1a3a17040ad85ba87430b7c1d0432b8bfe14d215cc98d0bfe1882148c2b9052107b63eb8a350fa906760f688c2816b218c43280b483231bfc20240cb951a262c0ce8983019625f44c083f507fa0f7c1ee815d0d06064425382f103c2018c341819105e2132c4218341130a1b7c19547479272285450383110e8e213607f87308197262c4c1819d151a032c4be464786221b22065c985084610a44c0815d11b22a4436f893914ba08b42d385a9135e296406589390dbe1bfc2f086bd04320814426831111761b22065c613008e28e4178884d1056132c1888a891086032c36441959302065432348b98df21bf455245778aee22e4145483b90761a8c3138a768323260401481910f6529de188863b09ba0c7a0cec98b130610a421188d9033a2612537cd2d0189067637d88350dbe24e452e875d0b4e1d9c18882eb14ed0656094819d0329230e0528a6e915f230c457887a8c030bb43004105814e0412556c8430b992aae1a98cca8a171f942854a91930e0584248490187f626644618876907b254441e89009437118c548441194361042554c62b11ba08121ecc92f06020f62553c50d02091af642b86bc94e7056c5394a758836283c53a4aa5840a18ac2c788729547153c2a689110c561b0636088e4940317a435c86148a8316242a042c188ce245422842a9925e2802153c2a9058102e615380b894b325fc42085230d461f74175813114b124b6496873c8f6325fc29188410f620a32550ca351099282634b8a0907b12a7e504845087930b9408243c5878a022c1e44a6f84f205645374a9d8462126a54dcccb153333845074a979a2215fa54ac33907430e844e243d986720f6251cc0a714720e42549c033074e035a107c46500ee083a548c45f0219194e52d8a110ee215ec3298578951f03140bb4a8d891a262a52ec9390dbe22824b9c21f05c5139e5f18bf709cd16ee6828a5c8b5f004c00a897281c71c0404f80e28923261c0ed8490857b16bc15e4245848a0af22d8c5af0b610f2e12285b085730f2c15c42a987960aa213dc27b0b752a2e13d8d0a941f09ec684426f84de283a054c0a9141d0a76618829c941b2f2450649ab8f2e26aa207c40f130d159642b856483431e140d041b5836a2602544c419119a1b2c1e7477d817a1df2368c09d013e1b4234dc2870d350f8e42d83e28bd721642f545c58dfa1712327c64f130517ee2fd88590b520cc2132c0f304c9016e016810b036e00e402d4a87867217ca542c81f0ff904064bf810d0202265a443c97f021a221a541c5a912051d560f0806b04151c7659c8b370eaa1c72540c339074a1ada481c9850a46240a53fc28704f2157245dc4db0e8d166635187ac80f71b7c2cc406780f6019a273c8bb09cd29766988d1914b927b617283a713da280c4ed4a7d99963382514c301145129ee6888d188d930bac31186c9042911f61d4884484b30ce412c428b88fa0a2a53cc0e9040929de28d87dc91a324e435c82eb11a129d62de8d1d02b634c4539c95b0dcf361c6bc81d50dcd29c622384e287ff13941ff46c98dae1b242b0423b8476283249bc9371419284666f8a1089ff0b8c08143ff8446) (ReplayFast.packedGroup 6 0x23544cc4775930608442f3805703591dce14088888273260c2f38211027206b232bc5970cad1dc64be81b30bce0b8c3b5c073111d1a8635082148e0b01b444744c1922e1e5c46443218d4a0c821ffc1ab045a0eb64c286a30fb10ca64be8281005a1302164cd871afa36241648d9b07fd08fe1948773047d045e4be8073075a045c06a431b8b3a260c5d58bb306351b065f58985180e1d7a12dc28703ba096c2ae4549840a152432a4071808a01c22fbc29b0b3a2ecc52f879289eb08c452b44b99b3213942fb4485892e123425c4105874a0412201c95d108621044bf8a86878713bc4158827162226145cb88bd0152002c4c0898303762eac5d98a5f17e216ac14d8a5717da301c48e85b10b721b7c27b8d110e7e13d44bf8b230f76029c0ce863f0806308c1698c1719961cf46708cb304f6331c2de8a5b02b62a2c2e78d1d1a62256c48c8d8b1b32139411182a7149213146cb8d891af6013c6968d191a0a121419c83c30fb51af6365873101fe0c7c421884112fe2a1a307c9850d46183a35bc78712ba24bc36f872710862a1a32fc98b08460f4c2804577815e22d42bb884887ab262c1ea843a8aef052c43a4433886615da31fc29d0f2506e61e083b9037102fe10185e1017d18c64fa8630899325fc59187bb099118a631f85d6894332ac250460791ce238c45545f78b361f841618159054d0eae1d5897c8bb71b6c31441c9801a0b64037855283832ef45df8983039207022adc3410ab603f22e5c98d0bfe17da2bec98d125e26d229dc98703b2212a28fc6df13fd12ce19c89a4890725f403b828112e9111e382891085170a6c2ce8bb314be126c223879317c60a2c5fb44738f6a1c72194c70d0eea08fa020c2f500810c6637d8a8484db1234371406780ce080a050c317134d019e52a80a100cd0956116826a80e301c411c4145846a0952071c83702890106071804104d90c064be828115250b4620d85bc859717fc42240e381c625f2150c58d10b221ca071c2a112fe038c246802b0596063e0098017031d0a7e1d3829e85970e9c14fc2f1020908f614f823c801324d400442a18e7e26120a2c7ad0289063e1ef872881c725f4071804104d9038e246818f10b60a84465881f0d96090436f80e31196207c3658241130a17ec10288351361063e020826d08520a843c186cb0c0e063c4bf83bd014e10bc4de87b6831f01042a58687031e1a5a150c04104da0a841ee83df0d062a02150c42905421b8c4de842e8543261439f897e82fb1a0c1c841038b2622d425d408190ae1b02020c041131a28b44ae404185ea0a8440a880501020f7c08189bd070e0bc44658041004a12cc2dd85cb12f9040e4be808107be0f7434182f502b2040c1de87b6820725fc39f8984810325f415082f502b2254c50f8815101a2014408842905821a1c217817d01021ca44de8105074e029c365857d045228a4098408185ea26f408283a7077a010c04082f505620b2c16886cb02461b2c1208229060225bc08183290a3e18ac467417d85420bd40ac8429085e26f41608771102220340be4313943208120bec97f02ba287c4a8894b12a605644c286a30a4614943d6822906021f5c30281450fc6197c2c9853b0bb605f2150c2a112fe0ef417a815906260f741ef850d0d7a0e4c4de82f1119602fc18c897c86270bd40ac831306860d143944319896625fc4f683ab0d960f3a189c2a112fe0564371897c8583233420642a192fa0b040ac82a107ba0f7c22486830d6e0e92150c86b058223ac47b88f1129e252417a8159010210a43b88687081a10bc18c82a102b20b0443588eb11ee23c447a80810cb60bd4214842f137a132c421876b08e60c4c158447385ea10a421789bd0996210c3718169081a233443087290d06295403183410f5a11ca150c2f5137a132c421876b02d2057446688bb0d060b4422087e30fbe0a842c9848291770e9435b44738d9611ca435c2c102b202dc43584490d6e0e92435c159016e0bd4214842f137a1adc1d242c192fa056416083dd07be1a0c54044fd924e13f2304c9851286240a160c97d08520bd40ac82c1137a10ba160c42905ea056430488bb0dc6132c11488430602261436581590d46148c2fd886b058101c603881aa917726142fd88ba89fb232c4ce44d789fa287426b43559196163442f835492cf26342ff8966810326fc040826c8383070410849bf81022634516895c89071f7c17584d50905246e4c685f5123506f60df81bd132d1c0e0278a411a5909b64c6878704d90906381824080bf017c10448a790861b34435c32d12e11b3642183bd0c0917262a685c88543048429d886b02d6059c2ed82a10ac626622b5c54b0ad51826466840c8ad717a435184a286970b84517430782e2182212ac22d04710366183830b01b1094612a825104210206040834a82af077c0ab4081891a020218dc31b09ff1f2452f434f9b421392040c2f5114e25fc040807f07be2a9c1a74483890612d2040c08112f912062b5857114562612098c1e100c50206453897f0dc6020c098822900861b3c21482f5077a04143d88081104a0e9c2be86cf060213fc41a8102839b153c2a68aa882071e0c4bf80a70fb625bc3f2834101fa040c11a82e3130a087c2408815039913fe3c1897f014e205c40786cd0fb625bc1758341043e13fa371c2f50dc5)) (q (ReplayFast.packedGroup 6 0x21542968673016e19f44be861f0dde2614498850f0a66130c03b8a2d00ba01342f04653931a215433e85cb1309187e4be86ef074a0bec3de452d8ce615344c6854f062e15f2266c7670e85118640f85ba85e711841794489899a136c09642438082090c4c0442b9af2347c2e388e714e50fb61f6823887a3296c329876d19a50e3628d83cd0fb90e1e18886230b4e22b21bdc04f06532a5c69740fd931603f44c1898512fa261c05984950dbe20d43cb87790f5225fa101c48d03370bd422440fd8e0e254c2a78a2b0f2e202c10186bd01fa1c1c4a9854f14561e5c42a892f104e262c10186bd033617fc4c2419b8a9e202c4be82810e0e01dc41286df106a085c30f85310966262424689070336153c38386df106a026404a80970ea20a3c4c28235081e068c4a083870855066e02e8049042200bc194838b015a25fc253898309be19e420640fd9302171432a897f1306136c3928797125e1b7c41a897d12fe029c21588cb10aa01dc1e880fd06f62474257819b12fa20942338995131225cc23a43878fc20b8a101c97d12a61e5c2a7880b104a1c1c36f8835125e085c04c80950cba03a44c189811316057433c852d131624bc3cb838b015a0e341c38489085e129c298896903ba119c51680770e36080a296c52d10b625f44138077093a0a04016876b0bfe26123b5c61f0a6212cc253844b00ba0132296c50110aa209c24e8281030e14b40ee89250a620bec246840c8a5b01dc10589b308ca14b238dc07f06b11af6383854f008a254c3cb880b106a026404a8097025a1c6c18f89830086068c4c246b78a361f94499878715422562324c98d153e11522bbc9810cba14e216ac27505a915264c5842307a6102a248c98b07ae10ba23ec9bd087d112619c810484bb0a1c12e838888070bb43b74401808a1f1a1e1c97d05c61dac10843558c9226120bac3df08960f74224868306aa25fc0ba85e100d610042a941758f0e05d437d83c288030d044db43c387be0f7434189a086ab0f7c1ee868306aa26843c383550df605d21aac4010f0e0f7c1ee8683122a112c42d848d0dfe178410c81a1040a0d544c08233078626a44c243c3891a112c1ef83dd0d0610042f0821905ea1e1c37f885b05fa06841028355130208cc1e9847d1292253c4978d39075232fc1768cab1b421b2c48a88af03aa361c6bc86b70aee0c4436483c30d7910063c383df07ba1a0c2258449091a085c25385490aa60d044c28401012a025c3e6440182ea10042488327106a100a2a4c21700d6129a21ac311063d05d6224844b07be0f743418175091a216c21c8549130208cc1d2843507211526365891509fa232c43983a500d603cc1c8820b04ee261c21ac5490a9e21920bac3df07ba1a0c2258449091a080c10b8787074a21944c3817504ee10d2432c39112a6176c23e454987220e6c4a98aac862b210c18a836487a30d041e8426f84de2ef405488bd172e2e544f08bbe88f7261449e847a809b01344be443381662192172c4790a910a2e219828a853f0b9414f45f78f062a8a072c3bd10861b7c1b2402781ca009a050c097014102fe18380be85770aec2fb47298e52262a0dac0cd03690e3e37d86ff146a0e3a314c83513e507fe0ff8628839307840e445db90ae176a3c4c8571175063e0c7898a86331e0c18c422b845625fa3b7c76f1315090e17382428def28244c646018c02262a20ac98d082a113a294c98d0a6629142944425884a2632208c985082215ca2adc2350ab5135e26b897e854b0a944c342f785ee1bda312c625130d178e3c485e28917122c692496992d2263251cc48d05da2a52226c099013e2634497844c946b12344c5401d803a00640e041a383460812517c03501ad28b6233891700ee237a515c783150910364c5842f13b210320c6c18d130128a642a89170c5d28960628d2d1a5e13dc67e857e943f0c1c21f419b908e188c497859311fa066c10a477992721de250ec21f0a21249652a8924943724bc3ed44058dfe101250cc98d14aa1a5a50ac5e11341280617a89be8f1f105c3c745e5829229e225ac5e5096927ce421884109520e5a370c9f301b5122e69388390dc10eee24583bb073127fe0e787d293fb0d043e949f582ba26023dfc4950f7d127e2fa89170a6503b607680e0856b0ad41ac44878bfe261c24a8161144103c6367872e81df121c24f4027821203b407880ef01d6009a4bdc97b06b901361d2806d059a223c1ae804d110916160848584859b0e94036835885670acc16649d78a361f4a432c27710c90b3e15a82ce93ab119419c835893a71b3c1af41a7828a275c0d349cb9272146c4b749bf874a2752428c851131926d605b87fa8a2b1454088856892cf26344a9879710a3259c5258850934b177c4c6499d8bea25d648b853492c3119c195493592c2080a492c5cb1309247641a892f0dbe1e5c393432b931a24c4195483d8d46235c41e4367924a0d9c43d48f1930a1c342f4819491cf29ec69948e588ce11942994405919a10123f0c7e10412018402b850491c7076c232805c804f01541918027042123863f687f5133122ee35f88e4892317fc248488981662a02435c4f719f921862c68aa88bef17dc39e43d1906a0f42422c07712f910ae484842a905734bc02748278bea2382255c2e309551f8602980590a090cb641b832c8faf) (q (ReplayFast.packedGroup 6 0x294a14ec781130d0a2e46688cb1a4a09d41ae8981172e08ec07f83a506f205740dd84a517e208545878d39115e26346e585ab000a0a6c1fc83e9122e295c2f38be30f261f0c360829d0b620b4c2dc8ccb083633842de8a0f02b63474698895b12320a0c0278d2d1a32341452d8cc719661cf414586211845093e2f08965060e1ba439980450c9e08d410d89fb113a197c1278877042a1afc3c08205130e26142fe852109c11cce36f875c8a7f1e3c29f46e986220c7c26d80cf0c76197c37644879136227c3ae42cd88ce1b3c166897c87d7085423a856084f309e41f543578bfe0db4270869f11c109d6233806f0301082e48b864883030d741ad83ab0d9e1cc2061c6df06ae03cc37f82f513060c442ea83a3063e011417d875d113a226c06184db01fe13744bf8b23090e0864399898105da0bd42778cbf175609bc005823106362fc42d58cab130a2fdc602875f0b6216e405d821913060bec17e89fb0dfe057409c86730302081441082750b1a21b46118a5719fa298c3c9841b05a629f410c82050b1e260c0ae80f31af20bb417a84ef197e32ac37f898718461cf46598cc714b62a2c2df886d19fa341468f88e7055e250c03786e91306057421189fb04151ba618e8d3912b624643748d2d1a223462374c98302ba08646d080f3084627ec10289430b1e01bc105888c890f1784183821b0a26193c0c081dd130a08d4374820481870bd437f83110eba0e8c10a86c70ac208541ab831105fa260c21186ff05ea175436389e5119a27ec4f1898102ba102c4b2831f008a0f5c1f484a5113622744c682fb130a030c1a087cb09f610944c340c3846a138419f84870186261a399c58d0e6509d614a827483031e240c0859f10f6107c4c6420b8cde129423283c504160fc40bd81aa911b372c18e82831a72013a436c1a10d62250c20f895c8e6723f4368c6bf04090d5e37f82f505da0c442ea83a3063e011417e846710de21b4397873312fa033c07f83ab042a18ec36a889d0ac21eac03b8357067211d41ae4357931a11d44ca83570f420b7c368821b0c9e081411a83328bab225c449875c894b262c0ae854887472234441875c820326140ff810106ed0a0e6bc8d7b0baa056425240ef88d60a0c1d180ee82730574011801f0036108c09c49e19316123430049cf892a213a320c58f0c8102664c08099012a232c26885768c8b19144c2491b931a1e1c48d46a7868e1e1c228400991ae1a9c4a880088973246425c43af875e0ad2070c10b005a038235ec6bd130d032e49980ca88670a542194821930e125441049bd8d82298a267c4cf0e5924de50e848a917722ec6924905819e09322dbc6df12090f6e42a882682af0f6c0ab41b3836604ac532417d874a05f22d9c5b30b6e24fc66545d798362fdc60241e5853624dc52b81e48ad3262c21482f889370a6c24d446f8a4621042b441ff8eca1d8c0ff846f0bad26de37f84348cab24ec32a49b388be2482459c6c7116624920fcc5e1099506360fc81f5031907ae53181db184507960ed8c2313f107460f581d103ca2662354c8550af9111e2a6854f088e1aa20b5c06d0aa505360a6816b07cd14564be851501b526a66028c1a934732fc2778a6892e717ec4c0470791461c1a471ccab05a6238a4b4c93b14d90b9e173898a91c735e465f84ef199616e447145338bfe14ca1f6c46700ee0d621f4c3e907d90b9e21482e70edd22ae42d88d907d222aa4acc62305712556059897c8a5b1374296493d88ce114234cc7970f361a6232ac22d1205169608d875c81c725fc351852301c50aa629188370361053e41b8778829726143518523029d047e08f80d4817b22d405e80af125e215442482a90296197c42345418b4a150223cc20508f219522c4c58910ed0ad603b84650569249643d8a2310ed241e466862e91c7338453a48bb91c2349a457c8d9081522264c285ff120509464658870849b025404b89e9106a1d4a125c251049a094412581ee849b07bc12682108e1f1034387842e90cb165c2bb483b891a15221e8ccc714b60f4466a44b99b16174425c478f944e14f20f1c75303c61d6a1d8c3b10f1d202e4bf884104551f9652a83dd04511f1e1d282928f831d3442747bd8a361f943ee476d8c4e190c22289a28ed7261441d86a30c850be64c582f9085d0cb6291893906591d0e4bf8523106e1a8c2a585248e0f17744e481c08d7b076c3e046a9840a1b644e7467d931612341ef82ed0c2519ce28880030915197e46688d9081514a6294898c807f00fc4c146578d5a0c4220ac93b1266105232ac9210f11194e18b857c8c3f01dc47145298bbe245c29444c3874a0f0a023c2fd008d109e37f843e883f233432f43c587a6116a16ac8cb0cad0a5e00285e684f328c4398427584ea29aa139c2fd05bd07be20f8427132d02361dc839d072d00fe2618673016e0b542a585470a86117c4be82050c3e00fc16a84c3130a19cc49c8903045a05841ef89ae807f194c000897d04f2123c0b085e105fa07bc0ce8273052e0d140f7897d074a08dc03686a9007e2554042808d0789194e16a80b70986152c4be848f133d187e247888885ab02dc261848f02c225fc14a82d48a5b1d9c18f450f87be0bc2261c275131a2154339867d0986119c29989311309130e05b84c312fa0e9401780768987263424a86530f42) (ReplayFast.packedGroup 6 0x2dc2a5879712fe209c03b846513aa0a04447835d010e236a037ca81142a086c1ef82ff02be0f6c457837f01a60d9201fc03f0596261201fc03f00de1e5c2a7854d10aa1b7c1808861039a19741d489a7130901be01f807710aa262c24680f9016e267c50a83a506721bfc17682fb07be0e54314846503be27541ae845b0d9e021c044808f0606233c1318475058a01bc12388ed06e6278c4e4403f87d2260442a898b01f202dc01f8097013e086c50a89ab123a1bec2338077074a1274014803505b20ebc1f6876706221b3c3118588807f13bc6558b97117a02a4005898b130200fc6118cfd1b4207546bc86df091a03e468880b707d61e843cb879d11da1a2c07d837f1a7228544b88cbf01a60e944bf8b2316221f5431487bb09ea0594506831f17da2fc44c18bab0ece27c42d581bb0576298c2d88353196616e40d48cc70836283c52d8d1d1a0a171c68c88e702b6256c48c85d105fe284c2888d2d009e35ec6c68d9909ca088c1488a49098a365c6c481571b0d0fae42a898b01f224bc05b8827039a285417fc07708ca0bfa1f4c9b513010bfe0ef88de82eb0bb417f40f987d224bc05b80f90dfe267c3cb81e1046e0d042db40f981f220d40ba433f8f6a19ca0bac6df01f21e5c006801305b224bc05b87d1068204c207cc00d00260b6405b80f9068204c207cc985001a004c16c83a513160fa405b8a810c521b7c460806d043224bc44587d3064e03e4006801305b20e944c583e9016e2a0431486df125e1f4c3e889850bfe230410c85a9067e15c433381470142054c18880c3063e05d43ae40f9840a03e406880d3063e1d9c1f585a708ea11941ae43eb930a17fc19f85710cb2051c25f831102a6059c32284650cde27342b343e9891a262a1f2c69f11e10f8e10482530ae50ebe397872d0d9e234a1d1c5810fd50dd64bf89710b310d9e4c6878712661092099c12702660f7c092432999fa1604194435f930e02943d4435b922e2154514821514621df21a8c97d0d061c120c4c85703420624331433b8b4a1d4a198c9850bd21a8c313431b8376260a180c6fb0f46176a163c7a113190a7652d8a11127e15ea00ec01d114628ea145c3af14a909e64c583c70d0906064c6879f10a103c64be806b060101be36f8437130901a614e828b05ea030c37f8311063e05d414e834505160bd451b88d901861bfc176898306220c7c02289fb058e01a437f85db0432033c07f82050c460dd44c24069930a24c403489310dfe0bb417a831f04f20eac2ed8345043228dc4fd84db09ba08144bf85fb1302057403780f105b901a610a82750dda2124002824913022334116847502ba22bc03481aa82eb23ec476885513060bb437f817502ba26040c083310b1a220443c418184320604067837e8303232c18882750e5e136c368417593060d1403788d9008a0bb418889fb0dfe26140ba80cf01fe188c1ba837e82eb09e40ba83ab1002060400184db09ba25fc05d839707720f041bf85a90bf6260418d8345130608d402a832308ba013218dc351068203c42a94181946e0bb418889fb0dfe085437682490cbe11d421c818081e310f422583590cbe03c216ec0bb1212154a034c4390bce01a40c042cd8cbe21ea163c6ff05da0c444fd817501fe1b220bac6b1119a232c4be898102ea0574457429d931a0a2c10c801305ea368451b88d901861bfc1768bab04de002c4c18311063e32ac17e89fb05be0a7426d80ff09ba044c13c897f16462ce41d580bb04620c6c5f885ab058e33f416e897d162201b44fb8bed13e216c419d88011a720e5c688837f130a17ec16689811a4a0574447836b004d0cee17686ff0bb608144c2898d10aa0dd4195886706750d5e497899c867721a439742dd85ea1bfc18f84dd17562c8c118831b1306349c4fd82ed05ea28dc4c686ff063e03fc13c84dd058e33f4137800b17e216ac0898b39164636846558b1113ee2fb44f885b105ba200469c8d1105990b7650d898c859b372c31f88e2858f1e9c3d78a1a853b0c4436482ed062228dc10a824908ea1b1c002862300260bf416f898d10aa23644c1804505f627ec37f829d130205744c2893106ea212411681ab0bce01a4166898d0dfe0b1c131835b06be119c1d5832b0e62033c1bf42cd87ca0f8c457865f02fe05ec3bf83ab05b90a764658723075625f4036899506cd0a2e4c3898302da07644e7897c84eb232c376424f8a461f4a061c6ff05ea0bb41888487130617541d1831f05f60bf44fd80c3049e1bfc17a82ed062217541d180c310f2121c18f833b0516136c06782150c7609e436386d50ac21eac23a827485171bfc17a83110baa0e8c061887908ce27ec1458915131a0784324428b8dfe0bd41768311063e0e8c2ea80c30dbe1d746888da110f2119c6bc8bab04de002c4c1804509de32fc65589fb19fa01bc166887705161bfc17a8311063e0e8c2ea80c30dbe1d7446a88d7113a368443c8983008a27ec43b88cd119626040ae84a5115e26341f483eb000613744bf8b230462261414e8bab04de002c18d8bf10b5602ec67e8d1105ea1b7c10c801305da13bc65f8cab0dfe245c48785ff17c61b042d885b908360d5c1a081c909f6372c2be8c231a72298c1698ccb19c20fd44c1836b06e21f2c10885db027225cc10243f59a4e1f6c1bf88e90bf60fd452b8a5b0f26))))) (q (q (q (ReplayFast.packedGroup 6 0x190a282c045045a141224ec62b127217f424e460d91b210a43ae46038f2a0fe22fec5a907cd17b626c87c9149d176e367813e898317d44a984c083f707ec49545d985ea13822eaccfd1531114e52d856683cf1b7c07c890d0c72059c22981e713ae08522ddc91f02cd16ce3418a808a3f0d0428f423d88e20f0411e450d955614321dbccb3076d0d2e26f834a8b3f293c53845998c2e18643e8453d822a03fc29e43b78ac20eda2b9c6cf13a9158e0c785688933263442a84988aa7347c14c44098d02282c20440cd819a0d6a22ac6f908a9149e68884f71a3234c46968a8e8a1b2a643fc857289d72f8c13a43298652013a25cc47108da265a14cc581065234cc06282af097104fe03b88be81bf25f414c80df027e00d42dd44e585762f8c36044e1931610a4206418f93160bd40c744cf9966154a25ac98d14aa1bda24ec20512421b7446e447792a611da220c7db088225f4421883512fe17ca249c3a50c5210dc379875b0f5e2132247c5e1143d0eae1d58392813f21043bc409d813a027c3e68454890f32d427543a3919e11d2194c3a306510bde351898e80cb010417b898080bf019402f420b88ce082a240c98704e2277c29344558d7e167a0b9c173130503462b680d10ae10e7e176839e87e31eec0b2824d14c6118c0f58c231802230c5ca84d8875f12341d743ef815a23021dbca990ae624fc66341458ada051424043af9316178421f437392fa0e9424e43058622133c1db429b853628345d5849a85d3119c48b845480df20d403742cf80ee1f1a159c4d509690ac62bc81c1149909d6538826f0b11096e1ae802f1109093652f87c9046108a61d2897c83d320bc40e881a83a729343e484e882af26044658372828f262c0a38855131a0bec17e848d10b628620a3c14702ae14844c24157931621544c6848d10b6055c211898282af103442b885903a6262c42a898d091a216c4c18689130e244421781690c5607a44bf824d13021ec43878217028e08a450c8977059e0fbc158860d05662614412880510061b3c181851b04b6055c268884504ea00bc2438a66859f085c1148a1907de0ac430686cf048109364c58855131a11f44c141e9828e148c4c241d3930a051c0f481470a4625fc0e9898283d3148431541d3842e262c42a898d091a051c1a0885b08fa10ec21f8613138a26040b488cd075608a41f781d3056224d42868a5500c625f20e9c6cf060a13441e741678ac61fcc3f78214828f262c42a898d091a215442d8147130e26340ed8696828f051c4bf88551132225437b81dd1205051e4c58855131a051c2468167067227141d2897c82cf262c17e82fb10aa2634246885b1431051e42a898d1316051c4c3848f112a216c34c85b682a7126c5264147828e262c42a898d112a16dc3cd8465091a19220a3c5b30c56085c42c89e9130a22540ee889909c21a9411a85711306215c4888599131621544c688971126216c2db89d1106a1e6c0a381e903c2077c0ed89e714aa09340ae8173130212241d782e9059e1834482875d07de067c0e984e5042a124c0b381530aba0724462868e86e713441b943af9302211426888cb075e09d40a8869503fd093642a898d03be07844c1898b112e224c42d824d091a15a2126c217131a0934022823907e2123427245b3912a16722d2c8350f321f722cec7990b6d16664c58423130516265fb8a4c8b0b22d42ec863c88ef261c2a584768afb261c01f85ff051d15ee6008462846308c45068bab15390c6e26c8a4f06362e52180c5a30601091629f85410b560aec1224165859605922b9cce3141d159e6718a8a84f7338c13d435386a616ca2b0c35319990b4e16985b28aa70b4c666426f98321cf2005c26f001502a60548bee8a8302a45f8453f8152002a271c82d09c513a641684e889b320b45f6429b8536136229bc29b0b3908c611884d889f718d44684351802a0d42127c843049d13d6329898c88fb280c23e43c5891a0f12272c7e5131904ce0b48132898b273c4c3449f8d52263224cc49f13190fb648a83ec890f16144be4443924614da1d8c2850761100e201898a887b26744c640a18c06028221cc44312fd04e609c8982880b21642a0425d816e097218ac8d906290fe637c85da81031e1404043f5868216da1f5c7010f2a1e221f4c6fb0ff90f6e42a832a86e726043488864860316ac180424594c60912180c9bd04890b2e118859c857726145fb84f91351091e4bf8b230f760592111c22f0725072629f898083531b7c50d41a7808227d20abc0a712f904fe4be83b301b504d617a89da807f00fc4be40fb8026072207cc377133223543ae40d1930608d411681a6812f0e9c176839280df0cec09f403f81f2262c01f895300de086c05b8a1480df00fc47b86610cee1b7c4c580f9125e01bc04b87d10e4e04d407d86ff0bc20bd43c4820501a2034c18f87670ec20c441ad82ff02a103ee01f89531316123405b899e812f00fc4a9898b091a210c420897f150d01be01f8953131612340378843108225fc543406f931600fc4a980f9016e2854497803f11ee262c475898307be1b7c39388cd091a05a44578499080a20ec05e86f50676085201fc98b007e2334246806f089619bc2f6406f931600fc46688550dbe123407c892f016e01bc165898480df0e9419c8629119626040378339074a) (ReplayFast.packedGroup 6 0x51627e8980821b1b7c365881f0df61cd4398860d1196100c4c040d3874a0ce4314818912721b7c365892713361c842c782eb069625fc51c89c50882272c37f87a7060a0b82068c3a5067218a40c4898512721b7c3658927008a207c3c185c90df6142c31184fd0c6a26041a585f71552057431f897f0632033c4a58951151206dc20584a700da0b7205ec9850bd2146c31b814480e70f741ef83fd02f901a64c285e901a625f41d2833900e21b7c314893900e625fc053826d0be6271410e83c10dfe043403488d90c1a297419d87610b4e0854356851b046a1f4c28287f708ba244a034ccfd09de0ce4069897d00e625fc1368cbf147232ac5fb898509f22c44591853700e22eac5d9824d0a8213243dd85ed13e20fc44e38a990a7e16b42d88c010b6a106c1d289c505fa17cc49c85e91a7201140ae88c3184624b46598cc714b63414114818500d2245c42a84db0a022334068406982ba0e9419c897f138a1bfc053826d130a24e431486df0bd234e40228185122e215404e8501017a233406880ab067601a450a821b0415043667e84ef0672034c4be807312fe09b465f8a3919562fdc4c284f916222c8c29b807117562ecc126854109921eec2f689f107e2271c54c853f0b5a16c460085b508360e943148d3913022e5434885970bf602640868cb3198e296c68282451b9a36842154245813a082a114c97d014e0e941ef84a706a203ac11b420b8e120f820c2cdcd1b4210aa039c071130a2eac49c897d074a0ce431486df0a6e14fc27c8bf70b5a17a40698d3919fa011426f84dd0662117c35185230296188c53685110d8e06144c08b97047606ec039849b0a82293c45582bb1802278423182bd041501ce36f89850d4617a449c814b088a29b412487f1000a148c4be83a5067205741ff85e700e611941ae41858662188c4658597030a245c42a887c830b0614128885b1279082e0ae8da11a220f846e688e304520bd442d850281a7034c40689511296204437d8071036e2614069881105de09e403880d310220bbc4a9880509de011410589850dbe053a105cbab19fa100c655897d067225fc3208cbf1646261427c8b1117ee14dc123824d0a820aec1f889c71532230c61182450b72106c3dd81bb1af237346d083a503aa361c2648a4f125a082c6598cc714b6341468f85c7053212842738b971196176c120427993021a442cb85fb0132061c10241b7885223644c285e90dbe24e452e860d0676169c3b286f10d5a1a7c1c64187927214842ce40d38df601c44be88350dbe061c06988d913ba18340db42698c5a110c1fd41b78ec61d8436f86fb106a0cec30189850bd224e452e86b90ed6169c2d4897f0de2244405386ad0d3e1a940a0809501d2055c53f82690d260fec2dd83768283248422840d3962214dc29f897d036e091c591824d0a8216ac4bf87bb014e01c40c38cbf098235e46e686031b4213bc67e81d51b0e26145fb82bb09f217a41f88bab057a13242dc85ed0836050404a80e901a6136c0ab8a7f0376100c46189b91956308c47f8937138e24b45cb8a99196613c427385bf07a2128413c414199fa13bc4be8071030e32fc5888537036e091c591824d0a820aec29f85ab130a13e44bf8bf707e20af42dc841b0f762eac26485ed127217a426086030dbe011410589810d22232c2cb85fb0a7a244410283c70a42192c2d2814501ce18440a0899a84f334142a9420b930a2fdc4be87bb197e35e46e68da1067233f40ea8d87162206ec31f8403118632ac61189c7125a2a646598cc714b6341468f85c7053212842738b970bf60814232821912c506de4be81870c06137c2f881b58012152c4c289b30d46148c49c83e90ed6208c40e88d511e1061e301833908520bd4320897f09be13742a585f1078e09e4203885b030b261419885e90d460ba2003c68d0d3e18cc003417b8906128208bc8cd0a910346459862f0d720342086cb11053625f43dd84d9125a020c6114071821a262c4be811700e2261208bc9810d22232c2cb853d013226141d2833907a618a42cb88cb0d221b2c4938873082a249c23286970d4e177c37985090369043619c820b12fa04344c2898b12fa0ce41d2811713021a4431485970132232c29e83d3082a082c4bc804502f625fc053818510be1bda0c2c98b12fa0ce41d2862907a610544bc84230dee23d442e88f90bbe086429081b1030a1ae40b48144830b262c4bc83af030a2852086c10d00e22612086c3a51302232c2cb887300ee15ca038c0710219061648883c682f71a8c291814b0d5e085436386d313fe21c2092c0b71501045e038810d878a262a038c98b08460f4c20682fb094a105c209815d082a25e44be83a508da11c4038897f014e0434447806d091e04f40928185030e162a038c0450d46148c32a84dd029601c420086af07fe085425c81b702fe05ec00281170421034628d80d08c830bd4082463f85fa17e231ec7ff0e6118ee25385e10bf118d642c86408c4f263442a837f06ad18064c289310ed9176617a841c8ac7011411681aa8a0702e445988cd0d011146281820485d318bc459896905d10d8614e8d04845336842ec860111c506466e68da1067233f44658229116611941b0885b112211442b1875d03d6064415e830911c5033605780cc8c432ecc12646199176238a2fec9851272)) (q (ReplayFast.packedGroup 6 0x78c3b181b50202062c42d83e70b4e06c428d81710719062e4c28967006e1b7c0a78679008e103417d8a18828326144c086910b2e02640a04101863e261436f81e3031619e41e9823d087612941be8413082e1b7c4c289390bd20c7c1b2823f113a04042088571044a08d41a08886829f053c4bf41eb808a06120f2ccb3134634120e5c54b0d4619c20bdcb1109ce05ea0dbc92d03ca230c61141b59162220408041b1906a1bec21a41ab83560c8c11682350fb1067e4c084d50d6504be4c084d5025d064641b8184831b14843e8418b927217a435185230662052c25e88f0830b25fc2a5822a82e707ec3e7417187ca26120b5c98517ee13e42bd4145919a102a092c231149e2eac54e411b995632fc27783f68227252c08d41078d96249c203819b0e421a82075c6a506ed03a62d3858480431774451818c8033008400f801912fa029c2614073997e2aac03940d1996a331c3c540cd89de09fa05ccc0f0c8a3032038c0ab015e1f12003c97d006e26342fa8007019a1e844c5817302ba05b44c086910f0e01c452280d10c4a23cc05c80eb142e03a2075c5550aae128a05cc3a5017103a626f86df07c21f4c3bb847481a3033401b898d12fa001c4c5815d130203441d2807702e61a442cb81690f4225fc05389c50be617844658539006a0a4c06e80eb03ea05aa068c7971319033601b80c5931a21541ab40b980ee274c16a407389de2a62003c985000e1a8c01b898d122e17d426e84df142e01cc30789330a461ab410a86d303620db4479837f038a073c2c7887480f70f6c4c64073800e137c4c280370171001e4c28037131a25f44bf800700e61e844c58967014e0ef417a841d1342125c428407393161902003c985006e263448b80c512fa25fc0538b110a6e091c0688541057614fc5fb898509f216b401b898d122e17d40dd80731a720e94688893300f633f44c58007006e25fc039897d014e262c4c2898d12660e9448b8045084602f442a832b019a1e8437786290185001e24c885506561b7c5d5894f12921e84264839f12d618a45278cab180216c4231800711b2183415c833b0ec60e1c1fd869f0d59001e4be83a5006e262c4c68917130a215419587a10c52029c499849912d625244a786df1b42372c02280bd01d2044c08a833b000e235430c40e99092169c2b18215000a1dc2062c98110aa0cac2fd879f0f3a055c31340b9931a17d40c0852880f700dc4c685f512b901ce4c2803712cd01a64c68931093100de062898b00d207744be89850d4601cc01b842905ea063c092842f07ba16ca01bc073018a2614351898b00d207744be84dd09be03a41988623006e05a40b9815d02e2128c2f58981016e150c2aa89710b2e05d4315819507e61b6c0c280b90c661ae418886c711961dfc46a88d7036a092201bc0c501d20cc44c284f90a6e2eac5d980d10a8201a42eb853f17ee16b408382bd142e13740398d390d46077429186df127217f41d68a6d0a2200dc39f8984806f33f40c58d110fa6067c23a81451a220ce419881dd130a1a8c536862309f215042eb8d390a7e2fdc2d6898b05b601ec01b8191130104962518124836b074443e418b8896245c42a8931140e241c45740e9930a03140348a1700e61a8c4c581dd12fa148c07484a3016e0cc41f980c3133d03a64c580690cde10fa068c4ff053501ce06284dd00d20774062898b130a15ac022818b085224e429183ad045a08e412f86a308be20dc2a58a6d0dae01cc17380d080e71b1c0cd86ff0ef201cc0cf80e9019e18f4147419b885e101c42d88b2831b26b40e0418b818a285c26f84dd130a1a8c03481dd107a0cc437d8523136624e40da85fd140a06545368711129623543f4870c830b1d143a58958828b36846e688e2818b25f4034897f018a029c4c5866f134103164be80c512fe262c0cd40c5930a03143488597028a25f44bf8069018a262c02280a703be078433783730c76062c30941458132050641a85fb0dbe24e449087d10a422aa2086c1df05b20a2a062ccbf162214dc591897d048e09342a082bb0a7e16ac03481eb057a261427c8bf712fe1eec6d0898b03ba01144c08b9703ca06ec0ae8353155620d4277873b018a33f454c80a703aa13046e68bab021a32d46638a5b1a0a347c2e38145130a24e44c5843f08460df405e8141018505166c38145090625fa0a2c4a11af20a620a0c5fd0ab6039a062ccbf00d22c8c588897d0a6e091c1268541057607ac0f28aab0a7e16ac15e835309de1cec4c081bb172e261427c8bf712fe1eec6d084f7028213045d58dcd021a32d46638a5b0ace16fc0628981131600cc20c818c818b12846838d1f1a6234442938d191a5a0314373414193160574337843e8237208c221410d89e229442bc41078a82175c0f540b981721ae435185e9066206544ac851d0f21034e17b897e81a3262c21489810b2e1a444c283310bd21a8c49c85230bf615ac3118a6d032a041c465885b0396249430886bb0a8a28cc2bb407b93c222ac20140739242148c49c832d0552050435c863080e3045407f887e80d3262c034807112fa261449c86df0d960ce41d2862900e602bc08d80ff09ba25fc320810d1472271437f84930f4e1cc2039c14501a20ce44c289390d96249c022815d00f6216c039877d017a191a03dc98509fa034c466807b0a01) (q (ReplayFast.packedGroup 6 0x15fc1b582b10941027e36f809e804f08c43e4802682cb11d4257415781de0a9a099cd7b0265053e65f84ef0b71053636c877a828f32ac0f24145855a34bc1104141857e174209cc2bf1b1904d648c85d0826724646c6412d9a3e34ca092cd1d0b81048629f85ac823b14fc2d541138b4616aa083cdcb09d904066e5859a81df372c16140eb9b9a13b2074cdcd0b35039e6e682c2804b004400683070d021d5c01240e591b21022062c01307dd02f61598980814311f44c5409b88ee261a036c59301d101a6414898a80cb077c0994037806e138a031c41701dd016e04d80a0809f1434039403785361362003c0071315009e0b28a5e8017009c3db4007930a018c003848d00d1001e03189850bd2002c493804f006e0bd421481a70d96016c4bf85230d46178c0328407000e0cc422f81951336182c45c86a30bd202040838971103e0ecc2af8955044501964bf8157000e064202dc00b006e01044c08065034e10a417a898500c6013c05383bd008624e405e805b0a0e041c17a838f0a1e138202dc06504860f7c14f4037930a018c005804f006e053a027c98d1266246a01bc0a70016018c4c28037009e1b2c02d806d018a1bfc4cf40c5818a26140058037009e016c03186cb00da039c027815d001600dc02d83a5067203d446386df130a24e42f483a506722a1c314896f062a03943ad814511ae06d409c885b0c2e0f9a073c9270dbe0e9419c86290eb61c8418840c58dbe0e9419c8629139501b64938783103e142c49c85c9063206c42a785590c56053202dc6cb02ba1b7c493814707a6109c096875301ca20d4543404f8dbe002c4938063130a17a44c086910b2e17ec0c488cb044e026410282e10a42142430a863909f626c426a883f10621ee2005c063130a002c17a804f12fe1a8c003806903220492027c2f5074a04d4224896680170e9403189850bd224e40348037067218a40b983a500c6261403483390c5200dc36f85e9024205741b280f511ae0c7c3b38763097e04e434f811d02e2002c134804f0a9e153424e404f80c626140348037063e1d8c36f836511ae17a409c869f023a12fc3b3815d1272044c134810101d6059c3c685950ab2039c0a687cb10b6206c32f871510e1002e4c285e900c601a4090815d006e0ce41d2862902821b7c1b280f5063e1d9c25f876311ae04e434f811d02e2361c67e80c5172e22f411d8541057606ec5d586a316462a74527816b023632ac0db8cb31346341468f88e70ed2016c49b84ef197e13e45fb800b0b5a16c42dc841b0b7e368402380a70f76075469c806d12b6344417d81771a3206746968c23009e0afc2e88d8b0592160c0bd857e82e725fc0c2880b0662052c05b89b7134105c64c28939028e227420f85710a3618ba0a0c15d0dbe0bb41cf84190d021bec3a94121874a018c4c28069067200dc4c080c501eb1bfc37d89c4818b1b7c314836511ae232c2cb89850bd20c7c3b181390d3e047409f86cf133501b64e2899f067a2142031c98500c625fc35189390282125c1d2806d05ea001c092898d018a03d43d0822f073101b61d28985127217a4031897f0296117c29183310282125c36f8841061e001c40580b70cee151c4b5862700da04820abc06505ea090c1ee864c829f1cfc4bf4125874a0ce44cf8399016e08ba031c9850282125c2f4806312ba049417a86e300ca0d141a1850f0e51049624b89850bd2018c4ae8037024904b644182cc824b1b7c4c285e912ba029c24b83a5067225ac31481890eb626c44e5876702720cd4334866b080a081403b84d30259018e05389851272050424b85e9074a04d436f8063000e053c4c284f917ee050424b83a5026a018c5d5800b0b5a001c36f8d1119fa029c69c85e914720ce45438cab12d618a4072875b03c607cc3b181390cda1a8c34f8c2316460f2c1658bb3049a150415d812510aa252447b859902e504966e68da10dbe125c00383a5067218a4053896b0eb61d8c3b487670cd2196c336869f1846298c08e812500b624dc471414f931a031442a894f12921e844b586290eb60d943b38763027206d434f83e70b4e079a09cc985127217f432b41259302165c46585390e2e266a08ec91f124603e2031c141092e0e9405389850bd204744c680c50f421bbc31481710d462c8c4c284f917ee0b2c29f85ad0282125c1d28135023a263406287a1073e13bc655879d0f3e36846e58423028e32fc6888cfd127234e411a86690cda17ac6118bab0c4e0f2c5d981570b7209340dd815d0272106c2a084c71af20aec2458a630b7a046c0ad8d1d1a62256c48c8283009e34b468c8d05134632cc4968125172e053c0314171930a24e42fe86ad0185053e36782d4823b050424b83a5026a029c4c289390bd20ce4543899f006e25ac31480e505fa0bec18f889d0ece1d8425f85710a360d6c25a40f5931a02dc2a185470d1603d2036c97f130a202c2a180b71082148c26b86a30bd21abc22283350eb604742ba86d9051a223c10d806d142903d62ef843c80c701dc1d8815d074a029c21185f30dde0d640fe820708d2144c0dc85e100c60d0407a81aa825f216c21741219302232c2cb8691006e1a8c19a8121025e19dc2374141892e2614406896712a62544408894b102a00dc0a0818505ea11220a0c98512ce00dc49c85e90dbe053c0a0831f06ca) (ReplayFast.packedGroup 6 0x146c0ca869f079a274203fc05b0096263202dc97d12a6261c0ac8a47002e004402580b3074a116440c82df0466261411a893300b626141d2801700220b7c059839b020a1b94366405b80b6216c03f83ed0639016e0ac840d11b2254c4c389851266116411a80b30466203440a8083099a016a041c15912fe0d7c4c14075894e22a2030c07506e20d7202dc9850f2e148c134405991b2297202bc431027d00ce01a803308c1014e1ae802f00922212025c97d0182076c13b80b300a60ce423283a5041e01dc30f82f3038e012c12d4055930a24e4197860880a7014c4bf873f1309014e4be898b0106260a021c98d126614ca000c0011305008e4b28170803f015c02982088003001c000898a800f001c4be400192fa10a402c8953000225fc02180770046119402a803f003d0156032848d08ca2604140812b0ee605743aa844b0ad1008e4b38058803f17fc39287e100aa05bc0f6401b8046007c00d8281025605743ba820880b3262c02c800112fe17fc49982f512fa080c4df87a103690166000897f1316069c053897c800325f42ff800700ee000435189530a960184499805110aa01644c0812b0412015c14540598bfe1a8c4a9854b00c2016402e8933039609843a8825f0f461e9432e812f00b616a4093412f85ca01141b7412781e60f8a028c85511c90006000825502b2262c29182f5018a0e944ed8429000e01dc35185ff043e24cc13580cb08be0a3412980b1016e014405b898b05ea05643d088f311d21e743cf8399108609b4117813b0bca085412e86d70426270407981c5039e21d2028c6cd09960ce419b82df060e049c09789610419000612a815913160e9417a89db08521a8c2ff821f12660004233846508d211ac0f881f710aa01ec12c87a1016e0a241dd8399045e06f442180d304d6032c1168563027605540ae88b7042a260447e86d7038a2702000c25502b2262c29182f500ee1a8c2ff8933051a000442d80510896078a000c9330bfe1a8c12a815913160bd4291828d016e001c065825308be03141d289db085201dc160870f0e520974000833704120e6407988430d9a09b409d88e9108d014605883a500a21a0c16f871a851b117c1d283930d16229a12ac98b10aa0bd435185ff126612cc14682f50d4617fc49984b30f7e095401f85470b9606c2146c7bf0afa0a3c226897108bd0956030867113020954145c00700ee2154472805f0366032a030c28704ee157a02cc05900c108063e089868387008c00f81c3040101860308208850705644a9835e817302e423941218242047427c8be3015109fe0b483be823f00b408f4279814e0e9406d41c7874a04fa0dfc1c7037d001e0608007130d022604780930111087654c8a3f043a04b413c404f809e24fc54c4275855e09d20fdc453064a07ea13ac5cf14de09d213dc0c1130e001c4c1427982b6256c2e7827593d603ac11180e704df0a9c0ac829081c724e40714239948608e41928a3e84db210c1de897f0a460dd2071c97f0a96038a128c79704a1025e4218835012d09a628c838484b3263429a831d04a31e8437740c18182260a082c2df020902260448996849f148c4998712849b0754111417182e2262a119c15903ba19d4119417188420be20b5c18701fa0c5a060c24d074a262c24a80b3130a03044bf852302d6210436f830f07221bfc296817083cf11d4127416b8166262c24a816b0d161a1c42d81e6849b03044bf89850a4605ac4c68797126216da0b8c0b302d626344c289310bde262c0b68007109e264429d81d70c0229b42f081708183262c24a800702da03020b3c4ef19fa29040b341e7931a24cc0f341bf837e084211dccbf155608ea124c4ef147d055e1058d190e16056c4a28a6f026607540a08156848f07541114157820e088c0ab401d9376007411f424592b6090e4f58222847f167c11ec58904dd07ce68881f2844f1c2c09684f7044d07ce0f9812d1a32289211dc4ef040d08ae65f8a43045508e6243836083fb13dc0fe40d1997e0342115c4ef08a508a62778a3e844f33f451f421d9a220872062c00d018908964c182cb0c4104066cc810081d3366407442239b320d3a110ccb50ac103ae6d080ea820f368408341258e76049210ec27b0249082e20d8124840f1cec2de41fd84f616fa0fdc29d0acd07d614e8d0683e7296c68341ed850e09dc2ae4027945e25f2010c0270041072e0e5898683a7074c4c14027804e0c6a0a7c301029d0516688814483cf26342f78974804f009c4c1419d927206720a9c9831756054a010c4eb037600820a9c1bb02a506d64c681b50a61079614a894c83c7263448a8366837326344978855122a1e1c21241b782d212420daca4b0a5506c64c2879d07020dfa0d5c94510d616041bd412d94f604b20cec8b513dd062e42089850a461b7c3e986a30bfe22241a680cb0b22062a05dc0bb03490536420879d0299032e0658984806f0ee40ce402197c62e5414d8beb130200dc15589bb10a62f8c13a89bb06aa00820d3c15912a60ef42ec419d873a0e6a0cdc1dd120503460688d04827335f409c40cd997e033209ac1d5026906461bf852103d90636176825882f72634499817a8317148c42085a907c21bf438f417b8f0e14aa0b9c933031905c646c819a82d7001c35e408b811611fa0b3ccfd128a20ac6928d271072)))) (q (q (ReplayFast.packedGroup 6 0x24cc01f801b11ee0a9202bc339074a260c003807708ca0d6433780a700ba014a02ac0091306001c4be80a7134219bc17d848d0672003c1d2807708ca0a0417f80e100ba019c108897b1306001c4be8009014e26843378339074a0bfc50a80bb068218a41934009906a1e5c025897d13060a0c4c289870bfe24cc01f809d02d61b7c07e8321030e23bc25782050b5200244c0865d0ce2161c34f86fb103601bc46a81d0809b210c41a84ca806f02b407d400f801e004417e817c8067050c21c40298dd61bb2006c97d001a004c0568174804b26340868696803f263435e801f0012260441a86df07d600dc0128041130a10dc3f18028804b00dc4c686bd0012260446586fb006612340e383a508ca01dc367835d010e00944c68465091a0bf41c5866f12c60f641fa8130804b015415a83090616184c33e885b0d06233c01281e1130a02fc071402587b201342db8767068200940d2896280ab01dc1d2898111960fac36f88350df60c0c4c281870bf610dc23c865d034611d426880a7043e12ac0a8404d931a1a5c1ec885b074612ba01bc1d5000e26340048981119635e468886fb09de00cc0258c23091a2f8c5ca88010f061e6467e81c7074a119403b86cf06ba021c01b82ed05fa0bec17a87230606090425a87610332361c38388cf0a22047201bc033131a1e0c0e38077074a1af4004898110222004246804b003e00dc1ee83df0d06261436783eb0f32197446585fb054a24841e4830b048100de36788cb0c260c244c282410bf62482019c98d067100a636f831912a2252c37d8835030e24e42fd84370cba08142db87df09121aac03680f8803f261400f8813102e00a44c6804b130e153c4a183a50672159402b4029930a007c0ee80b70bfe261c24a884b1305009e1d4898c803f007c49c8984803f00244c0801f130a009c4c3854d0a9e00a419c81c70d9e18ac2fd84468053204c40c81b4804f204c40c804b0369007e4c1801f05da204c40b8819016e00244c08027005205b44c3854f0a9a00244c0861b040a17ec4c24029836a1af42a5854d0a9e01044bf802b0c3616dc102865d0dbe0ce41a0840500de04c403a4027891a1254242898d130e15342a78316803f204c40c801f131a14c44c18027130e15342a78316804f09dc24a816d0169007e40b88070012260400f8339038e1b3c3918767074a119403b835d0096261c2a7854d10261b7c31581cd0b861ddc0b2401f8096261c4098817101e00244c086df0a9e153436588cb0dd618ac0e681030b1a10b425d40098012261c025898d0f2e00244c3897d02c213140eb81d90bc2012c4c68985126612540598a21036a016c1008650801300244c1401582c600a407687b28017029c0704009930a00244c6800b101a013400f881100b22614004898d091a001c005880d12722054402897d0502057401b86cb002a0bb41bc838b00ee036c06b8027022200cc27986c512fe061408b87390e82018c2b7401592fa001c004800b006e1b2c4c2898d091a2034026801f1272205440288110502057421f80150102026c42d83df094e1a0c10c806b01e2015446c84290dbe1ef43a34055880e1cac06f811112fe0614067805480b31d0c4c686df00b224e44be807701360b74253409b931a123434b40638b4e228202cc48d02ba0e0c178850f014226bc217822d00b101364c2897d05fa011c0f585f8806f26344be828100ee0e9419c8651023e013400fc66f002a2952005c009130a25f4003828100161e6c3c1879910121e5403b83a501360024005878312fa20043cd8007131a123402383a50502029c03b80e1038e11941ae80870d9e018c00f82ed0806043401b824b041d007e1d28281014e01dc070801f119a232c25683c2813725fc3a18185023e19444c6848d009625f422b893b009a07740cd85e5081d01364c6846500ee1234140896300ba02b4026401f8502029c16783ce80172614005809f12fd002e004898d0672002404d8985063225f402380a7127226342468007050205740e38077074a018c17f846508ae0d74070808f010e12bc41a83c306d2006c13c812b00be007c0e181ef0015026e04d897d0a9625fc0238009131a123437b84b50cde0f5204dc54d0a9e18ac4c2893912fa152c4bf8047102e201c40780b700122634246828102ba11e410d85a905e2006c36f88a1114a2364203809b1272205c403880f091a1b2c3de86230ede048a04dc1c700ee0e944da86cf004e1caa00dc66f0bc201ac36f82dc801300242a7854d130a00fc2ff84f4801325f400389850f2e254c004897f12ce01dc0538281074a018c19c846501c20fa413c8989021e0b8c09582090496006a004c953106e152c4c2896708ca25f409f800700ee0ce41d283590d9e17fc35180cb0096026c0bc89331112103c0a481cb02961e5c37d81e91036208c34d869d05460994464885512160024480413f8df6173208eccbf195622f4054811d079616e4168829b0d82298c08d870b04ea346451f8737047e2eac24d412f932a021c1f6408383b626340ee80830369049e043813e820b242c4c640839266261203fc797131900560ac8011002a016c4c684a7002e115c4bb81dd00fe13844c1407f930a24ec0ac8011002a016c4c684a700fe261c20688d912a2252c41a86fb1306108c52e86df0b4e1d743b281ff0622) (q (ReplayFast.packedGroup 6 0x290c096832903e6024a029c453013900360068052809b00340264103801a055a000c00d0001010e006804281f7003407d40e5801a0392070c00d01c1033e00680ce820300340da40cb801a032a05dc00d017503f600681b8816b003405a40a1801a028207bc00d02f5026e006809a80f7003403d4095801a025207ac00d030103ce006849e811b0034046408b801a022a044c00d011103b6006885080c3003403040eb801a181c4c64087801a021a042c00d0109038e006895c80eb003403a40df801a0b1a035c00d00d5037600689a480cf00340334065801a0192013c00d004d018e006806280ff003403f405d801a017206dc00d0691035e0068956818f0034082405b801a016a02cc00d00b10316006895e80af003402b4055801a015205fc7b5091502666888098813b07f400f409382ee024a04cc4ef044d024e4a385d3048e035a048c2d10416122c1db87b51375023e65f8cab09de1cdc01d4081826604d412680d6801b00344c5407d92fe25c4405402180421cdc124400d801a260a037c0050e3100d601a80dc80a7261407283490296033a026c9850d460272025c109023210e201bcd11006d011e38580259af2256c1578d871af20754012403b88a6089a01bc207024a13dc2ea402f89ce261200fccfd1a22082a003c0071305006e01786e08027031c3398702801b25f400f804d13020034023833900fa006a006c04d130225f400f897f001a0bec17e866f020225f40038281091a0e9423280130132020401b820f00de00ec3418091072a024c029400d809a2604003815d12fa123400f81bb172e003421f8d870096063c27083dd0b65012e0ea8d791956012c6118be3117a02a408983cb164208c43608a6305a625fc2778d39197e271c4c28bab153a167c11e87370e7e33f4071404582b60112012c5cf0049013636f897d003e03cc24688cb01be023c0ee81df13ce07844c285fb127201341d2807706721bbc1cc896d06ba271405b897f01a6052c0f3408f81be25f400f80c4809b1b7c006808f091a25f436581890e7e08144bf89b1014e210c02680db06861b0c05f40c5891a25f40628081891a25f419c8465001e020206fc00d011e03cc17e80df0026178410c82050bf6261206fc66f05fa0bec37f88cb0dbe12344be86bf07f2215c0d086eb01d6233c1d2807708ca004c07e862906ba0204341847513fa04c2022c5cf01bd009612180d6801b25f400f848d05da0e9c0068045067225fc1c880b1094e009439f8984808b12344be802b0089023e4be80f712fe085c00f8339003601f2022c39f13da03b4022407d92fa029c246801300de1bbc2f98a150cde210c28f85ae803725f4246839f014e03d41d2807708ca01bc37785f300fa006c1ae83c10132098c047847b05ae0b1207bc0f3042e04042a384df12fa007c07b8984820303ac04f898481ef12344be880b014e17cc00989a101ee2854337823681bf091406b401380260ce4232848d03be0202067c9571082037a004c009019e040206bc00901ae041a06dc81f0755028e14380da802b028c00a40238046262a07ec3d9061903ee03b812f131901462328051131903e608f897c804300844c14045808a25f201bc03712f903d60e3897c80c3018422640d184720342079c6bd12f903c6090898481df03ac4be80a7013e25fa004c00904dd03b60ef82f081d70d1c16340e9908620341c940c1818225f2073c27b12f90026077800901cd01160048044800300044c640258012009200fc009003d0396499898c81c7002410e40e184a2263206fc24f1319035e00480ea819f002407440cb8362263205dc18b131902d60d3898c814305344c6409d8196263204dc1731319026600484b4812b11544c6408d91122632045c3ed1319022607e898c810f1e1c4c64085932a2632040c00912c501d6199898c80df002422b406b8cfe2632033c3e1131901961bf898c80c71e744c6406190c6263202ec79f1319016e42a898c80b3243c4c640579292263202ac94f1319014e23d808b010901164c68339008a26044c1898d091a007c00682ed074e0e7c1c883990162129c0128963089e119c46586cb12762634025898712fe171442182a10dbe06241894045931a260c176841902ba0394246801f001a00fc36f8365008a187425389e0807f21042548096806726144bf8517006615b2004c009131500e64bf89931309002601f800912fe261401c86a30bfe24cc02585231082202c30284df11ee06c4147404992fe261428b813b0ad900fe01f80398096261a004c00912f9006e093835c8013080c00d878700aa0024246897d014e06341d283390c5203d403b8465007226044c286b70d9e232c375883280730d8c3f381a880370154004848d009625f4053809d1306001c4d0866f05f60ce400783a500ee11944c3898512660d7400d806100ce012425b821b050e03cc04c81910409006e004833912fa0e944c1800700ee11941ac80a7134219bc00d806500a6260c0048339009625f41d2807708ca0d641ae8087003601941088039014e2684337848d07be116c047821b00aa260404e8629011a2a1c4c28287050a09f404481ef037e015c04a852107c1015e4c18169130e197401f81370711006e0048339009625f41d280551302029c04e89a10c52261c50a82190cba015c1438987130a) (ReplayFast.packedGroup 6 0x2740ad801f002e344404c8cfd0296256c0008013010100864be8003172e2c4424d80e7000e26044c5800b014e261407789c3016e00240ac828117c60084011897d130a261c4bf86a301b6039401980031302148c314814b0f5a012c10a82971305008e06a8076804325f46118003172e22f414d854109ca298c4c084191956133c4ec8987004e029c590897f016202b45fb80f1057a0d4c140849b1a722ef40cb8a4d0252007434185e1090e022404e802100460412010ccab094207d4096802507aa260a00fccab130a25fc35180271a72036c07284a1006607d4096895b01020ca4405814b19fa1374067401b92fa26144bf86a3004e036c07282f50996210c29180d302960004024852500de085200cc97d130a261c013800b014e25fc35180ef138602b405b800902b2000c4c58981050200b403b80f901aa00c400c89d9032e04a40fc88430a46149200cc97d12fe1a8c4c080270aa2057c0fc88430a46149200bc97d130a25fc351802701b6039417a80870996210c01c400b92fa000c4c0800b005a0dca005c987001205646118003172e22f414d854109ca298c5fb80f1057a126c073800706a6262c5f18981004e34e46bc800b19fa1fec65583b7003e056c00b8cbf028e1cdc096895b010234444c380271a7233f46118103017e059a00bc97d02b2009c4c280db01ca0bd405a897f0d46148c146400b930a261c06d80e2801325f44c38027002e0e9467e8c2300062e5c45e8b11053615042728a6317ee03c415e849b01ce001c1a9898b17c61ad44c082811a72261406d80e50202037c00d897f16461eec05389b9090600645008d111956298465f84cf012213bc010808f001634644ad8257038205140bb8079028204e41118008803725f44c289870d46036c072810101be039c00b8077004e0e94001898b13020a0402e8063011a148c00d80cb0bca151c01480a7101500a61cb88430a29006e4be898501ca261c046822d01b60134080805d0d4601dc1d2800313020a044a0828f0a8e00ec4c1801b00be06ca00ec97d0af202e40174017930e261406d80c501ed001e5f18003172e0a6c4c08c23130606ec11f4003931625f44c383a5008a25fc053898501b60394001807701ea040406f80630cba001c465800b00b6010c063805901161b3c00e897d000626144c380db01ca040406f8027074a016c021808b0d9e01dc042804512fe029c00383971086018c07a821f002d00761718035014614bc34f86a506ee223c39785770b1a1f3200bc8cb01ca17ec36f82050f9a1344375802908ea275a005c97d01b6039408080df01f6016c021400792fa2614001898701b6039408080df01ae01dc1d28007056e01441ac400792fa261c01389850006001c022897f014e036c072810101ae037c6bc8d3917c6002c6118b23059602a4500814f09ca298c67e8bf70d6a005c0858257137601cc00f815b197e1eec58887fb172a13a42bc80d11486013c4ad897d12fe261c0138d111a3204240e08d790f762c8c69c8c23175603340d58080802f25f44c383a5130a000c03b804512fe029c06d80e50202035c06f805101b20d62005cb2317560892001c987000617ec4c24003808a2c8c165897f01ce2f8c0548c2317ee26145d5822509ca1ad4531803f12fa261c01380a7016a039c5f18c23059602a45d58225029e260c03b8cbf00aa015c0ac8d11074a34e46bc80fd19fa000c0158cab023613bc00b800b008e1cdc030400392fa261c05380fd19fa016c0ea80b501ce2f8c61182cb015208940a786df00ee32fc0ac8d11074a067400e80ab000601c401b8cab06220bb404b804080c328fc081401792fa02ac057802702b2260c0158423014e02d436f8055074a232c18880610dfe030c3ac8303106218a400b88d501be05a41eb813d00f614040d680c710de060c347819e80c325f436f8159074a03a4020402b92fa108c176802b036e0e82020c31f01c2026c3e640379b0e35e46888987004e34e461189c701222a6401b80250e6e1c2c19f89ba807f308c0228b23059625fc0738be301522eac11284e514c62fdc35a898512fa261c01380a701fa33f46bc80b501ce2f8c61182cb01522eac112814f130601dc65f805500ae056468883a51a7213bc04a88cb008200fc0058073008e040c51f873719560bb4015827f0741011e02d86df01ca349469385110fda1fd445a85a700da1f5c456403f92fa260c2118027014e1b7c0ac801109b6045407f8065040a01ec10c809b060e00fc3a480170dd60f5c09e886f0a0206b40c181c8808325f44c380fd19fa016c36f81591a22067400e84db00ca081403d809b007e1d3c3a486eb10d203aa00ec0e717c6308c16580a9044a053c4c380271a72002c2888041008d005e4be83a50c5209cc2d0400b92fa089461189bb003a28ec54e8b950502002a008c97d0022005c17d88c0808b261c4c280db08be01844be8987130a01144c580db08be009c17a83a502b2276c033406180d601844b84045808a261a033c8410a46028403384df00f901164c280e50175006e4be8985130e1a8c06d80e50202037406f80cb00860d7431280fb050e006a01dc0dd11c900de688803700760112044c1fb0455009e07983eb0112009a020c2d10476010467e410581320092023c073008d013e1148221009e04b2049ccfd01a2))) (q (ReplayFast.packedGroup 4 0xc13b898501ca07740eb81d90016009c13086650cf619b412f8011074a17843a685a10962146400a82cf0011002e4be815913160d7c4c140099302085c4c280e5012a232c1da8539130608542c6803d017a08140d7822d00e9001e4be8003000209dc138826702b2020a001c98b12fa000424a80030166037c03f800f0022260c4be80010e9a12540598277130a03942198193017625fa001c07f12fa02cc3458495131500065d5897d1622039c5f1898b00062e5c24d80070012056400580b7014e270c4c280ef0032004c000897d17ee000c5cb8981164226144c3897f0d46036c072803302a6308c45e829b0a8213945318cbf155603c415e83530502009c69c880b0c52052c26e87c5130628ec006815d037612b42bc871d148608ac06680530126361c0618068800325f40098019130a261c013800b014e03bc4e180b7001205646118003172e22f414d854109ca298c5fb80f1057a126c073800706a6262c4c08d3905ea005c00d8d1119fa01dc0008929091632ac16883b713061c2c0ae80690049004e4be8987004e002c0538b2112fe261407780b7001205646118003172e22f4588829b0a8213945318bf701e20af424d80e7000e0d4c4c58be3130234e406d80e5083235e465584cf004203240bf8b37177a074c00e84870112) (q (ReplayFast.packedGroup 2 0xc060827700ee260c14a8821007a01ec23387e0800f009c4c5898312fa0004052816d052a001a002c97d000a0b8c1798000800b00140008003010625f400080a500120a544c1400992fa00044c5800304ee26140768480800b25f44c58001014a09dc00281e5130500164be8159000a000403b898b014a) (ReplayFast.packedGroup 1 0x3130a000404f897e800325f4000898b000e12540528005130610cc008400592fa26144c580050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00080a000000040001000000000000010086000000060000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00080a000000040001000000000000010086000000060000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00080a000000040001000000000000010086000000060000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 54, 85, 86, 91, 100, 156, 174, 205, 207, 215, 229, 231, 234] 0x4a00080a000000040001000000000000010086000000060000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
