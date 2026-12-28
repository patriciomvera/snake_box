import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17a6ed2a4)) (leaf 0x1d62ec5582b)) (.fork (leaf 0xb215422815) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0xde0fc17827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1de1bc3382f) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1d636c6584b)) (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0x12589a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x10e18d) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b616c2984b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xf21dc2b837) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be35c63857)) (.fork (leaf 0x1d21c434867) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x79072)) (.fork (leaf 0x17e2844f88f) (leaf 0x157ea8290)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2dc53837)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1f63ac6d8cb))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1ea39462865)) (.fork (leaf 0x1e61ec39833) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c48851)) (.fork (leaf 0xde1a433863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x16e27c4c897) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ca31461845)) (.fork (leaf 0xfe17c2d81f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3cc69873)) (.fork (leaf 0x10317b) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1d61ac2582b) (leaf 0x130830))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844e891) (leaf 0x1656c3584)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 57 6 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 55] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 91 [95, 83, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1568fc)) (leaf 0x1762dc59893)) (.fork (leaf 0xee1642b847) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e639c71863)) (.fork (leaf 0xf61d439833) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be33c4784f)) (.fork (leaf 0xea1a432825) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1a224446889) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xc21742a84d) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1021e43b869) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1d61b435863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xba1340e80d)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1822e45b839)) (.fork (leaf 0x1b21842c855) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1d239c64869)) (.fork (leaf 0xfa1d439835) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x12a824))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x2023f478881)) (.fork (leaf 0x17a2844e81d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1ce35c678c7)) (.fork (leaf 0xce19431843) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15224444809) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1da1b43284d) (leaf 0x106605262))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x20230440841)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1816fb2a8)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021c437851) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1de33c6588f)) (.fork (leaf 0xea19431845) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc21742d84d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1dc33857) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d21c434865) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12620c09803)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc21642b849) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1a433847) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x110a1f)) (.fork (leaf 0x1422644b889) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ce324638c3)) (.fork (leaf 0x10aa13) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e638c698b3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1b43584d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe214426811) (leaf 0x620bc1682b)) (.fork (leaf 0x15629c51883) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 59 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2b3)) (leaf 0x17a2e45a895)) (.fork (leaf 0x1ae17c2b847) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1da3a472865)) (.fork (leaf 0xee1cc31833) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1ca19422825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x16a2744a893) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2d81f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x2023c4778d1)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d61bc3584b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x13a2540e815)) (.fork (leaf 0x1c22844f899) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e2ec598ab)) (.fork (leaf 0xf61742d81b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f63ac7186b)) (.fork (leaf 0xfa1d42a835) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12b826))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x4e01c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b633c658c3)) (.fork (leaf 0xe61ac33863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19623c45883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1be33c4f85f)) (.fork (leaf 0xde1ac3382f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xba16c2684b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(start h 1 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 45 [46, 61, 13] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17def42a6)) (leaf 0x1da2b44682d)) (.fork (leaf 0x1aa15422815) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ce394718a3)) (.fork (leaf 0x10616f) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1a233c4784f)) (.fork (leaf 0xd219431825) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19e27c4788b) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xee1cc33857) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1d21a433849) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x640a813024043084)) (.fork (leaf 0x1be2844f81f) (leaf 0x159eac292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xb215c2a849) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ae354698c3)) (.fork (leaf 0xde1a433827) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1131c5)) (.fork (leaf 0x1be17c2b81f) (leaf 0x121892))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1021f42e83d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1ba36c4e85d)) (.fork (leaf 0xe21b43582d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe214426849) (leaf 0xea1941a825)) (.fork (leaf 0x1c22844e821) (leaf 0x1686c929a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 58 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 110 [109, 78, 46] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1578fe)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da39471865)) (.fork (leaf 0x1e61d439833) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ca1a432825) (leaf 0x12781e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ba1742a84d) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021e42c839) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b634c6585b)) (.fork (leaf 0x1d61bc35863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844f89d) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1722d454839)) (.fork (leaf 0x1b21e42c855) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1de3ac7186b)) (.fork (leaf 0xf21d432835) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235469855)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda13425845) (leaf 0x5)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1d232463889)) (.fork (leaf 0xd619431843) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1922a444809) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xe21bc3582f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xbe15c27847)) (.fork (leaf 0x10d1a7) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x184f022aa)) (leaf 0x1762d459833)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d639c718a3)) (.fork (leaf 0xf61dc3a873) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1de33c6388f)) (.fork (leaf 0x1ca19431845) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x12223c46889) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17a2ec4e83d)) (.fork (leaf 0xba16c2a81d) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1161ed)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1f23646b859)) (.fork (leaf 0x1d21a432849) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1322240c809)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xf21642b819) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1d239c728a9)) (.fork (leaf 0xf21d439855) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e635469893)) (.fork (leaf 0x1ce19c31827) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023fc778bf)) (.fork (leaf 0x17a2844e88d) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1021842c851) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14624c41803) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1c237c6789f)) (.fork (leaf 0xe21b42682d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xea1cc1a833)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 60 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 94 [93, 78, 30] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x2bb)) (leaf 0x1ee2fc5c8b7)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3b4728c5)) (.fork (leaf 0xf61cc31833) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c234467891)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1aa2744c895) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfe17c2d857) (leaf 0x120810))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0xf61cc3585b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1d61ac3182b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c48821) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b617c2d84b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f63ac5586b)) (.fork (leaf 0xf21dc39867) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ea35462895)) (.fork (leaf 0xd219c32829) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x5d03a)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d633c6588b)) (.fork (leaf 0xe619c31823) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15a2744688b) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x2023846f8dd)) (.fork (leaf 0xde1ac2782f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(start h 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x153876)) (leaf 0x1da2f4568a5)) (.fork (leaf 0x1aa1642a815) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e639c728e3)) (.fork (leaf 0x1de1bc2782f) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de37c688cf)) (.fork (leaf 0xea1a432863) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19e2444788b) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b616c2981b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xfe1dc39857) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee37c6b857)) (.fork (leaf 0xf21a433829) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1498e2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee2fc5b837)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1e61cc31833) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x10e1d1)) (.fork (leaf 0xee1bc34867) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14b68f28a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xbe15c2781f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63dc79873)) (.fork (leaf 0x10817b) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21b435865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe214427849) (leaf 0xda19416825)) (.fork (leaf 0x14227448821) (leaf 0x165ec4586)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 58 0 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 91 [95, 123, 27] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x188f0a2ac)) (leaf 0x1762dc59833)) (.fork (leaf 0x1ae1642b847) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1e61d439863) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xd219422825) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x109147) (leaf 0x2023e47a8e9)) (.fork (leaf 0x16625449883) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xfa1742a84d) (leaf 0xc4581300))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1021e434859) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be36c6985b)) (.fork (leaf 0xf61b43582b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xda1341680d)) (.fork (leaf 0x14227c4e899) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b21642a849) (leaf 0x11a804))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f23a4728c9)) (.fork (leaf 0xea1cc32835) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10714b) (leaf 0x2023c470881)) (.fork (leaf 0x1ba2f44e895) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1c619c32863) (leaf 0x123896))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x15226444809) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6785f)) (.fork (leaf 0x1da1b42682d) (leaf 0x107607262))) (.fork (.fork (leaf 0xe615429843) (leaf 0xda19426845)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 61 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 103, 47] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x15587a)) (leaf 0x1762d459893)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1021c434851) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be33c6388f)) (.fork (leaf 0x1ca1d432863) (leaf 0x12689c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x11018f) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17a2ec5683d)) (.fork (leaf 0xba16c2a84d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0xee19c2b837) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1f23646b8c9)) (.fork (leaf 0xf21a432829) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x18620c21803)) (.fork (leaf 0x1be27c4781f) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xf21642b849) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x14210410811) (leaf 0x1b635469853)) (.fork (leaf 0xde19c31847) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023f4768dd)) (.fork (leaf 0x17a2844e895) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1021842e859) (leaf 0x122814))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e638c59873)) (.fork (leaf 0x14622c41803) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c237c6d89f)) (.fork (leaf 0xda1ac2682d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 80] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2b7)) (leaf 0x1ea2e45a895)) (.fork (leaf 0x1ae15c23817) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3a472865)) (.fork (leaf 0x1e61dc39853) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e2344678c9)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a631c61883)) (.fork (leaf 0xc217c2b81f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c4768d1)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d61ec35863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822844f891) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b61742d81b) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ea1d432855) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ea3746a895)) (.fork (leaf 0xf21a433865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x5702e)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d636c678cb)) (.fork (leaf 0xd619c31823) (leaf 0x124898))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1141df)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x154878)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d6394718c3)) (.fork (leaf 0x10a16f) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x19e32c6384f)) (.fork (leaf 0xda19431845) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ee1dc39867) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xe21a432849) (leaf 0x12d82a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1be2fc4f897) (leaf 0x15a6ad292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xb215c2a819) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1dc34867) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x19e324638c3)) (.fork (leaf 0x1be17c2781f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xda1ac3284d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc214426811) (leaf 0xde19c17827)) (.fork (leaf 0x15629451883) (leaf 0x168eca592)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x18c7112ae)) (leaf 0x1e62ec59893)) (.fork (leaf 0xee15c29847) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da3a4728c5)) (.fork (leaf 0xf61dc39833) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xea19422825) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fa3ec758db)) (.fork (leaf 0x16a2644a893) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1101bf)) (.fork (leaf 0xfa1742681d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x114a27)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f636c6585b)) (.fork (leaf 0xf61bc3582b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4e821) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1b61742d853) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1de3ac6586b)) (.fork (leaf 0xfa1d432855) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea35469855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x7)) (.fork (leaf 0x1ba2744681d) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1d234464889)) (.fork (leaf 0xe619431843) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15623445883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xe21bc2782f) (leaf 0x10960b264))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xee19c2b847)) (.fork (leaf 0x1d22a453889) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 62 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x185703604)) (leaf 0x1e62d459893)) (.fork (leaf 0xbe1642b817) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1de37c6788f)) (.fork (leaf 0xea1b434865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1a224447889) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xba16c2681d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23bc758cf)) (.fork (leaf 0x106a0b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f23646a859)) (.fork (leaf 0xf61bc3686b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x19222424809)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xc21642a849) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1d439865) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744681d) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x1ce35c638c3)) (.fork (leaf 0xd619c32863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x18628c41803) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1b43282d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1722d41c835)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 60 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x2bf)) (leaf 0x16e2cc53897)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da39462865)) (.fork (leaf 0xf61cc29833) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e234467891)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x128820))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1f63cc758db)) (.fork (leaf 0x16e2644b893) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca324628c3)) (.fork (leaf 0xfe17c2d84f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f63d479873)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d61ec3584b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1c22844e899) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xf21dc39837) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21a433849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x6704e)) (.fork (leaf 0x17e2844f897) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d636c658c3)) (.fork (leaf 0xe61ac31843) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15a2744680d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x2023846e8d9)) (.fork (leaf 0xfe1bc3382f) (leaf 0x133836))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62ec558a3) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(start h 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17aeee2a4)) (leaf 0x15a2ac4682d)) (.fork (leaf 0x1aa1642a845) (leaf 0x20238440861))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1d639c728e3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c6588f)) (.fork (leaf 0x107163) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1141f5)) (.fork (leaf 0x10f18d) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b61ec2d853) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfe1dc39867) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee37c6b897)) (.fork (leaf 0xf21a433849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2102202402803004)) (.fork (leaf 0x1be2844f88f) (leaf 0x149862)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee2fc5b897)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1e61cc31853) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0x1ce1a433863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3cc59873)) (.fork (leaf 0x104a07) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7a0d416825)) (.fork (leaf 0x1c22844e891) (leaf 0x165ec4298)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 57 7 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 91 [95, 75, 123] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1887092ac)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xb215c23817) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de33c4784f)) (.fork (leaf 0x1ca1d434865) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1a228448889) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xc21742681d) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1021e43a859) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xf61b43584b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x13a2340e80d)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1722dc54839)) (.fork (leaf 0xf21642a849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1d239c54869)) (.fork (leaf 0xea1cc32855) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1e635c69893)) (.fork (leaf 0x1ce19c23827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2943283505a09c1302580a) (leaf 0x2023f470881)) (.fork (leaf 0x1ba2844e81d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ce33c63847)) (.fork (leaf 0xce19431823) (leaf 0x123816))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x19224444809) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1be36c6789f)) (.fork (leaf 0xfa1b42682d) (leaf 0x106e06262))) (.fork (.fork (leaf 0xb615429813) (leaf 0xba15426845)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 61 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 45, 53, 5, 101] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x181efc2a8)) (leaf 0x1762d4598a3)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021c437831) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x19e32c4784f)) (.fork (leaf 0xea19431825) (leaf 0x12681c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x10d18f) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xc21742d81d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1dc2b837) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c23646b859)) (.fork (leaf 0xf21a432849) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x14620c11803)) (.fork (leaf 0x17e27c4781f) (leaf 0x14a8e4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21642b819) (leaf 0x1de3ac738e3))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b635469893)) (.fork (leaf 0xee1bc33863) (leaf 0x129822))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1722844c889) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae33c648c7)) (.fork (leaf 0x10c15f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e638c69873)) (.fork (leaf 0x12622c41803) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfa1b43582d) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xde1ac1782b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 59 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(bitC h 46 0 5 (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x2b5)) (leaf 0x1ea2f45c8b5)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1e61dc39863) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c2344678c9)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1aa2744a893) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x19631c61883)) (.fork (leaf 0xc217c2b84f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x2023c4768e9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d61bc3582b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xea1541a815)) (.fork (leaf 0x14227c4c821) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x11b806))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d638c658ab)) (.fork (leaf 0xea1942a835) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ba35462855)) (.fork (leaf 0xe21a433865) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xba14426845) (leaf 0x4f01e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1d633c658c3)) (.fork (leaf 0xd619c31843) (leaf 0x124818))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1962ac45883) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1de1bc35867) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762b4558a3) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(start h 2 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e6f52a6)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0x1aa1d42a815) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1e63ac728e3)) (.fork (leaf 0x108a0f) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ca1a432863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x19e27c4780f) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1b616c2581b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e23b4758e5)) (.fork (leaf 0xee1cc33837) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d21a433829) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17e27c4b88f) (leaf 0x159eac556)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xf21642b855) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xee1a433827) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1151c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1b435865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x7e0dc17827)) (.fork (leaf 0x14e29451883) (leaf 0x168eca29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 58 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x18bf102ae)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x1ae1642b817) (leaf 0x1f63ac5d8ab))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ca38c52865)) (.fork (leaf 0xf61dc39863) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ca1d436865) (leaf 0x12789e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x13a2644a893) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xfa1742a81d) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1de39c6786f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1f636c6985b)) (.fork (leaf 0xf61bc3584b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844f89d) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1722d44c839)) (.fork (leaf 0x1b617c2e85b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1de3ac658ab)) (.fork (leaf 0xf21d42a835) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba35469855)) (.fork (leaf 0x398370680ce18823026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x85)) (.fork (leaf 0x17a2744681d) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1a232462889)) (.fork (leaf 0xd619431823) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x11e23445883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be35c6789f)) (.fork (leaf 0xe21bc3382f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xde19c27847)) (.fork (leaf 0x1101a7) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 62 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1857032aa)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xee17c2c857) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d639c71863)) (.fork (leaf 0xee1d439833) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ca19431825) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14224447889) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1822f45a89d)) (.fork (leaf 0xfa1742d84d) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235c4c859)) (.fork (leaf 0x1d21a432829) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x15222414809)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1722dc5a899)) (.fork (leaf 0x1b21642b819) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1d239c72869)) (.fork (leaf 0xf21d439835) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1bc33847) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14ee9628c))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1ce33c638c3)) (.fork (leaf 0x10218428821) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x18624c41803) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1b43284d) (leaf 0x105603262))) (.fork (.fork (leaf 0xae15429813) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 60 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2bd)) (leaf 0x1722dc53897)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3b472865)) (.fork (leaf 0x1e61ec39863) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c234467851)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa324628c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0x120890))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1f61ec3985b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61ac2582b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844e899) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xf617c2d81b) (leaf 0xb956b236))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1d632c5586b)) (.fork (leaf 0xf21dc39857) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea3544a855)) (.fork (leaf 0x1d21a433865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x6604c)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1d633c6584b)) (.fork (leaf 0x1c61cc33863) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x13a2344580d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x2023846f8a1)) (.fork (leaf 0x1de1bc3584f) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xb215c2a853)) (.fork (leaf 0x1d62b45588b) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(start h 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 13] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 70 [69, 78, 6] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1538f6)) (leaf 0x1da2f45682d)) (.fork (leaf 0x1aa1742a815) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ce394718c3)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be3446788f)) (.fork (leaf 0xd219431845) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23dc798d7)) (.fork (leaf 0x19e27c4888f) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822f45d89d)) (.fork (leaf 0xf616c2581b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1dc39837) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be35c4b857)) (.fork (leaf 0x1d21e434867) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2844f81f) (leaf 0x1596ab292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee2dc4b837)) (.fork (leaf 0xc21642b855) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1e61cc29833) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xde1a433847) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x16e27c4b893) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x10e1c5)) (.fork (leaf 0x1be17c2b84f) (leaf 0x121812))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ee3cc71873)) (.fork (leaf 0x10a17b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1fa3746d89d)) (.fork (leaf 0xe21b43584d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xc214426849) (leaf 0x15a29416825)) (.fork (leaf 0x1822844e821) (leaf 0x14d86a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 58 1 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 91 [75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x15787e)) (leaf 0x1e62dc598a3)) (.fork (leaf 0xee1642b817) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e63ac71863)) (.fork (leaf 0x1e61d439853) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ca1a432845) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1a625449883) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xba1542681d) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1021e434839) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be36c6585b)) (.fork (leaf 0x1d61ec3686b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x14227c4e891) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f22e45b839)) (.fork (leaf 0xf21642a819) (leaf 0xb4561234))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de3ac718ab)) (.fork (leaf 0xea1cc2a835) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x10914b) (leaf 0x2023c460881)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1101c7)) (.fork (leaf 0xe61ac32863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x19226444809) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xe21bc3584f) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xea1942a845)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 36 0 4 (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1558fa)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1be33c6384f)) (.fork (leaf 0xca18c22825) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x11318f) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xfa1742d855) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x10e1ed)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1b235c64859)) (.fork (leaf 0x1d21e434865) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x12222408809)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15d6b3564)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1822e45b8b5)) (.fork (leaf 0x1b21642b849) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1d239c728c9)) (.fork (leaf 0xf21d439865) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ba2844e895) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1021842e851) (leaf 0x122894))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x18622c41803) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1c237c6b89f)) (.fork (leaf 0xe21b43284d) (leaf 0x131832))) (.fork (.fork (leaf 0xae15429843) (leaf 0x720dc1a833)) (.fork (leaf 0x16a2b4528a3) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 60 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x2b9)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0x1ae1dc2b817) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1d239462865)) (.fork (leaf 0x1e61dc39833) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1a233c64851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1fe3ec758db)) (.fork (leaf 0x16a2744c895) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c632c61883)) (.fork (leaf 0xbe16c2b84f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023c4748d1)) (.fork (leaf 0xfe1ec3585b) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d61ac3184b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xbe15c0f817)) (.fork (leaf 0x1c22844f891) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xf617c2d84b) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1d638c5586b)) (.fork (leaf 0x1ea1d432835) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ea3746a855)) (.fork (leaf 0xd219c32849) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x5b036)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b633c6588b)) (.fork (leaf 0xe619c31843) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13a2444688b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x116a2b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762b45588b) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(start h 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 61] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1548f8)) (leaf 0x16e2d459893)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1d239434865))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1d6394718a3)) (.fork (leaf 0x1021c437869) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1be33c6584f)) (.fork (leaf 0x1ca1b432863) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xee1cc2b837) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21a432829) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde14427847) (leaf 0x11620c05803)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15aeae292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b21642b855) (leaf 0x1da3ac728e3))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1b6354698c3)) (.fork (leaf 0xd219c23827) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x10ea1b)) (.fork (leaf 0x16e27c4b817) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae324638c3)) (.fork (leaf 0x2bc3783f0600be1682701e) (leaf 0xce595242))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1021fc3b86f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1151dd)) (.fork (leaf 0xda1ac3282d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xee19c1b827)) (.fork (leaf 0x16629451883) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 47 [48, 45, 39, 63, 15, 111] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x18ff1862e)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0x1ae15c29847) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ca1d432845) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1aa2644a893) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x2023045f8a1)) (.fork (leaf 0xc217c2d857) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023c4778e9)) (.fork (leaf 0xfa1ec3985b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xba1540e815)) (.fork (leaf 0x1822844f899) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1b61742d84b) (leaf 0xb6565234))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfa1d432835) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1aa34c4a855)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x87)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe619431823) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15623c45883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1fe37c6789f)) (.fork (leaf 0xde1ac3384f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xa213c2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 63 7 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15687c)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1ae17c2c857) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1e639c718a3)) (.fork (leaf 0xf61d439863) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1de37c6784f)) (.fork (leaf 0xea1a432845) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14224446889) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfa1742d81d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1021e43b875) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ba36c6985b)) (.fork (leaf 0x1d61bc3686b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1722dc5a839)) (.fork (leaf 0xc21642a819) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1f23a473869)) (.fork (leaf 0xfa1d439855) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1b635c69893)) (.fork (leaf 0x1ce1bc33847) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023fc70881)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ae31c61847)) (.fork (leaf 0xe619c32863) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13224444809) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1be36c6b89f)) (.fork (leaf 0xda1942682d) (leaf 0x105e04406))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x63e)) (leaf 0x17e2dc53897)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1da39452865)) (.fork (leaf 0x1e61ec39853) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1e234467851)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ae2644b893) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ca354628c3)) (.fork (leaf 0xbe16c2781f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1422741081d)) (.fork (leaf 0x1422744c821) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b617c2d81b) (leaf 0xba56d236))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf21dc33857) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be35c63897)) (.fork (leaf 0xe21a433829) (leaf 0x12c828))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x73066)) (.fork (leaf 0x1be2844f897) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d636c6588b)) (.fork (leaf 0xe61ac31823) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x2023846e8d1)) (.fork (leaf 0xde19c2782f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xee1cc2b853)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(finish h)⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4265b88109174204121e3c3030cc614d21d9c5f9036a170a16bc2d716e90eae1d98b7c874f1ff43ff80de874b139c2e68534863b17fc18e43a392a6253c06f439d82462edc094439b8896111c5c543939366310c4d74117828e0e44095814f02a235bc0aa81171a02067c6848d151a39045e68a81a71a4234dc08b8d5087230cdc6cc41479b5636a41c881471b350e460a88d6b039e07640e1c3371b2d05460e18391071a34dc0a881a71a450e466a6838d1a6634ac6a58d3f178234f21c6c1511a3e06966808153823a34120a8c11d033e342a08ec1a5071a0e440a8815306ee04721c8c15d19b50e3619a8ce886ef32a402c8caa81f3397407c8e5e86d73a5c07a8e9886cb3a944808ea686c73da42648f6686b33f4c1658fd48673407c08890208353409c0899028834f067c68781a9066a055c676419f834e0ce40ae819e86730cd467543379b1a2de44008d8e830f3a2c0c38b7f06423a2219acce3015e3392199c31506aa0bba198c0eb068a0be4177432f950a30fc53f432797022b646228ae0863b0c6c2b24309941a283c06f42f5849a010408142ed82ea08540f342e9849a0384020810a85cb0b1c082405980b22dd2171c5770af20382170c4ff09fa037216ecb7d07660edc5d442d983f20e02169cfb714b63ee2166c26b175a09ba165c5e116f50b262bc81770a750af65bf83130aee0ade2b78bcd0ad10ab65bc88a1104621ea153c3b116f90a966e38ddc8537384c14d8e1484ff2c2413f42a396ea08445e682588543292461c8a4c853f3f9c0868fe885333cb42278f2e85270f64326428f9e063c5207ecf7501fa3dda146d00905190a161429012851b0a14808428b88262f9c20a42899f6e15ec7dc42879ffa19d47ff4285a01a043c8074283905a20ac06f427f96222e3213dc7f9150908461088b7484f305945bf427796f22cfc3fc887c84eb15ac5f6856c84e7208c5c042658c9a2e02130c343067a037212ec5350a7a01fc2bb80e084a30d3c128425b889a1124070425984162dd212bc11316662aa45868b5c84ab27044de8b8c84a70fd41fb80dc84a30d1c06e424d825a04bc070423587e60fc406e420587ce0f9406e41fb928e06420fcc3bb078203820fbd02f207d07c60b18e7683db058c73a41dd82c639ca0edc1631ce104ae0958d8a83b304ac6c441d78256361a0eac12b1b09074e0958d82829f053c6be41cf829e35ea0e6c14f1af1071e0a78d76838b053c6ba415582aa357a0e1c1551ab907060aa8d5a835b05546ac41ab82aa355a0d4c15b19f9069e0ad8cfa834b056c67c41a182b633da0cfc14919b905460a88ccc833b0544665415382a632fa0a2c15319790476657811d028a32820cdc11d1939064e4d88c3d136906464ed89ae831b2df42f7831b0759061e7448e8b02cb238c18e8b7c82c739ac0758e6c82c3081c5ba415d99aa026466b41559aa6039c6aa414f9ae235cc0a6cb7503261f945bf41479ac22f1c6b1412b9afe03cc6c041179a02045c0ab815b1a7204646768cfd1a1a045c69d8d211a2904666958ce31772339208bc15d022b05840ad8cff02ae33c40aa8ce102a2334c0a781190256051c0a68117022a40f481d8c62822b04546384117822e31fa0a6c14d1911051e0a38c96825704ac6534119823232da0a7c14f198905866808d1082bb349468a411d823a322c0718c8c823b0474647415b99e603bc67a41578292055466f414982ae056c0a48145023a32c46598cab193e328464d8c8f01a232320adc1531981055e0a88cce82ab05540a9814f198505560a88cd082a732e40768cba82a3331c0728cc8829f04640a48cb4823304ac08c8ca48257051c0958c94828f05340a38c86829b05340a7903b207231820a7c11518dd053608b8c7c829304640a28ca2823304ac08c8c928257051c0958c84828f051c0a49039206e317a0a4c11518d9051e08b8c7a828b046408e8c90823304ac08c8c82825704ac0a29037206a31720a2c11518d504ae08b8c78823b0464640811d025640cc8188c5882570454633411d822e31d208cc119023a40d48198c5a823b0454634411998ee045e5b68c72822b2da463241138012305c005411180123054005410f8012304c005410d8012304400540fd8012300c00540f980122f8400540f5800a2e7400340f3800a2e6c00340ef800a2e6400340ed800a2e5c00340eb80022e5400140e780022e4c00140e580022e4400140e380022e3c00140e196da2da45c340df96d62dbc5c240dd96d22db45c140db80162d9c00440d980162d8400440d793f2002a068c6eb0005033e00186db0001031600186d7000102fe19c8004817b0cdc00240b9866a001205bc333000902ce198800481630cbc00240ab864e001204ec2dd0011025e0d68004811706ac00240838352001203fc1a7000901ee0d2800480f30684002406f833e0012036c19d000901ae0cd800480cf0574000406582ae000202fc0c50009017605f800480b702f4002404b81720012023c0b7000900de0598004806701bc002402f80da0012016c06b000900ae033800480530194002402780be0012012c05d0009008e0028023000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xce42be47cb8672160a2b2c3390ac91f1e19c856e8cf31d5c33c46698eae19a23dcc7a10ab515863d08f550ac11ede3ab8f8c8f6b1d5c7c747b3863210e2015c1e10056079a190c0e105c60bfc29b4279864209e23d8c045057e1be213bc82304ed1ebe04a867308190efe5bc882316f20ab44508c2710e9041e1de83bf1715040e5b88103175a041a3d5c17b008a177c0f545e1850a1604146879e863f13244f184ce85bb0b7418f8278822f10b42f081170f5308746d641178b22045a3abcf830e7e3e12216cd6102fa358a19cc42d16fe1d5c5ba41f796f607dc02483388f433d642548f568f3f40740d4431d863a2dfa3cec3130f37112429147999a7e04d469e479780a61e4a3cacb3d14162b923c9c0390a091e362f885c28f1329e453b84c68f0f0c5c287478385c609d23bfcb7f030a15e413a477d9a2a06b23b6cebd1da51dae0828029020108766e0821d1b85116e796845b1e5d1da67cc8faa8ecf37a46f8476382f609a23b0c17b0a7518063008b748ebb39e41838e7a899712e462b84ca8eb73c9479d47579fba18047ef47558b9e0eca3a8c93f12762e323a7cb7b0baa011428347498926309c28947458976033424742a185422dfa3a1c7f70fe6037a3a0c4e309c2037239fca27170213ee27d873994362dfa397c16f0e5b062c286472589a62f941c2471d8ff22a44544446d89d211b2385cb7f16290a2e38286eb01220a2a383c2f70a1d1c1610a821904b51bf627c84f701b91be62ef817b0def077c5e881e08dd7085410c80e08dcb025420742b7856e2dfa1fac7f907e91b6e15f816f03c11b5e5c08af3141612ba368c03b037e1412254c4a916f51b2e5bf85750cfe1402364cf091e391b167728efa866f3ae476741d383a60cda35ece191c5d1ade6f68e028d4737b470446998ad636e2349cd9f1b711a362b58db28d17367c6d9456b8a5a06ac6d042f5803a006c5b880cd05e900d6007800d01c6014c1308034835b047469781ad0ad63512296c11d038a14b469845838ad2160a2bec57d0b051a1e7d98fc48d033ed47e1467d9f663f0a33ccf911f4519a67c88fa08ca33d4c2b046359e523d02319cf291e7d18867818f168c373b6c77846199dba3bc2309cedd1de5182e2a68ec48bf738ec0f845f59c2238922f9ce111c4d179e6f28df8822f045c6ea45e1822e374a08ec5e1023a341a2f0cd031a3506a680b81a88b9340540d445c7a02e406a2dad015203511ee23d8dbc8b2311ec6dd411788f6045c6df41d583aa368a23dc591038607640e7847b0b4705446b6459183aa369a2c3c1d51b4906a680c81a8850b402c14245839ff20a1a2c0cff508d515a67e885688afb3f3c2b445659f9a15922b7cfcb0ac915867b285608ab73d8c2ad456d9ec215b41b18f6e8adb03f47be454d9d0e15322a4ce850a91150e7418542866f39fc29741f19c9a07c20f6ce4b03d9077672481dc83a739140ed41c59a8606b20d5c56b066e074c0e28d651a8206aa19bc3371b2115ae696852d9a06345a19ccc9b0a5907de64c852c835307dc0d48339204906a60d4902c83ef07dc2b58339204515ae0d4902a8ad315a47f283591fb515a614f8fee8acb15947f183591fb1159614f8fec8ac315841b18f728ac303f47c0455b8ab60d8c7b8455b81fa3dfa2a6c54d0ab6061c74a455b86d63a8a2a6c3651d6115262a4854d030e3a4a2a6c36b1d4115261b28eae8a87150c2a481871d2115261b58e9e8a870d94756452f8a5e150c0c38e8e8a870dac74e452f86ca3aaa0f8c1f10a5e107472d452f81f239a20f6c1ed0a5e107472c452f81f2399a0eec1dd0a5e107472b452f81f239920edc1db0a5e107472a452f81f2398a0eac1c703ae11ec0e6cd690399071e19b8d94835b14bc0ea81c7035a359a297c3371b2514b60d0833502ba06740a2819b06ed14ae0888b2b16ad14a607280890101100e5bf868908050cce07583328a4f03ac17c84e105dd149621f8bed0881148e2218bb7087914865c086511802193228fc651170114763298b808a3715945bf451981d622e228bca4916fd145608886ca820b04145b8451390f62de2288c87716f1095e4f082568a1f03ac177450d81ce059a285c0e5010103fe07f8b70820304045b8410382062dc2083c10716e1141e1bf8b7a8a0b038c01a4503841a2dd21bec37d16f514062b78b7e89eb15b45bf44eb81e606ba104c20916e901c60768070875f0ebc5be44db870e2dea1c2c38516f5134e1c08b7a899f0eb45be44cb95ba2e02263cad9170112f643e8b7889732b7c5c044af95b62e02255c64b1701128e43c8b78892721d45bc448782261b42240c57d0b062e2a23dc1c108f6351c69f8d3d16e204d223dc38d1a2a069668c81a486b70d541ad80dc88f32e0458a8823064d11de1ea825b083111b627580dc86ef0ddc6564287850e400a235c28720010e361c68d3482bb057466c4335866a339a21bca9b150910d65468a9304fd0c7e5be831f0bfe0b72218c26d179209c2216cfdd154a3f7a215cedf07863b82214ce1310be3852212cf2d13223cba211ce1310c2385220fc7970241107672882d71c9d102e7108e131c2a2f7a1c1c38316f5101e5b88101177a03fa201c31b0add0fee5bd838717420e0a1faca91065d0f6e1078b7487a30b5c5ba85ff00ae05821e7c18b16e90f2618186730a69) (ReplayFast.packedGroup 6 0x232a597ce3313552cae042850a964708e431c80dd16330c542874afd8cca05ec2ef88ed0a692b7e39f8a0315ab177c5324ad1814623aa368c05101961b42558cab101b92b3e01d8034895b0b142568660959b2094249481d8cca207224fc49f0a292b2619b8aa88ea33b7c3a88ee095870fac24e874495732de45a487f90a212ade2b28a4888af116c0708f2d08ae3cba4fece1313fa3852558c23506652abe2c08a949553181436246218c0a1882552c605051d1a6668086988d1b3404346477d9a021df2152c9f905491f5e4fc87d6822f27e408b8a999bca37ea54bca0105092a56500828c9527181477f4a7993f2378a534c9f91bc1299e3028f00932300f44c84a6582f6199429a4a4994021f2c2f04a439c3e37a435b4a3995221fe453f4a279702254436b4a2191ea26ca016ca1508f1009e013802d0545284e5bd85df06f9284676488ab1d9528065008b7f200a2c848034a01a00a1a5c80349fd856a0ac407049f99bae3764412cb79104927de29e8bc90a7127c64298fae8267129c09949ed894e27b24f7c6bd13490b665bd80e100820b624f6c0410711279612d83d90831273e25389ce8fcf34043f349d992523b5a3b0c5cf0ec1275e27385f4855707e4155810690032dfc37e831b1001273e18187e4939b26ac70e8e3293930f644e0c25b0f3a10fc05180e0935725b40ee49a592da074a4cdc96d03d9265e4b685fa882b038412d82fd0829265623685cd0b85264606a80510a09146e5bf831b080601e428d498f8886012c21c452984720fcc0548528931b05e42bc853a8ecf388420584290ecd261e02b839c8cc3198428a4983910a224c5c6497f811e042a4bdc3a50b9a25e603f853c92eb2df42ff8057099d25ce5b8812d119d25be300859f150907ee47a81fa92db39041618e3e88f711ec4b5cdaf1b6d181677b83dd1de91806302860112d32df44a2caa316fd0c36186850e8f2f06ec3cb494396e2129c0228406927f2a1c6148a7c927b3c947d78f3b121e214a48ccd9b123224ee6e58dcd043a36b4345493984de223c04181f8926b10545d984168beb2e0433288a489f72dfc34484fb063917ce2fa85f31c2638547058bdf1bf924ce44f84a28a87158433c41dd83ba150a2c8c5911b9d11ee23d8dd08cf31ed433c454d8f6a3e7a2a4c5490eba1534763492d8a923b0a494c5491d8118163028b74921300544844927819e22b2372c6730dc909de13b8b788f570afc3d5479781961e5a397c1b10e5d1b461a786d08f2701443c94923868e13cc3f5433189c20fa418c833092371d245bc47258e4a2dea48cc5870d25244e47f88fd01bd243e7a787b892131bf43c34903942a2e02477c4cb170123b627684ef01b923ae0928ba7024d238e32886688f27032c0d9879291bf0b4c5bf48d3806e011c13648cf96e2023c08448cd94062a8c38e48cb9e6e231e3db8f4b0fb1230e1a08b7a917b017402f826c916f208440f80de91672de416188af894630c428848ad861222fc28c48ab9dbe2fe477048a7898a015c09348a5970212ac5ff851e913f2d345bc489581720382447c26900b609ba446cdfd0852381c70e47e796e234543f34867807e08640f5448196e2011415f80fe87a30f3c1e844239c2638542118867171904ce01d8506826304c409984810499102e711840b1bfa381a1d5cb7d07562fa415342d996f6173416c487d8192032c06e414b8c762dec0a588798b9a05cc1e3414b82de052a429c7b51f39052e31f862302962dc45bd885310ab2de45a686410c762dd443c872d16fe3134425895110a921e6579885490e72f8c20944f596fe17c427a486f823e2ef4090472d837a1cb2429c173013a214c436c63b0c82211c430ca1516fd217e21f8be90879214e31d864110a60b7655d8b7b02de0274286814d079e0a840b781b90a1a05345be834116ea17e40c5817f0a2e07e416e4855894e02542094853829605965bc8b4d0c5e190431f863b02ca213e5bc882282cb06e40b7850d029a213c4ae8acb079e2dfc28b81650a45213e2868ae5109b1c2c5ba484b90462c545724847879e143216ccb7b06820b62400c18b0a350aee020810282972dec42385ad0c7619040b6884710021ab43598b710082129c5ba85e90736052c15d80fe82db2dd412d817f02da1432423c5cf100200965bc8b4d0d5a1acc311863b0c82009241ecb750a062e9c1ed483582de20ce15f826890632dec253874e903b05cc29a4025804a02760de8b74804b0094033c1730a1900965bc8067004a2224418406780ce0194135826900de0274161825b073620c411681e500862dea012cb79102e019c0328449103a223c28982d716ea1bac0bf81e5004a0962418cb790ff220be2888822903b019c032802b03ce01b412d42c7858e09a2012c02504b5206e44a80ff00822dc240ccb7905ae208c3a4480580820382385c18b0e15200604a8b708ff72c5426347f5825a028c09247f184d201ec13647ed826204cc5c547eb87ae0c6438347e98b9a0f223f3c52d0f311f7e3ef840c8fcb02543d786730fbf2fec20746518f4219423ecc7a10ad9161e216858683a71d740e945438eba150a2a4c75d0a91182e3ae860a8b2310b42c841d5885a075234cc1f7085a1a6223dc42d08f51a360fb842d0d1914b621681f70a591df621681f70ef91f5e08b85e68fab))) (q (q (ReplayFast.packedGroup 6 0x30864f183929287250c5404c1b889a104a293c3190a4d304e5be85ff00ae261c4ba4c1195462fa647a893e97cf0b5c5dbcb791046124a5d3c2f106192da607082ff04b913d65bf80e105c613d25b0cf39118d25ee181897a95a32dd407086eb00de20f2418c83106b70c0c5bd42b386b60aca418c5bd10622dc212bc8a304ad261e5f783ae9287314c53f48cd90e61042419c5870ff72dd46d787f59b6e2332365cdf11c1a1d9a280c303083112b625b849f8636263a218c12d15a10e5e04484ac86f734ac3cc868c85b32e0441187fa858b208c263418d96e2025415f89428197209448d402d918610c45a4802d0e7e0dea016cb4908622e040168b7b0b9a2d242188b811066206402b82c512a2032c2fc818d032612a45b884db07760e5c437877f01460b620c6cb7f00ae06321e2c1790af214da0c6c4c503190b165b88b4908622e044198819097e0b1406687f5130e00b409780570bf22dfc26e831b05c61dfc36585010772093434883c50fd90b162e586b1058a127a419c43117021e5e5a483be895b05ec419443196e20f643cb880b0f2e2d2406584310ff222ca218cb7b095a19942e6882509ce10c4359882309551e5e5b8879709ce032c5bd85cd0da220745f448a781ba2d9443e809a8f2f1fe45a48797111214423cbc4e701962d8445386b30d5a2dc46118b7b0da2280c3cb48a789ce17e445384e7019606fc0de8be916e12d865a48511174e1ab4359866501960b0c5b88b7b0b9a1b445b0843196f60fec15582cd086205e45b44ba78cca139c5a480cb0bf22edc4a888a715e62b945e081bf037a2e9c11a8654976f139c2fc88a709ce06fc0de85f50196139c5d3c2391561229e2e185cd16f51e5e5bf80570bf21314201851b10022ac40988be68a63209428844ad8d5a12b2155c3bb07820aaa18fc2d5090d0c4618883bb07710ace3cb80dc85570acc15540cb9186032c5c0831f0e7e2d0c1bdc4dd16fe11e218fc7f901962e0418f837b005a17e426280571836032c5c08823063e2dfc5b8877f029609345f38bad16f61b4406e83d109250dee18f80cb17020dce4118bb8863f032c59f8b80858f01fc133414b85f22dea074ca8d1511032e273814b0a620c7c5b88373019614a4262866509ce015c2fc8c1b16f60be460987f9175a21f45b2889f1166019c0b9817f06f60b5c618886f0a22028c44480e9058d0dee44f84931266202c163888f01d303a416c437389ce052c298831f16e214a426284e700ae17e460d8b7b05f21b445d68b6501ba019c0bf8ba7049a07bc453837301460b64070837b00e12eb60df8c10959b01e4045883c86e70dcc1ba810285670acc15780e0934708dc39748cd843a2dda28dcb7f0d12146a25ec983113a12f227ac18509e917465a485d0863f2dc4273831e8ba323d4466431f863e1ae40a58b490ba10c7e273814b063e14c629885bd0be90c7e18f8b49129e254c3a189a307262ee440f8912934717e44d189e3186a2ee4459880b116e038c5bd8c151759174661a85f4863f139c46187f9063d14c611b823906b50c7e5a4831f07262ee440f882112250c7e5a488a102962b344508c2113c613242fc831f04f20a9c4998bb9116630d4444881f10422dec1e089130ba214c45db8c36959b2b342fa4c3781c622da2e8cb7b07821742610c7f9184130d64128c299142246a610cc21104a308e5a48bb89843052c2fa88a100aa013c44f8933116622245bd8bad8ba214c6332853105f20bfc166888f175a038406e806f037a14322e8cb7b0cca2f9417f8c2101c205ec44744ad8ba212b25d3cc1b174d30860bc82cd012e14ea60fc1bd046e062c033480196fe1a244004c1b815602c41dc414b96e2052c5bd88c30da217e42948c128297305c5a1881916e2015c262852910de028c0a58b7b05f21b4406e4c1796860efa60ac04f07820eaa609c2f9132a30460de80dc9807087c11280e097fb0aa42754bf99dda2f3a5fbcb8109be1a241324ac386922b0a5c7cb7b06862e3a24fc66f093d2fd65ee81a897e324b476b4be781922f9a5ebcbd70b912fb67768bc697d7199c04a826c97d314a45584be78152049a5f0cf271e750aae15582a9020d2006009800f1001265e4cb854897bf265c3054bdd952e171a5ebca970b692f3e53386209793299c7894bc794ce3c422c8c59114f111ee23d8a7897831a5c5decb7f164111de24c8476959b1fe45664bb990ea2de2149c293170104ce0998b7a976f03144934909802224225dac4dd036a173c3c64acf81962b3a294c0c90a5125be165896e84eb09d45bf4bad847202241344ba7849a048a5cec34b17392cae5a481fa8137026c5954ba1836606c406e4b9d836626425cdcb4911ea29f25ccc6650ec52e5e4768a64972b0a943514919923229a25c9ceeb152526f626283f2937326f44e989b897232cfc4254b8f807a0e0a43ac8a110e92e1e2a68fae96cf366c5ba8daf043a2d9a5c2ce3713352e0e34480dd046a1eca44ac03311292dde6e58a6896bf2a046278a7c87e70fcc5af42938cce0a4a5b9cee915252da604781f896cf1a2c1524477812a11da5b2c237047203725b1c04700be217a5b0c2370c7a2c8a5afc0a908712d2e5418c2b150d2d1e1528df2968b0a9435b4b3b805a2e0259ccee915263c3259ac9ab1be638cc521cdfd111a381c5214b339e42) (ReplayFast.packedGroup 6 0x16dc2e0827518c62f9c6854477819a25fa082c08f025a04121e2c67306060f1423b4397958a0e5c5b1c8f516f92b1658a8b7516fe186458a8b7b158a2dc42948c7b16fd2b165ba8b1516fe2b145b8852916f61b44563cc1f1a660372562c3d916e22dec1cb8b7d158a2b1c5658b11161230cc313893f153a2de43fc832f0dca26e425684348c4f2dd45b884bd8f622dea256c4bd16f10036332800c872f2c545b884ad16fe0c6c29484c50c4e2dd44008057072e0ee45bd83c1199d189e58a8b7f197d12b658a8b7f162e0c6c5628acb16e22f0440282bf095a0fac3238627117a234c5b18bfe895b0c6c4c784ad16c7132440282bf135e321c1ec8b6317d5354e5eb889f17e935364e2849d032520164028b7492130fc417c8908999f0b8c6674d33868e34ca599cf1905322cca212cbe1084a338a6a5c90f0a8635026a2ccc50981350669a8f931a81350e27683f118b535066748cf11a3e2fd466d8d2919fe0a247d287689a0b3ad46824d35970e1a1c68f8bf519b6237c6944d3387e2149a698cb7916860dca696cb750b0e1fd267fcfc119fd34a67df8cfe9a3f3f1c66f4635954a18d268ccbf90c65345e64b86329a23322464e4d0599123c3a645cc8b1a0930a66148b78994b32945ba431f8bfa0c7a645c6991915343e34c8daf0d1a322c5ba821d17291a6634c8b748f07007c00d8b7f030a1e0a13acb7516fe061456682749a1733345ba4d07877e34aa682c21d198133de5c084c718a212e2673c73f1416280c6518b7e8a572bbc2954ab7927201bc10448df8512237a467c9f11f7e3e647d58ce7156d201667b8b788fcb0c043f24431897610c22b8c1850af215c2081c103119e201267fcfc70f8d33e6331850099ef2dec67a87b09963177c6584cf596922224679c7f918711a6610e869899e31a1c67382891f4933a67cc8ce499cf214c3404ce590a63ec2671cf271e7918d6792863499c33fc45574cdf9fe61f5266dcff3155d035e4d780d71361107e26482d7083d0c7e35a831e86230cfc1884cd9846e05aa24bc5d3092d16862d0853285d3022417446998d322dda20ac4a7082904ce5bd83030265334e5b489ee998b3ad43b64b6986f6329232ecb810d5e1974662498d8cca26345b44cd197020fac1988b651905333e5bf84df0805333602680270739332e33283c4931b19944c64c7b866231ea13bc2d704ed321611b8205190932ae0d98ace8d072dec19f83c1195513065b98c9c81d31fe4074431f8d06130418f4cc99d7a32ea663ccb71701331634484df0a3932ee6478cba951b2a745468a8099872df418d84c51825168639f85a105960cba64fcc9f170133066f48ca8884b109478c8f208f072dfc2f88782997f17fc5ba4c659d7a31925ffc43b17fe1102098c13116fd0b1e04b82c6862317fc02b84bf0621127e344849e995712746554cbd81ba1d040b983c899772fb45e38cb994223b4a482cee1085624145be43fb96f60eec1fd4c59825e316265bcb3f167532d64128cb385ae124a658c2c916d132be3fc8cad8f622dd2655c0410e4932a65ca8ca7939a3184650c29b1941329610e8b44937b1a2418d89bc99472e043448292994337f45a24be58a762f9429b4c9f96ca275a645cc8b168d1f5e3eb877c8d33161c34c4bc79dde2f1a64eceef1791325e7778bce992b24b43094c8f925a3b62640c9290c2531964948ed898c3387c59741d583aa37d223dc47b1be929d65388a7498bf0984630416b837a05aa62dc33d18bd2e4650a8b9093af275c5c04ac3991e2e024d1c011190124660078c6490671ae4561477d8be6268c4cb45878efa161a3f3cb3f14160fd208bce2917be325c08b8c950be637d46f488330fce316c48c48339a561df44194c979b5e07521fdc2ff07f5325608b8c939bee17ca648c5df1885323e59f8a1505b120d604a8667046e20d21cbc26116f5003600a800d16ca0e5a646ca8d086d02de05b853482d705ac0bf84ff0a1930f661e8b70991708745ba4c8996e62e4c5088336990f2dd45bd86470c8a240462f8b710f262d92372c4a70dc9321663c8b6499072e043328bf699030054358c2f915f9125e33882c1092e1ac263fcb79116e308a53aca75136131f630085f116bd31ee5ce80dc98f3129c635410b825e00fc085497f825a25fa63bc87d0215268e3658b848c3313e44d146138c2618645088ed693931a244e44c758fce24645b38c72826309340988313056d31ce1198e29166904ce5bd834f026520065bf85ff100131c61ec8667119931be5a48a20987f240447a8c3e98db07e41dc427b952209ea635c0950cce30d2623c9b3188e26c2610caa31735161657489828aff2d2447a8c20826304c42bf85850fd931a60488c1a98cf03344d74c6582e6005c5b28665111d318e15e80e098c323b406e823518bf0be458c4c5b96f2202c62d4c5d8ff22d244a14c5b96f21fe4611cb79184513d65bf84dd0be21dfc15e84f5049a3166026839c98af17a42fb8b8a988708540bb81ea987f2df4262831b12e91e0e5bf84dd0f0530f606681028b232dc443e8972878b26345f283c483ab16446e0847b03aa2f566cd8bd51b85307e27c8c1e982b30545be4c39915e2de236dc0450db530de17e844912690b161628b80956f3eec7f88ab68dcb0c0c3724c3585ee103a358c6b10a2930c65518a03127d)) (q (ReplayFast.packedGroup 6 0x32413a837103f62df4240805716e9120615f808f025a032413a8371090223f447f88b71692251c0228407136a028c20f8caf0925101e254840689032d2462384a9090116163fc88070a610fee764876d07f50ba647182e889eb0fd41198ce686bf38a44128b4904ea2dc463a8c291a5634543cc837b06bd0ba649e82e8884f2dc421384f504ea14ae15f809516f6129c022817b06061eac509867304ce1ebc02f889489eb2dd42138b71095b0afc5bd80451921109e5ba8b79036606c45b88b7b0836109610286e488372dec064cb75083603240eacac303a9106e0848b71020b0f7437240c996e22dec4e7810508362dc40668b7f16f6273c0848caf1692129c15d80c904e612b4459852b11de25cc39f86771961106e1398b4916e22dec4e781090326032420ac97711dd0fee56485c086e3011415f8371012a129c41a8c7686e3004400b85b6820721f408142bb85762dc21afcc8b16e90c8656f890281130fac044865c85d319f41748d291aa633840448cda820b04145c040c981922e0217ac0891a950ba60448d1e859b022466842558112320a098c0890a4104264a88b80820b0224663410381ba229c174408996e202244e78b7a81130b345bf84df16f225443328131167a2dc41fd8b7d11ea168441182bf16ea2dec1af8d4d0f621fe4546891b113a228c08181fb13b6033418f82f513760414190898d04aa03840b985d70bb6043c3f68c3d021200ec1b8808901ba094c5d3410396f2208c1fd8b7516e22dec3d88b3d16fa23d44a88d4d06be0afc1668b7f09be1a2415e824d0206319c2648095078a27221fdcb7b059a2dfc5bc83fb067e0d0c5ba8cc3165626f44008c5e87f70b345bf8cbf06be0b345bf890907f607e42628b7500ae0c6c1dc43fb84ea2dc415f82e486bf0b345bf84df16f2254466585a085cb24642c842cd8c4e2de40988b3d083623f447f828312360b5c55c888504ea2dc415f8a1518222df46438901082a1fe46468b7b06be25443328b9111462dd4574805704aa109443782cd11a618044b783fb01c202541724425899212fc4da42cd96fa2dd402b886f054e234c0fc8179156e0b3220dc131167a189c5bc87f918ba201c61c441596f604c459e8a150c4e30445be8b790ff232345b8895100821a0c1e0841516f62dc448084a70e49105606b893f15422de43fc8b910b0a30e21cbcb7119590d7e5bc8b7b16e22dd43d8879682632dc413a835f02620ace294883505650d7e0988b7510620d5627e83550ea904c65bd8b79026220c45b880db90462dd40da80db012a14a41ec86670da2129c1af8c7105c203746428c69186e33642128655082a093427a88190836109c026812082632dc45bd8b7d16ea04c4074c0db12a223d44dc85290da22b1c3d88b7f16f2095c4118a1517222a8c55c80e90b090d7e1f88c6a857704bc15d413196f22dd4098839706bb2e0435c835f06ba327a1cbc39716e21e0e24e8b7a872f2dc4098828b97021ae41ea874482632dc43c183d502622dc43c1818d89320f5460b828a82630334218867304ea042e15f8095093203340858497036a04c420980b30896111c12d8175058e0e5c0c6826718ae2b42145c2bf036a05ec2e787e50516079a3c1c823019225443c187d70f131e2469847d796e203344a88b430f0614ac39f8823019202de25c867719ee06d405b84310dd61eac5bd478396e21d864198b7a816f173c0bd80b70ec1168657980c90b411dae5b8808f04e2017c02385248db7025425389e48b6f081463c45a190461e52295cb8101920b12256cb81104603244a88b4319ed10962ea86da872f01bc035826685cb28545b88275057e1fc4643827794fa2d2c49f82cb036e0bb213ac80516e103265bd8b1516ea03240eacb7f19850636011801f18062ff2098c4990fbd036e5a18b7881b304c45b840c996e22dd425e8c3316f209d45a18b1516e22dd41cb8b7f17821fe461f80d91e0a02545138951137209dc5468a9d0b6e1e0c07482bd14ea09342548b7b15721734368892305ca032465e40d9831a2c545b88b75100a37a47148daf03aa2de413a8b430ed61f5c3658b85186630a43cc8d151a560dec6458c95162e2dfc61f87f91e860e5c78c8fa716222c2431a84ad144e25444dc8f9304ee0a2447180db01b22a343a8802d1d923ad448d876d10722ce45648f21084a1b244878b61119d12b65bd8435939e2dc21e2c4a716f204bc40d8ab8831b2dc46198b79168630a43cc8d1516ea20147148d2b1b5e0dec6458de903aa1dac3658b85031a2c545b88c3316f209d45a18c290f3234545ba88051c5234ac6d7837b19162dfc61f87f91bd207543b586cb170a2c445848951137209dc06d80d9151a1d440168ec917e235120c6cf0519920634759427796f21fe45a18b11161230cc4c184ad04fe10d412a852a84eb2c545b88b7516f209d459f897f0ff2033458b84310fce2dfc5e0809509320f54339879d04ee0384171817916f60c0c2d083c492ff30cc27a4839900a37a442288391bfa3854669476b9a0e34b22e0cd05166513d65bc8b43185109de5b88c590ed60b0c13b427596f230cc3fc8c23162a2dc45ba82751782227c0668431103213d22dbcb1509ba2dfa13acb7504ea2c545da8b7e84eb2de413a8b3f077d09d658a8b71019a2dd42188b7916fe17c45e08b3f0ff2) (ReplayFast.packedGroup 6 0x285458a87e114891c3e3fc8b3f15091936331864c8dff199c379c2330c9d1bc65a189b48ddf2dd42fc82588ddb08cc32a46e98d9a2b62370c9630dc11b9e5988b5c8dc720a441380de8dc3258406f46df93c626ca36ec96710521ca236dc96501bd0ed61da8b7c8d57043c35546d996ea063c2f881608dab2bdc56d46d395560962368caf715f2103a367cb8115c2312c56e46cd943a287c06f46a996fa23ec55189248d4f137c32a46a593a227745c646a19292253406f469f92562df234cc3e307be0372266c4bf099a1a0e4a389b482c7058c737465d822a353a313cb6f11c918565b588c48c232dbc388460f96de1c3a2edcb6b0dfd0c8e5b683228baf238452245c1815a131408f419192ba06422dbc3ed01b91686072873512a61ca20cacb6d029a06520adcaa316ea015c5be41579446289406f4149967a29f2029cb7b06fe014c1c341199a7e34f46898bbe822b340408a815702b634e408c8ced19fa343408a815b029234e408c8d3b1a42348c6898d0919f616846754115822a056c0ab81491a4a349c6898d011a1a33f467785a199ba33545d88cd68b232dbc5b58b8880172d6c005458796b2002a2c2cb55001515c65a9800a8a532c9c00544fb964a002a27acab500151366559800a89af27fc00544d593f6002a003c8e9000d000e45a8002890322c4001447b8fde001a23bc7d1000510d63e78002884f1f34001441b8ea6001a203c72700050fee391800687eb1c8400343c58e3e001a1cbc71b000d0dee38c800686e31bcc001435f8de2000a196c6ef00050cae3768002800b001c37480048653001c3738004863f001c37180048623001c370800485eb001c36f80048003000c36e800085d7000c36c800085d3000c36a800085cf000c369800080131b3c00442e58d9a002216fc6a900110b6e3538008859b1a9400442bb8d42002213ac69f0011095630a800883471844004415f8c1e00220acc4d9001104ce26b8008826313540044103865a0012080c32b000903fe194800481970bac00040c985ce0002061c2df0011030616d80088177068c00240b582be0002047c15900010226061800480fb030400240778176001203ac0b5000901ce03e800080d301dc000406380ea0002030c0730001014e03480048083018c002403b80c20012018c031000100860028021000d00660028019000d00b65bc841b16f610d45b88b75097a2dec5bc803b16ea00b45be804100a617445bf405396ea1b442948ac680832dec5bc803b0b9a2dc40998b790076139c3f48173060617344fb866512f62dc4253809505ea081467c80bf00820054081404196e2129c04a8b790076139c3f48173060619944bd85cd05ea094436d804113da00bc07f403b883602245a4805316e209d401d800d16fe0afc0bd866516ea2dec3d880451346177c5d08c4310ce038417f8b97064214cc60880bd171e2df2044cb7b16ea0324548808f01122df420d80cb1202098462e861916fd032e065841b16e202240478b7d01b332ac62f40cb80a60224065810101b21bac0d8817f107904060448b7d0776015c06580890755036660a80e081972dd4300808916fa2d242ff8b7f140609ec064c7b116e1023e20d827516e20032044c39711ea106c5a48c3100762dfa029c27508362dc402982bf16f6268c172405396f62dc40448045057e014a044cb7116f62d2406580c90112023c47e88ff18fd032651c8cac811f2dc46578b7a8113032c5bd8b7104ea0afc20d8b49011e011421380a3025a14a4044840701b20f744a78953074e04c406483a3116e039c0808b7d18de124c2648b75083e01445c1413188362d245b882bf16fe30845ba8b7d00ae13140908cb517310406262849e81b32dc415f808f16f601142038b49136223f447f88b7136a064c5be812d01462dd402b841f1236189a065cb7b16e20afc5a4808f008a109c5018a0f16fe03241d1840703260ba2064cb49084e2dec5b88275057e23fc1c984c901c6106c0478045014614a40448407170626c411b816f07ba1daa044cb71008a0afc0648053893a11da01dcb7516e212f4029866516f22d245b884df0ff22dec24e825516fa23d45ba80cb019a0aec18f868901120b34218813100760b8c61e80d90ff22d2445940d9820209245f285d118fa1dfc06c40cb96f22d24065425580a62de43328b4909be0954065c8a101961a24098425596f6014c5bc8b4916e2137c08b8b750622095466581850ba213ec1fa4255893a033415d843101c1045e1748b7a80a72dec3448117063609d426f8d4305ea095411c823716ca098426282e500a62dd42ff857118d90bd615f8b7085d3330c5ba411796f22dc45bd8eb5022e2df447a8ec904ea37a47a18427169215fc6578d2b0f32161c23d82e916be2dd46d78aa3154e2a743d88d2d1f4e1b2c0fd8f190726274c4828e291872345430d8b851126343c1bd829913b2108c4e68d190eda13043ad82f507f627bc65284f51bf90ba612a8b7b16e20ba45be842716550ba66568b751b5e38a413a8de916fa109c2bf8d2b0b0e11ec5b887991692209468a86990d962e141198dfd11ea3b241af8b6905d2161462e425587b20952174cf1916f6137c6658f931c521a245b882891f4e0af4174809507890ba675a81171e86115c4fe89ef190231943b68d111a2e0ba2064cb49025a)))) (q (q (ReplayFast.packedGroup 6 0x1a245de485d90ba2e3256ec0e501b92b6e7ce8faf1f7d0dde4708aa306ed119623280e08afb15f42b782850b0216d414685c88ae715cc5c54ad990b61642563c73102b92b1633384aa956f0be406e43fb829a159a1fac3fb07ea1dca55ac9bf138e1c8a559ca9d15162a1a460c8c10f792ab63448697098d2aae3f0885094eb2a9c0ce4a0f8cc6283a52ac1e3178a07a237fcb810d1e1bfa527c5d502f6293c0dd81e0949f17540bd82f914960782526c2c30a25292e0dc80dc948f037411789fe948b282c50181470d122dfa4ffc16f0362143234dca0713fd19d633a866309710896347869b098d087e10f822504b5290652b8a590b2118963128a0e94730b5c2894a278432287e02187d2841b2dd41068258941f19d425749ff917e1ef24fdc3190a1d1e663cc8b8093e705dc0f349b99702199c11c864e931b199c046840e8dff1bfc5c049839702199411b84aa92ff2dec01e892a92ef06dc249497383121432497c1e90dd524ae5bd83030bbe141a473c6630ca90ab616182ac9193010c10c81e490cf236428c483982de09a240dc2991e751cae7ca8fac8e2f3e547d440fd9f123d7407e456b9e663d1a0edc1db1e4514be7848f2281f303e4767441d9d723b521c3ce191c690dae0eb8e02835706ac6ee436583b6219c78f41db83b6107478541db830e0dac77e418782c60d94773416381f2061c76840f982c6076c29780f91d01058e0b18eba83b70d8c0ed88391c8d0d8e1ac881b1c610d6614f83871c350a7e0eb83631c09075e0eb83591bdd075e0d5829f1bbd06ae0d581d71b9106ae2b581ab1b691c5626489f28d87039439e872a8d3b2ab44644569955a1c5a268cb5111cd0d9e5a88714864b134419241c589a20d9a0ccc69d0331065e3618196823b04740e242878ad20a1a492cfb51f8924267958f40918b3cac79f41f19c7a07c22d1ce0f1c4907666f38dfa822b04546ea41cf822a374a0e2cd2f038905160a28dbc838f05146dd4115828a04546df41c3838e368a0a2c8c5038607640e781450b4523160e38da69173071c6d242879ff60a1a235cff708d507367e481cc90cf3c1c20ecef906d73b8c1b2cecd030f3adc0b1c0f902c60d9473e81871d190d961b58e9a82c70d9475440f99072058c07c8e43083a394a07cc0f91cc120e6716881b9c2e0e1e70083639bd60d666ed829f9b8a075e6d881ab835636720e6c1cd1fc20d647eb41cd853e3faa07ec0fd06c63db207ec0fd1ef5071e0e381d7028a0732177c0eb16f60e1c029886705dd029e07280a71035059e07381bd0312059a413cb7f11aa23123dec0eb11e2236c45c44e381ce138c0b8816682ab2bd40aa43d381ca0f4a39cc29502ea20e441346539702198c329464d8c9a2e02373ca5314aa1ef439c411382261b9a36ec0e50db90d461a4834106a206445be487f8ee630743bc41af81e615e40c2821502ee06ba3e9c1e317860792063c0ef018d19263248b808e53291c5bf4617949e2dfa087c10f1651159e5228b7e876f29345bf438d924a2df21bbc92f16f90cee07a833a866b159c5bf410d821a185a0e0c0e70fa504460888b56834b0edc5be41a195c22e020cec11316b9066e5718b8082bb0394394415390fe2de20a2c1c1028a351c08c8d3d1a7e35243d68d2b1a5e06920a2c38d12120e3468081531a36340c0d0833502ba06740a28377033632645d18c9a9213344c0d249059386064a481c0d501a6037247dc88b0e761dd238dcb7503060854108470185a2014408f438196f6010c019838086ff05e404b826e810303941f1808081632dec1bf80b107011bd6181840e8cbb096c0d3439193a626ba0d3c3d5092a105a0cfcaf115d62e320aacaf9060614d20a8c2ff0aee14e20a7cb4f0e01051e38d8b808257038c37a4115828e0e44095814f02a235bc0aa81151a02067c684865d0232347208ac65d0232069c6908d37022a3542474c6db01be23c44d748e596ea17c4467825b041f061410a820e919f2dd410c804d04b11c9e5c086e30db62b62105cd3d1a7e1f143df859081030234040420793021c9a036cb75040e01b410544e989d20bec29f48c594c2293a1e9c9590e661ca21e5c3d30796038245acb7b0bca014a458cb7b00860f4c1c048a7814a03822dbc3e90b6d224e01b804704d5221602f805d04d5193e3278b8090f72e045898a1515b121de21c8101087d1e9e3d38590845f08bc11880dc80ff2dec1c380530a7a14d405e807f01c1219e07f80e090732ecc1374831836a0bb2413c29502ea09c240dc2310101201e47988f901bd20062e784e90a690b7e07a82df05b60cea3f7c29701c11ef63e087c317191ce652c8a5514a6295c2c887bb0f7a2e32272c73909be13940a48b808e7329f439c47ed8cea0c1c52085368fcf15e40bb85388c9b0f6432647e593a627845c646ed8d1e1bb23ebc7330ee10eb65ba8b7d076217e437783ad040e03fc03680e08db7259c36d47d196f21fcc41588768f9f259c4d847cd912221da3d7c673081d08365e5820c8f57286450b80de8f33137c38f472b8e561b72329c4e70ca51e5e7db8fb914c2298c2c8477f87b2193a325c4e70c951dae5bf88db09021c623a9cb79168621ea1d8cb7d0bf20ec2393c95d13691c8e52a8a5317191c865868b0517191c7e33186528e37194c5ec86488e33292c5bf471196fe) (q (ReplayFast.packedGroup 6 0x211c06f88fd135d2146407874b158d175e55185d6909b1cc44078786869b0d345bd47b58f8e1ed456d48498fca26ca107c20f16e91fbe14a87ee908f256c4af80de905f23f44ad89b08f0f257c3a5815c8e930f9417b833d0f0d17162e585c48e5b29041db44f389e627ea385cae310ca164237dc9510deb270c4d845a589521e822cece1310d238522c3cb7b07062f8c26945298b4a167412c43cf8952270c37a8b7a870302a428540258c762dec0128878808315ec2cc8b7f01c22984020402582de00920b2c0b107020382019c4a91369009631f8623004a00cc5bd816510a90dc618d8522845b0c3c221416785fa0382019c63b0c461ae40b2863f0c8218bc5bc8b4d004a213c0b88033177d02762cc80e080672de404e8bb501ce05bc2868749006612a44e1841716f62dac424882e8067039c116816f0e922de404e850d029a2ed4073888b110e226444b889104d202640b383cf00662dfc4ae86db06e21b9c2c3884686e31ddc37d8b7b0baa07820b3c09d0a1a0534073849316ea059c385885115ca14a436d872d06e226ca116c511045a1b6c4a8832b0ee20264209841117c62dea424c891109a2db45724847974e2c9a3a4cac110922bcc5bc809d0952105c5bd8b6b105e211c3a48b7f179521264d8803314f6124a396c4c902ce1cb44248b7f015e294c352843e80672de40c98b7d1362240437884c9013a00ca116cb7903262df44d889010de2132404e851300672dd416b803304592f2e44e88a3156900ce37889b10326132401945898b12296c5bf4bb582e62ed45dfcb7b177b0c0c1d24bb5813a28145bf884690db0c0416e416582e602740b2886c9763208c5d7cb1715c92e9e13c8522905f06e42ea82fd01c2289c5ba4033920200ca16ec417175e10420b2c63b0c82059416e45ad96f21d0c3e64165804a05921d8c4c516f90eb602b83b0860b02b421f416d96ea08b4019cb7d16ea013c2fc82a700661bba076c88b0e761dc2032c5d5008a0782020c0ed0b2100965bd80250b5a18ec320816d004a173c02085ad0d5a1acc11585ad0d722de45a686ad0d66188c31d80e716f222445b680ed105e2dd42fc8819009a2d442f48b7d0736064c48284a90fbe0c1403283ac905f2de4448882e8457010c11587d29747237428c4b2b95ea2b92474c19113b623dc47443ad843e0842032cb7f16ea0534032870b078e2cac50286c30f7a1d0a012c5cf00820092116c057075908ae115822d07352db65bc8ad70db61fdc28840418b4e01022ddc2d102c1100628982d70421010631d864116da16ec2d583fd080218ec3208ba316f6010c5bc837d006601045d388991122078a5d3cb7110452e8e5b5825a971302b40904b718ea60b5c12c4b6d87fa100426d8053017203845b5c1b902d214340bf8b7496d305dc2bc853e96c322145aec09308252d6e0918075023d2d667648eeb1d6a0cda3d3c4c5015a10e23d2c7a50f4d1b4618186d096832dec17e84da8f3f02fc070475791ea1d5a325cb810cc6192a19ccfa70cfa1f5414283391f5e3efc3e38581051a2d043cf49b98aee22e617f853290bb01f403b82668dd32e0458a86e88a3f2e0428f84ff10ba0b8228fcb810cce147c28e82370409217610289b88f432dec1be8bf307091d5e4f189ae8a072dd40c282150a0510b60798590838710b46d78b751b3608740e18db71b950ce619c885c8afb0ce42be40fd8eae1e8407e41cd867207321acc42d117107de21681f706b238d20e3c42d038d1d7621681c2828b10b40a24163885a1d740fb816281f307dc216875d01f10dae21681f706d50a7e21681f7053d0d960fb875d085a0d920c3c1f7085a1d740c38efa86c710b40fb836296af07dc21683591c5d06ae21681f70355046621681f70231075e21681f703ae38222f3c1150bcd076608a81d883b710b43ae81f703b50a1e19c82868f6703742db87b296ab0c0c24a83d5081d21ae5458a8f171921a643588690b212d4e5bf85911482235438c495792ae256406f4b518be2062c0b04a7184122f4c108445994e229dc28842b59c260ad470a445388a611645c54b4f868a0d2c06e4b339702208c58b84c68de72e0434786f2966334fc3d68d3c835b3c1414c81ac9657290450282a0965307dc2168daf03551ea64ed89ba8ec719cc3b145e19d962df47768eef0b0710ac769856d9d663af22adc7570f423e4c7658b7d1d7e3b4c7778f011e223c9479d8f4f0ab63e3c7ce856f1f323e342b68f4b1e6e3c847868eff1dd23bac2158eb3066d15be19c8fb1160a24942c1856f0bc11aee1d38a7c8b171aec5c08b3f16f1073e52d858b16fd045621681cf0f52071c08a4b2795a62b2c2b3479997021a243cc49f3842a27ca592cb15142a2b92003c007076d132e5c08b1709952ade2ef817b0df214d401e8ab68e8f1d1c0ae4b1191c22942587c2fb0f0d2c3601e8504800f001c2b346578cf6195c32a45c58b8a2e2a089cb0f02252c167df8fc105123e947d548bb917614623b1c0950ec52be67d58fba845337041148dc295c7384c4318e14835b3c3408ecf211e6d046608e81190359024604886ea957b3ba43b6437786ee2df22e4cabf157a29fa2dac5b50b912a9e332865490cb384c4328e1482272a9c089485d96fe3e9c144867d1f5e3efc2be457585f603722b9c5750ae5215e42b885c95c3) (ReplayFast.packedGroup 6 0x2a224c1cb7b1922136a3a7c8f50e9d25560bd86650a7d23ee39d888b11f60f143b848fb96f6222c47d8cef10fd1dae5c08d0312aa16a42cf85b10b5e18042fa817b0cca29940a38983047214fc3b5868915c2303c5bf83b70c2e1f8c13c850f01ba038c1d14d098f56341e3f185669a0716a42cf85b10b6616bc3008d0316fa2e043d483eb0bea05ec3328a65028e260c11c853f0ed61a245708c0f0c2e09e45ba850f01ba26445bd4d038b52167c2d885af07662dd267ecb7f163e280c67dc8e10c2d2f6e5c0851d17b612aa648c4a919212b662488c0290b3216456c4cf793862d244d840a181420482677c0490952141a676c1710a1900d601e80d500691ea65a489048e9f270c5a487a88d8b2d24440418796f612743a7416393f2181468081630d8a28440c34ceb8e7e28543c68b7e99cf0a6c6fe4a2182ea07a4041826e93c70f64621469193c6288233fc67f0d22031a1c3c387135533765c08af518390df65f7837c85e32dec07081f905e20e1266bc4b918a2310a261c0bf012e03820c0c4c3090d05a60c081690a1930c65c08951186116260bd858899ab1a2413941d993f2378c0ec440b9c1a102a1d6c3ad16f908865c08b3f142a068210fc21f04420e6a669c663170219dc5078c550971333e44f8510999706dc5ba497382e225ca65ecb810cc60f842554b3197021ae41f0864a8c932e045988648995704fc0904ca580860f042c34c9f9e762f4a64dc8f111ee037a525cb810d1e19320ddc1bb1495326618186630a7932460248770991b0c0c26d4c8b8d9203f25ddc4411776110a643c3030a653216332826e98ff1bac620c17703c9146606f88470a3114b6680852c987702643ba477f8d1e1dfa5e9c90f0f692cc6604864e902b204c40a80de8a5b14b408c8b311a552a0e5428c4115052d861ec866701262d842268be3082107063fe81c0805f1c6461d83b6805300a4017838294371ddc3ba8bd300920b0c0f044918922286a63ec31b0d2a1e9a63cc44d014614921c5cb7b060624ac1c5837c87973b7c1e58ee098ef02b449e442d9dbe10b47704c4d895211d40c94bfb8106038249ec43917f610ea2fdc1ad118d15f60b8853482b3056420b428f881e017420b41ed92da17cc70685fb1c42182c71b861b03da0a3c49486331dae238c776867d1e0224f42be41f192da07c20b1c96d02c503e64b680f8830f25b40c34baf8ce605ec2998c050a69197e50a841395462a1a048c41708260bf404846598cb2197c0634a2992ba2eba34bc6890d2e06824a0c49507aa123a36acb8112a21b522dacb81168625742634275857609d429d45898ce609a20e7c589039e0382146c2cb14521cfc29a42859dbe250477041dd96fe159c626872883a725b47d28b7f0d46387471981dd1d7a3b4c7748eff1e1a3c8479b88c70a9a3ebc49286b70d7a074c19b86c50d9203f47cd8fab1f821f1c14382850b6a0a3423581cd0e2f3eec7de82d31f261c5a619cfb71f72298c6194c7585861dc2635c29504dd31a6137826b058602643b84c679686212a631c88f06fe038262ec7e3038131661d38b78989720445924c4387ba131a4b5c6770cc606823e0cb79167e124a3ddc0ad097610e2113cb8114162cf411347978f761f043cb4145828a25aa619cfb700823ee25d9c67715e6104a4c4cb7d061e110c05c83b48c3b19dc30e81a091a731044da4335815e09e44c484c50871031e10d8217171501f607087ef012601f445e88d3018d0c765bf831d0bfe0c6c602833480a72dec24a830300a524f67888fbf127924ee6cd869312751bd61d186f4833b2c6c0ce4b51962a204457a8794961f2c8434485669603281c0954a4582b6058250dc49b171509c61378bb304e1089e4a887d884430884113825a8563384c1588e14940f01245bd46e391fa23fc37147d995e6066a33cc011002e16dc18a84b70871066e5c084af1866066a334c39b171619ac20846518ca219e22b0c5610cd1071e0e38dce828b05146e847b78f6e3ccc7a647b78fb21eda3dccf510f71207e620881e8ed71cfc52244818902236c3b58c250c2d0f7e1a983df161d22b606788ac8baf175c5bf41bd837a2d42460ca0711811c7e50a8b8114361c7a538c67716011d2627b8748885b24dc1e58941085901062cd8040901f29c45ba411393d2044a34dc94f0d35185618386148d270d6434946dd8e961b7239ac80f0e69226e39186e711361dd261ecb13033530c657b84b898532c5c25c4c1f83462e2a60ec817095d3066170850e982f09442874a57900e2df24a5c73f142a12aa28ac5e30a291e1e4a587868fb71f6c0e048d796fe295c46b8516915b03144a488dd1159300e08384da97fb1ccc0ae478782ae2bdc4088bae8e6b1cd43c34bf3897e123a341c9c30d052ea675a8ebc8253270c4da4125824a2ea40944beb912222ba03ec07700fa09b25e9c77518321dda206c4a9138610341ad4bcb9a7e34f409c4a1980ee28625dfcb4d103d2ed647a89ae96db0a243cb8b7e8ad73b2c48f8ec881fb15ac07e481f96f223f447f8adb01be207c2884b6b971617b410d8258969b2de44108a5295b723f41d34a6185a63eac7c98f9894a72de428982d711422dd402b8120943301f4135489996f22274443851290f31ff450c8a7c90d3278c4e189ba8d532df447086a883d307a45d281e690ab))) (q (q (ReplayFast.packedGroup 6 0x1f1c7df8faf0a9a231c69c8aa9066e26940e0847d00921be44598ccb169222cc3ff8bc305862dfc50189c311fa207c45b873317fa1f5c5268a1b0e7a0f1441f88430e59070647f88fd116e0e9c4898a830fc628fc0e0447d8e66344c296868b054a1f5c3bb888b1bd2179c35b8d3d0d7a1f14202c9fd01ea1c2a1dec8ff11fa22dc5a48b7f1142279c4ea8747074e244c54188810fc6221c4ce43999be6290a1c2c0f50415068e4298ff303450d3601e81e0864b110c21f830f114d0c8e221898f0f3d0bc65bd804307820e0a0e4cb7f0b61068e7d781439f7e1f1c524410f96fa0a5c3f781f9013f0c3c1da408582862e2a004cb790012120c239847d0912162c2468b7f16f62cec357808516f6162c3008ccb0bca23fc5ba81b3013e280c3d580e515f9027e24484830c02162c66585e511ea2df40d881b3164607fc0fe88fd11fe11cc23e8a830596136c283838f0392072c0d981b1116e25dc66788a111161c4406e8b190c3e18ac13484050885021609b8b75021e0e640428b0d013d021609b81a316f60b944e1838f07322c342ef813716f60ef42838049010a07e40ba82ed181e0b0c5c587710cb60abc45f410f83460b94241847d0912162c5bf860116fa181c47a860d10f2179419287ff1322043c57e866502f6177c00a80e5015214d429980df0c5602f446d83230871027e11b8b22810b263c315867b1632041c607816f01ba021404f850a826f2bec5bd400996fe16c45ba8b79069a00245bf8b7b026e177c11c8237104a2dec19f8bab16920fac25b8601144e141406e80eb062a143c3188679131e02bc5fe83a70bca22cc47a82ed092104de5bf8009069a2de45a48b750b26280c5bd8bab0c0617b41f584b70c0225cc68089890596178c5d28a87150a23fc47e8adb116e1d1c5fe80af070a0ae45bd833f042e0b3c0f4811f024205d40b78475120604ec09b82f0931300241a68b750bda180c5bf8b791692164c4b98c0289232624070438596f60cfc24881070709340633d865b0c9d2b665bd833f15b12c6e5bf8a03184a2c6c4ce4add84f20c5456e89f898072dec19f83eb02f61924607867b0922136c0838661858219822c9cb7b0c0617b4332817b0bbe14cc60788c916f6177c0bd8665067e0fac25b8c030582164c56c4c038cca2dec19f83eb180619ec16d8649189609ba2c9c67b0b2a164c166864901c210fc6258892980712443308c028a0b2dec19f8505007a11d42834b21957a2a4a57dc4db174a0e124ceca8f16fe21ac3918b0b076d20ee32d810686c70d8c4d2434d8c022dfc6658b791692179447e88ff069a00245ba8057036607f40d883eb096e22dc24988a10e22037418a88ed0a1d1c4606980a9023d179653e8a8109ca280c1658a6480132dfc2d88b7b09762df447a89c30c020fac0048b7b16fa23d43008ccb16f22d245408a7d09ca17946278a6480132de45a48a5d021e19940bd85df0a6614d439f84e509de13b44818b75181e11040728239070202a404283a7013223ac50d87bf16fe236c3de860100121c4402084808013057c2ef817b16f22d2452e83eb0976270c5bf86010c92002433d8b21092234045a780e5070202a404283a7013223ac3de88db1436120469887bf008116c65c08b3d142a2de423c444189de23b45a78990821f2de45a483eb097623d45bf869b140629f45438ab30ffe0e9c5478b7f14062d2447a89c3137616c444c8bfd015e27844e98b7f0e461f9457d8b0b076e185c41d8279021e267422045f58b32166c07044f3970223b42fa43f187e213ca69ccf0f1e4234de14c8f368fb71f8c3ed4d0381be1c24095497394062cfc681423b847625ca699c23713fd0d9e1b387029a632dfc3f08a630e51312e57b8c4a9a5f02a406e4d2d815a21ba693c9db11ea26da07cc0f902c62aa4692c42b1d65348e1bd85909a432cf436a4c1d97022bdc60e4d1f8b2e185a68ecb79167e1fe440b85109a3703d43d248d195d223ba45dc8d1117534564108d08983f309460f413396f601240994d0f878a1dd255ececb16fa2dec75a842b1579175e2eb8b7e9a17270c3b84867900e219a684c74b17f9340624788f50992270c5a489ba917f026439d826a90cf22fc506886699df22fc433441b88361642675c2370a191d3e4a3874e983f0c7c19488d496af1f944dd47478e661d1a510c2c3112228822d8c5b1116d23565bf8a410c2e0a8446a8b298fc21642286c16f0a19175e58f85d6958b2e041f08ac48ed705ec3b54a99967a297647a88689403297452f8b8c93f32dfc68480de8b3f167c5bc4937926e1642282cb7b007a14141cc83828e2f2dfc7d28fab0e2d04ce28383830266307a4efc94713be04a23b5c67715e614d22cfc76b12a2167a302c2c30a21074e500860503a507b63028a0103d90ce650083388adf28042b7455b940218142ad496d93f2340459441f79a0227e40fb40f99a0227e407c436b9a0227e41b5429f9a0227e414f43658c0a27e4680896d06c90d8e68089f906c5179e68089f916ad06ae68089f903550466680811883af27e468081d68b6727e42f3411593f2045454c41db8c0a27e4680896d03b516c646d89268b3f1dac0bd8cef167e16a42cf85b10b6616bc5ba8ceb0f1a2dfc6858d0d8cee19942574d0b8a6a340e579884a99df1dac4114c0f8572085c0f34ae1874e) (ReplayFast.packedGroup 6 0x12aa04ec09d16f62dfc190409d96f2002404e8b81167e2cca053c08d014d0b6e5bf87e30bad02765bc8009013a1d3a092c5e71349027604e80c396f632b2060c8ad074d02765bc8b49024a02745ba8b7d0bda180c5bc80090c0203045bc8601018629f45be809d16960b2c5ba800916f60cfc6658b7f0c022c7c42883a711ba22ec2b387e113862dec445873b12760eec3b888fb009216440778c7f03f104965bc8b490c022de40618b7f001222b453e898281872df423e809d16ea17b43018b79001218044b98b4901832dec2ef866502f614cc24d833f05e22dfc58f8d15131222cc37c8049007a2bf411c837f0b62223c13482db01c207e404c806100c62b6407a8599026e030c060802f138a04943f087d6931305ec5bd85df16fe332c1d38c0f11ba347c56c497396f20024300898f1a2a2b6a39ac897110e1c8a1dec3bd1f6d028609c80a088fb2de44458009169223f447f88150a221cd204ecb7516fa2dec5bc80090c0233dc5a4890111fa23fc23e89731312177c178809d16f2002467b88fd131218044c7ca83131d02760bd86650a6626440d98afd01ca08e4489809c93232d245bd85df16fa2eac300866502f62df45bf8b1f1a2a22cc4fc81e105da09e401e83b515fa07e411c888e813b05ec5bf88b30fc60dfc447809d005d263e47f88fd16fe345445b891318ba1f8c517802e93132de40048983874e34524b9c8ff11fa270c5a48b7b01da205402489730e6b0e9c39a49738c0a1be249dc983070524de70e838683ef07dc4d5492790161e12469c663040a2f6a45fc66511da12aa39cc9db06ed01f639c866700f9229e4ed8bb4912b1f1c235488191a626da08ec11d0f7121d60f38b9f03c9070e0e18a6890d310745b9482d91421cf2415c6eb03c9203651f8a2b16951f9e2148e1c8fb712741c447d996ea36bc10e81628b27164c22147d78f4a1dda2e3cd3f027e34f2235c287039a2a5c23585c7152a06a23e0c2eb0de91ece29e8bc50a6d1ea616685368283222c6674085828202120a9c1530a251e16445873d02a730ac0a9464997020fac324460d8c1a269207cc20b01f11cb616181e88e2b010c509423b836208ea36bc4d500161e1438a46bd800a0c7c1948b528cdf3b2476941439f5e15bc4928f991f260b4c0a14631969223d45af461180b21842310c8ed197918365a286bc8bcb20343ed45398a72302429945779d6a2dec5be8ecb08562b222a9cedf1dc20a1449b45459a1e1dc2285c67b04c9010653180408a0b2c6c46a4453952622ac5ac43f39da62dca1ccc399053638721e9c3d5073614920ffc0f301c10026004815196922de2004cb7b001218045bc859707e618c41e9850502a200241e98b750bfe2df443441518976114c53e8b81066212ec229882302a21f045ba82d7036207fa0a8c4bb08a61cfc45989f702be05ec0158b750bfa0542229c17b19962dd42f585fd144e0546607817b0a8a2e04411855302a21f9c4fb853501c2151c33780a308a610ea282c3f30a150f4e1f9859716f200241e983f317022de436b882d1056244a1e9c17b0aee2e0441185530a0a1dac51288ef197e2df440383d31086124a2bbcb810ffa29cc5ba85050bfe20b452b454196fa32fa282c17b170212bc686876b0a8214ca0a8c1510aee1cfc686853287e718c425d863116f2180400485970a0a18845af87ff19962dd45e6868916f61794075892704f20fcc39689910c1a34cc06e45e599962f341d380e50e5a179239ec80b1116144a396cbcd06962d3c3068d328c632de467b862180122dd42ff8b6289371abc24d86608c3f0e9c45b88748c1b1a242aa83f30df91796072868910422ff44c880af0dfa34cc3d945c189be0b8c4aa45b182f632122cbc5df16f5164e4c788948b172d3c4fd458187762d022a9c73f0a82066c33b85328a8b154c2a289f68a172e0450587d88a0b137c532449185a21702241c17f13fd00265bd8009195911f62648395136a12a409b43c5861e148a19dc3bb06750ef62fa8fb88703208c3e0432592060e02136c26b178609b2146c6eb0fa508d61468a8083ff07fc0d9871101b9072612d8324826711ac54a410f9d7e3b4a04fc72115c9002630089c3001207245ba813304661a3c5bc8b490f5233dc4da8b7d120213245bd809f02f6177c47e88ff169222dc0878b7b138607a43e982c300921f5c40f41d98366070601e87d2813f07d404f410f8d1e25dc0d881b3108a08d456e87a6814b2df418783bb0769027e5be8bab043207cc10a810f0522029404f413396ea072400489c316fe18045bc8b490f5233dc4da8b7d120223fc47e84c90c062dec45b8adf02662dfc0e4800916f233dc5bd8adf13862d244da87a916ea3d0c3008ecb16fa37f410e8d130a5a24ec5348d9b1c5207046d78a930d16076455e413382f619942ef8533077a0b0c15c88b30582293456d8bfd0fae210c41f81330b2e0eda1decb7d12022dec2ef82f10cca05ec2998bab0df200f457e80e50472207c445888f06fe027e0fc809f01c107661528b348383366c3ae814503b229e4689852d127629a46fb85f31c161d9c0f88eb50c162dec215861b1c5238dc4cd89291dae3bb453386211e263c6479289091036243c2a18daf12022d2410e89c31f4a2dfc7e382d312e60ef433e8ff31a561f5454b85c70bbe06a41788a950b02)) (q (ReplayFast.packedGroup 6 0x254049809901d618fc606889f130e032420384a916f617541778b75036a208c558896702ba130c44c884306322dfc5028b7f107e228c55a82a0956306d45bd85d516f216b417683a70c09101e075819312ce2b5c2d68406930f18fc606850f12370d1c5bd466981262de404a809916ea06d437585f900ae0aa44488b708203005c00a84a9126a2dec0808c168987246c52682ec880f2dd45bd82a98dd606d42ea8a270fa603840248c7510610436044863f0c46190435c8c0d113e09b408682fb081e016c208813116f612a400b80eb002a175412884a70a1e04040c9896715ae16b45ba81b50dd6289c3e980e1009231d43f84131802e004400a814a821b1ae4044863f0c461904136889f181a1acc3568b7b002e03ac00a85d504a20bdc46688730a1e103c080813109520434155837916fa064c2038ad70b5a2dd40da828c821b0bdc00b801504a2143c08085d501d6261c2038ad70b5a2dd40da8a270dd6038426182a90cd217a40864987802e004400a819302972ac45be40898112052a44ac7350a2d022631f86b9113e25440448b7d120920060bd88008e2f3e947cd8fab0e2e3f0444a47a78d1e1e9a27ecb7d0c02056c267898686670bdc1308b18811313f4199405d80ba00dc21f4075811201d421f487380be21cc02d47fb86b21fea5dac01f0032028c12d843e974b00dc0258410973f1cec4e1877497272df44ed88f511c20e3202dc05f00b6104255fc2c30a612aee4038d029493028c292808902410ade19182b68fcf2f2c2e380e083af14b41ac8db716ee37cc0eb87e703ed21ee3e3887a915f2cfc1d388ae88fb11f47db487b8f962924557889f17ad08a65c086db167a12ba111cdc11b862dd411482228f1f02bc3c7811e8b6b01ac05d883c83c30b0c0bd81e087332e0459e895d10f50e1e5c08b130b69083621f84c90719013e10c804f04190a9612d870518810a7e55d8abf054104ee1718573009a0b3c09d812283ef14b41ac8db716ee1a2c15283991bd20a7c0fb8ce7070d2be657c856496df06ec2ea85c296b322445a48cf296a701e4035853892f325e429a4213811601e41094b1b85ae2c6a1f4c283095d0d4e1f48352966b0eec59a49f992a227e259dc7ef15f52cd618781a486432d9419046d59702205c5a186d494cf02845334b2381c60a0a58ecb81104630a2111c22301c10ee607081f9009e0ee236cc2d10db12be65bf8fa705122be258dc14d02c12bee0c182908cf3015c1688678922f2dfc48f8917136d2b763428b8a95b308cc347826483031a140c04abd8baa0eca33cc4c51a59124602b868f092202b433c8902891f12dc24744b9897231542574a9791161442549ce1d12e52a0e0d780e08b17162c06e4a798e7e29f232dc1191a561792285c65b0a1526de30b8c250e311f761b38610801300242cb43ff86221f741ff454196fe280c4db42f1929e254c5a483a709c900265ba85410b3e18045bc894f12a62d241d38a930bfe2dfc0048b5f140623fc4898a83116e28fc62e400996ea2a4c2ff8b7f17562de42a0894f12a60e9c5a4800914f2240447a88ff12260bc45bd87ab116e31740be8539098a029454b8a790a822de44a98a999116207a54bc8b30cca1be401e8afd0472318a54ac88f01c129e63008b790a82253c2cf8953074e2d240048a78952718045bc8541129e167c4a983a7169200245be878711ea29e62728a6494cf04fc0704787929e254c3b5c3a70c61132e59f87868013299c5c0895116f22e0459f88230012132c599873f0ed6165a533cb7917022dd42f88b7f14ce31141104a6796ea17c453342219702208c58a822094eb2e045a18c308ca3243c3284a6982322d9a533c59f0139298e4c4836b085227ba11ac23514f9019615f806486a70d4c58c47a58f4a34aa1f9cb7d1d9610ac1f94a5781360372521c5cf02f619cc29f4a2b8146049a514c6cd18cd0fee13c83fa944b0fac51247db808a1f6a512c4bb06091ee679b87b88e0300c43804a0d95c6082a504c0cd17e5280679c87b893f7240c5f949f995e6263a376c66707b21bb242cc60504d10c1634783048a83167c2a0418796f60d240c343ff9016216441b43f987f20ffc21f49d595e6319a4e2cb7f162633ea4dbcb7f183e1af24d5c03d05c122364468b2e934b302c255499b867e2fca456ca0d1159167608c868a850b2dcc5c98285066e16744f74541813a2de42a0800883533e6c7d58fc10f8e0a1c5ee81a9026626460e682891f7510ee05f830f0875263e5028c66873337a46f886a3073111ae7dd846a931337a4092c29f13de339c0924983963a29d2433c7fd10ce0e9a3e0cf27193d15063a785408f2b2c5c3ca46e3967a1b8c5144091894e02422a4c2e70f8107c60f885488c1707c430541c7838e29e20a2c14514f125ce71c899a9277373453446218c422e023c2c78516f11cf639e8b78924f249c5bc48fb929a3422469c951153122b64a48cee905b32945bd47e199ae2e023bfc77f17011f5e4ed8b7d0992015c153448189022dfa312c73f0c490d8648083608bcb20b45bc423b89de08ea270ca090bc9126e2f1849a82a7054c5bc402f805e2dfa1efc4e107bd06f60de8b748c1f0164307470d80b22dbc386462784f2189a261c05f098504be0978219009a01c22f3c5f50a71166647688d288fb28047dc43218cca) (ReplayFast.packedGroup 6 0x253468a445b88b63cb2313cb7b092a25fa268c8bd090b024c466447f987a2e0223ac01d0032088a1f4c023003e088a1e4cb79102e2a5a0cfc967158d055633b8155180a321a04fc25b1775014e0cf809e800f2dec2ef830302f619cc29f8007170207cc4d68485135211d448088ff11fa282c02983c91702282c5bc82d887932dfc1718b79051e2bcc1f4431797022c5439341f396f607be0bd83c8827f2dec021872480e7282c66e4007800e23d45be8b7b090a01cc11b81ee800f2dd447e8b7911fe22dc47a8b7d16f6001c3338ad3135a12144d089a908fe11d448081f300ae0c5c0b781b113fe05fc09f8099132504fe0ae80af10e60294375872d027d0cd619a8566862f121448180e5066507ce47a8b7d16f6121448980e701a607be4818332800f001c23f88f516f62df45ba80d518260c5c4818b650e5d001e5bc8ad3135a26844d4848d08fe240456b88f511fe23f45bd8b7d16ea22dc06a890300ae039c0d889131332057447d80af014a07bc47e88ff16f222dc5bd88f5111603b454b873d0a8a01242ed8a6b14e620fc42187030ace001c268862683df126c5b2816f19d605fc09f82c303d207cc10b86eb03de0a9c0c0883b111d04fe3ba8b4d027e04e407043c98bbe0f2256bcb7b11ea12145be8c5a95a726b4565cb79158b1fe4515472587821c92558cb6505b1290e0fc81a494572de45f543e987d22e02506c3db00762fea4ccc733122506965be83b51756069225cc4b91701264e18187ae93232d8c4808abd16f5263e5c08b651589200633982fb1001261e00884eb89ce1d52118c08d046209a214ac295042a13aa232c4dd01c20b8c1808a4288b73cbc22d8464921b2244510813091cb205c57a81a089a7012426948c3820e0a9a05cc2fd168202e449a438187022de2335c4bf00ae2d6a186c09304d50bce179830c8a6f19ac2338b5c85230bec29b405f8cce0f84207404b80be012c1484669942a19a201dc3db00760582441c4a3185a124a43fcb7505ae05340048b1b10fb2f4410448738126306a3dec7bd170121665c08b4312ba1ef658e8c5116651de660c80dc86572d0c1954757898a0482395c279121a133a38acb7b0b9a3232369c1f905561b3e049826c8d57257c4534669967a30422d5c87f0ef21dcc04c84a9081d153e26484bb136501ae0358267010601bc4074529932626645c6443d96f60f0438a43fd94c628344f743ad84f2238421e42a99702204458a86ce845712943368303082d075e0eb8b2e81ff04cc38b872b132102ee40b8b2a80ff0a5457d406b80d602ec407402590fa0374028839c80232dec0088025113e1ae400889010df62dec2d585bf0baa01fc31f86230c8209b4466887308922dd456888cf1032289a012c08d0126009412840118d722dec03f86230c821ab4359889f002209b415480ff0c82188c03f801104da0d6c35c8b7b0c7e1ab4359889f081e12a41158b7912ca259c56b83a70a2108ae0c9822a81ff1904311807f002209b42df8b790d722dec2ea863f0d5a1acc44f8891144203fc5bd82a992a20cac4e1822b936a2df426482ab075a2dd207fc8cd0456096a008c35b0d722dec2ea80110c7e18bc44f808d0126009406e803d0b0e141c25483fd05520eec07f8b7d0a4625740c942a996f2208c0498095013219a45be819312ca259c2d682a916e9109e049887304d9059e254825b119a105c049816682fb05f42138858896b2dd437580e1030a20f223dc18f05a20a4203fc07f06b511de3ab891a845b1b3406f86db0f7904c651380e081231c14048407f845a12a40988b7d16f2205c31f8623181a227c5ba85f91186270c54b828f16f604dc2ea81f900fe1ff43ff851b08371b6c5a8422d96ea106c317895d0c7e04c45be84c5176a06d42fc8057021a1bac382822c88372de440b86b9113e26c453d8a9687e3173c2be412d825a28aa098c6b9113e04c4195c95112090ade5bf821504321bac18982b6826316f45bc88170c7e188c35c889f07e203d4195863f0c5e1ae444f879d02610cae195863f0c46101e22482dc86572a5c445844906550fc65ba81b516f2205c31f86230c5e1ab435983f111161d4c16b840700a2106c2f888e50a060a8c0b088cf0a461bac4e0854f00b612d435580c68837101c44f86b916fe2c5420d8ad3130e064a20dc89f181a188c2038b79102e106c5bf8b7500a22de440b888b0ea60b5c0da8215080214a4369814d00f201ac2b387b311b62bd44c789670b5a2dec01e81e488372dd431f8623113e2dec02881b50baa00f4586841b12ca259c2d68a271105106e62685068657104420b809909521dc42a2877503260cac5698acb15821b6c23b8427054220dc23d841a930f12a44bf4407913e2de440b8a97080e246e4b28967074d220e12d84c381c2024c2084407913e1ae4311863f0022064c254828f004a263406e43f18d72227c098414b851e01fa008c2fb00222dfc48d83f082632574453408985ae2392008c91b113e303435c86230c7e022400882fb0262052c5bc881701d6259c18cc3a7152d052e5bc814b051e2dec2ea807f06172bd44c7414b8952064a086cb79102e222c5b8410196f2220c44e85128023004417b8b7a8023005c0088015181a052c35c80890c7e18bc606889f021a04040c9895d08920c2c291410d8c4620045bc86b9021a))))) (q (q (q (ReplayFast.packedGroup 6 0x23d420948d196122342197ca0b065d2b3e6908b80948329045bf4a698c9e3034132426f818a0b9c581407b82ea01ec137498d8cee199c110448584b612140704897886a2a223d6c7ff0de91e4e3d6876f8d1e1dba0c0c60303011dbe1ec81c88a531eb45ba4519910e225c5c6449991ba1462203c5291e590f9e1f3898c80bf2e044d284ab16fe1cfc27383c2807f29a401f81c318e62d9c2968d1316ea017c01f8b7d038631cc5b3852d1a2608dc41282390ede2d3c5bd405f8f262d945be8b79104a03ac611876f074e1ff45d5809509320bec02f403f97f608cc6fe81c31bd237c47038e29165e38746398b670a5a344c5ec8b7916ea20946118beb0ffa00fc0758b65159e2dea01fc3a7175600fc18083d9080d00fe15f89fd007e02ca5fdcb79114220943c2468b8a5a1a2a5f5c8251996308c534c1c31a5629a4639476f96f22f143b78bdd96921a421ffc88b0e762bfc1ff40f781ee0e725eacb490e5924be02b84bf10dd16ee5ba818f0b75078e147840f0dd603ec0f1423f84f21aea059ce13056a08fc49740ab815602cc22141ff9796171c0ff820a979b36dc5bb4b2b9c522e12521c0af0e96131449e450f868e143a1c3ca05070d215e451885692d32df4010802314850076011801d16551ca6189830f12d1145e5bf851718a61ca25e2cb791142054a142c41d05092cb659689c7188d2f0e7058e20880b171c20249b5988e26d44af891291b32404416428591b20a123cccb8107b21e6237dcb430df52eee5be83b5075e180458d4bab85ce0e8c3a347e187ba0f643f0409f87aa027a521c4b714852d760bf821096a3270c3bdc73b0ef52d065a48b408e431c845c68ae715c912ce2598b8a969b1fdc36d43b195460ec427e4b418726270c47f83a31101290652086ba966b2a8c47a8b4a966720b40e4405d84b6038402e88cc9657096c17e833a963b26fc4404b1b92020d045af4b1999aa1a5a18ac3150e0d1eb60c182150f59162e17b858a8107010c10c81e280f701ec04181e688ff11fc5c04b139692229a362c8910d892c364df8b8c8d8b1fe436246719692270c3818913188d1456338851488c33cb42308f2e95230b2c54882ec96070e9c6104afb85962a44513443790d610da56ecb43151e225c4e38aed022113863fe84e0895f12bc5c04a458c022912294c5291e5d2b660bc8c6a94872df419f8a428c3b2f0430e44c791ea131a065c4a9136500c6065803101b929562ef8a5495af02644664ad384b6233210fcb7504b600ec02685f7043e203a52ac9f30e0a096c0218a549583013465546a78cc61a9a55ec7e5137e26ca3c6c5cd0f192aee5bd84a7008a24aa555cf9310a5022e2e685f90b8501e604580790f59286e18181a686a70bec1a94a118f5631724e2c5cd0b3e170a431c863155526de68d80e09263286c5bd48f7800e26ea1e3c663078e0c0c52d853e91d32dec2ea834110591f365bc87f90f9910f65bd83030879024604881e2804f0b5c5ba804d004e06f4697841e91b328445b9424b8cb62d9a122c1bf0baa00f4513824504b609262ea82150fa5091612486f7048a090c46642498492092c466434d8baa11b40bd834c8db32dd40df80510db117be5ba87050f59100e5bf85ef09e2100a353c6890d4d21ce26f85730a7505b60b68b7c8f5b2dd41ed8bab04211c7650b88fd150d1aee4db8b7e8d53037c46c85188cbf0c2438e44af941612ba2c2cb79167e144227dc68907b21e72257caf5095d13d633b8ac10a39135e2ea82511331134e06e846d19d90dde69f87ad1a7900ce24a8032825725744ed88f702562cf44dd412b967a0ddc09544c7942a0f0e5518a7c86ef0ba417388e916f623844ed832d06ee0cb42548b7b11ee131c537838d12620f0c38a44c789522dec32f8aa305960e3449883c319190dde19f86a886a30f54439412b96f623dc5bc855906a20ba417388e9095223844ed8a1515462a24165812b00b22dd45518a15151216141658b7b06a2276c4ae81b506ee0d445bc898716650dde1bb84d709ea2de44ae8b331046095c63386b909260b5c44e84c7171a13ec4e2412b96f60e34498812b0786134a2acc0c505ce285455186ba898f2dd42f8878d0ab2058223fcb1308fe30bc2634a71918e34da395c2d70e551a7641288170ec5185630a8a710d3a2c0a456c8f3115926965c089a50c9d2a5e5518b7c94cf1a3c05682d110ee048403a80e083bb2f0434481dc9443205c4458a3880cf1d0403349d5816602fc299497f96f60d3c4bf42258d1e089436d8b808ec70afc3b149a18d662e2a4cec67b15b921d60bb821510e9255e5c08957183926660da878c861b19cc186494d8a22144c5ba82d700ae06dc0b04941882e12a424a89b08b6b2b342da8532921b12ec4a041c7838e37040a2875d17a91afe5bc8b490d7d176e5bd80490bb523ee445890c886b313c4ce417d886a05f23d6c7ad14cd162e2db858a917f0e9c55d40b981722dea0ebc88b144106ae0d581d6915f22bc5bc432186422e0245ec8bf17010ffe00283fe907725444ea479592ba1e5236cc6d916e9013e0278b7488ef2cfc23b41e19122078227ecaa309f91e3e59a8b7c8e5f2b645c0450b8a162e02396ca9716f11c5e1a08abc835306a438b46078c02181a257cb8103423124257472b91062de2393c9010e551c9616b878e8e07) (q (ReplayFast.packedGroup 6 0x2b9c5768899011e2a7c24084f10be22dba047cb57137e1342034cb7d018a033c000822d0db601a45bc8a29011e28cc5518480811f2df406280cf000208b418386db16f228a45a1819312e219dc25487df00d22c5450e88db16f6139c4b885710cee0c1c2e683a5154614f435d882714be098c30a40698cca2dec5ba84f116fa03140678001045a0c1c47886db143a236c00880eb16f22d0c514819312e212a434483d90fbe25040598069175a2a8c047865f048a081a047c307011e1aa612886a892e7173c532419d966e2a840ce496d8b9e00aa4b1c1b50baa289a4acca070fa524ee2ea8b08925b3c6469c45538aa62dec2158b7c87970f2c5bd490997f232e464b48f386361a542628c768d9f0a5c367433995560ce238acb7b0b9a1c542c38c9091cb23fc58048d196f60eec17f8382910718045ba82d1031e01340b0487d91fe284448942db8e7e137c16d452d8a5a24ec436cdaf0d1505860b08b7488bb11743754851945a019a0a1c54d028520ee1688b8888ab2bcc4a8884a88a31bac2288455018d1d0e3a18b78840f0f643448b65040d20763458b448ff70e8c0c947ed874624123a1c74314551e7e26489db139106165ba83db04b206143c9c04d04b51df64ed895f13150cee17f833a8de332644bc879e84bb0ef434087d517ea2abc3e38fbf1f5e3e9426f825c863b0c745bf4119823224ec6d7859c8b6716cc3be42c98d6e1d9c2f986470de1088e11182c88e431e4c5ba44d1940a1c82251c4930946220c41282c309a11ea67768bc88f1b387c4b941c7838e37da08ac1c7022905160a28df48ecf05146fb46b7828a0452351c96d0d451a4e4b686b68b1725b46f9452d8a5a1a4a1acc52d06b1046608c8692891f240c2474015802a162a313c62716f50cce00a833281170d0404546a989ba1e32033cc9b0d51004e00980668b77285c2dd474791a22e02286ca7516e906e60dc850c8dc72f545bc4387870e2e02353c8e5170116062c08b7a8cb70f64353407380e62e02271c1b109c517162e28b78814f034c05343ed87da0c9231bc9590e8d168e4968b74803b0c3c00e43d79c5236bc0e38dfd0b46196c4cb87fb07ad092e5bc8b3f049501ce59f8072849736bc0e381c30c6e38a44cb8b8504961b8a3b2c96310a11bc65c2899687af0f5c5c246e39bee37cc20546dd89e2266218ec18f0639191e6fe8429178518de08a8c9287af37dc7058766862b0f5c18a462996f2179e45089268b4737f408a85a30be610a46f48df48bc328fc7c945cb897610dc05180d3170501d605180750241138e0c584e28b8b222468e40a787c6029a2ddc8f31745166e0ad860116ea08245e88a448af70c044ea841081df03bc1de4579945e2c4229ac4ef1039134e0bf825a866f2cfc50a882312d50b267c98f991f622c1449287c7050e2fd409981cd01fe03f43648aa9066e298c2e383bd01c23eec1648faa81ff3e4c7cc8b050f8e0a1c07f8bf485933e9426f82c888a7286444988ea816b2a8c05a42d5889221b210fc25b174d02d652885670af614f2047c44716ea19dc04780b50a6a1fb42e584d3043e0b3c16a845289a72b342cd85790c021aea243c5f7090d06ee0dd84d28b6f0c1c2f3449d87aa30da019cb750bfe063c01982d100ae21f2229cc070f5217120abcb8102ae2b3a1f9c3f308a62dca247c5b714ad10de051807511d50cd65ba80c7036a20f2103c6670165074e4a38d26816729a400884f10ca9001e5ba8b791686001c41287cd0979001e00386410c8a18a44128d130a5a0d640a28115066a37a411b82391bea2de471485f316862dd43fd8df10d962e140f888f50f9a2dec309803f16ce264459085e117922f3c059864516f607bc412864516f22d0c5ba848f0f9a2dec47a80570c8e18dc48081d3000e2094322864116f22d0c5ba89d116fe285441d8967164a2b9c56e8b15091e26445bd88990c8e18a43d786dd0132233421b8a6b093a2de45a187af15ba2dfc50a87650de2277439182070c2d127628982d711461c8c017814d0bdd10de50a849d16f1074e2628315014a2ed45b286eb007a177c3e940b391fe23f40ab88af15b60b0c2498ab7114602cc4ae87af0dc62b9c21b8c3f16fd02ce3148239046e19140038b7b11fa22bc1618ab711fe055c32089911f8e23d42158ecb1d6a015c1198dfd1c522de47a1864712023c644e884c5014a3c945bf8909103620ec4878f050a860c5414c8b6503a606cc01e80b2893b161424988a3086d123e3228b7516f6191c48081b3062a2d9219acb750c8e18dc4128b791686222c39e872d103e29cc5358967158e20fc4218c3f066900ce5ba80570bfe16ea003cb7b135a269c4d486451202001c323864116f6240424e8a08800f001c32086470066123a4e8cb75187d1ac611c8b650d6120a618d8a428e8f20a43a347af93a22c72231c08d0f5d0f4e16a83d288bb118c22e80c696130d2435c85c2864b0054009832494eb015c377492d836a008c00f801b0be212d2286c4ff0a191b565c086d518aa29d2494c6770cc60aa43668b80885b34fc69e8bcb0f7e10b228cc96f105910de44384370a311ca612d80e10e52110a2f0cecb0bc1189e2ef83030afa1254313869902951a4625484950d21058643e81608c273b2c5be86130c36349449445e1925a1782581c2ff01c1178676b85e08827) (ReplayFast.packedGroup 6 0x1d5c09c881f0e621dd2005c077169212e45bd84a517c612840148705042e086c10a821909520b5c02c8c47136613243c8800b01e22dfc0508b81133a110c03a8ba70dd61ca444e830f0206177c5be89d3016a280c35d8a87151e1c8a05ac17b0a7102865a489b10f9e02d203bcb4909722dec25384a517c612840148705042a0864254888b01422e04064835f00ee1acc32c872d15a60af4401809906f61dd42ed87810fb901de44584b9095200a45bd84a1094a02840648901170217545f1821505ae016403b8b7b097212a401484a1094a028447a80c880ef2df403b81810cb1032610b821b1702267410a821905ae26cc26480c90d66303432c8ad3049e0992064c21704362e044ce82150432121c32c8ad3049e193a050cb7b0baa12e45f18029042a12a44458059019224041af8c3f16fe028403b8cd312ce24a2050c35f1222064c4858967014103c610a82190cfe2702064c4b9095226c44b287cf111622ba050cb7f162a1b6c3668d06806303c407b4029897212a416b888b00b22dec24a84a7005200c444f877b04b20a8c108860116fe0534064805905ae00c405040c9940609ec0648b7f1406222c63786bd0826002c48a89d3151e1c643738a5911361dcc39b8d22806300a425c8b7b094e125425482d711160164088802916f60b5c02c81b50c2a203c12c82a316fa05345a4803082232d243778259054608443008b7f029a280c13d80c916922dfc5018495095231bc209891514621c62064c8a1113a228c27080c906be244c38687310e261514387877081932dfc5018b5f13662a1c19684350e1a13543898773029e0dec2ed4031897212542548c6f0c0212e425484950062228c44e819317022dfc445891513a607742d48435140613d408887230e3100c65bf84b9092a12a457a8a0b05522d0c0c9879712162c9a014c4b916f6129c2528be3092a12a416b80590bbe00c444f877b04b20a8c108860100520b5c02c80310143227c3bd85af04b100a60148b7f113e2dec25384950952222c0f640299702198c5a980a116f62f8c2ef8b5305ca227c2528495095201643488c6f1242057c44f88f50a9e311c16b868f015a24f4014811f0e0203240ca8361038a1b1a0cac48d0d7d057e0af84ef032902865be80a103320b940cac195032e1b0435f419989de15f203bcb7d098a01dc5bd40a196f60b5c44580590d1e0664480882d15a6096c04c82bd0eea281c3c0858703f20e540504199988e26cc2648b33073e1e9a0afc5df16a6198c64c857d02be06640ca40298dbe311c4d984c9083e00a4533403189722dec253849509520b5c445805900622e045a1877b04b20a8c3008b7f03da0b5c02c8031170212e45bd8615038e2df20f6c653142a071c47e835f06ce1dc43988318838f2d0c24a84a9032604564b380b592ca0c62018cb7b0bbe12e42538d1317c61254254821d05ae222c02c8663016a2d24377825905460844300814d16a6183c13e84b909522dec24a8be30bbe198c44580b500b20b5c5a486ef054609643008211029a2d4c3078ff31f4a2dfc7e38f931b5e08742538d1306b236dc5bb81c71e863ad414c8f05022a1a4447a8c6f188e1324483891512423c647708ec903da198c5bd85df0efe2f6c11d80ad14ce20ec11e811f006200a20f6c4290a3a1cfc49f8b0f1b3601d4714868b168e07b41de8a1e84fb2df413e84c5071e240403b438f9e0a3b2c5bd8b7d08563ad46d7811506b236dc5bb81c70be6191c305861b154a22846958dfd1fe62d247e38f931e860a6462389b31e3218cc47181f30e7e139449f832d1b361c34714868b0ad22e145a389f513b2223436b838f0ab501de41680a515a603845d2807714a50e3e69f8a6284fb198c5bd85df0d1e1dfc5ed823b047a09f413088ed105a2e3c12d838f072a111228ec5df16a6198c64c857d0a3a057c0ca86850333066430486068c1f2dfc50a860f11ea1e5a307c65316fa24041af882d06ce096c15e436786f61b4430783670bb5194e50a8b49136229f443c832d0db502d63318b7b0bbe0b5c02c81b50c2a203c273825905462df40a689910c022dfc3cb8653178231bc48a845901691e5e5a189b31362245459344b9969212e2353cb81140a1a9a3bdc1b70e59170e12885c28e4b0c0c33184168e1f053c2ed46ef99961cb2368c8090e1d197e3ee85da8c2b06d437744b996f61cb419682d700b21ff43fc81b7060624d43828a5505462dfc30a8b810db612e412f86d08c2b295412f840f8606198c20745638abe158c0b045b98e4a249a2c1c901067e2a5c53e4571874e21c45fe44819546120229ec73f199616e453e448191062dfa22aca0508a911f64a88ae488df0f8424a899a826b04d45a843f18f2e2db43e1847c866f2fb42c18bc6837f06fc5ba42dd87e62dea15ec41705ba104404c84a911161dc2131caa31725091626489db015a21da116cb7f09be0af2103c901095211bc4d840c591161dea045c4e70115023e06f83a718b902063458b4513de3b245be8ac9085a058a000c00116f501a60548080800301a4008800106922432000c08f09ce01a45be80eb018a033c000890316f22c5419b83f1060e08b20b5cebf083902ce11b816b01c1023e0758b7d16ea01a400080c50db61a6c4608b7b109e12541a488f1019e08b400883e716f22d0c12b8a291466))) (q (q (ReplayFast.packedGroup 6 0x66c08641858e0a144c28882d7036e06120cdc4b716fe205c59f877b0336288c1ef80571116205c59f8513115e0f440cf89030b71066e5bf83d502ab2cfc40b877b0dc61ff43ff819b0db62ab2086cb7f01f617fc086873f1416288c4458817167e144c4a688af033e259c5bd8843105219d418181ec821b2dfc07d85ff167e205c3bd80570a0630fc262888b0a26043437182d70ffa1ffc064832d0db608a45bd84a919ba177c0aa8cc303a20e2a0cdc5ff00ae131463c879d0dd6043207dcb3f16fa066c50a8aa301f62fa21b1c42d06c503ee0cd8b7d051e2cfc0cd80c516fa0f6444588170a2206dc58a8a1512d603ec47a833916f60c0c4a083ef96aa0b9612f8a54851f0ce45614223809a032207dc19b162a2cfc0628a15102e25ac5be8597111614440db87ff0ffa249c451889907b20a6478c8e291b361d740e187670c8e2e147828ec9043a17946958daf0b3a2d1c44683d31e4a3cec1258c95154a18cc6fe8fc71e8623d41728339121e2dec75a832d1f26212c2a188530606250475e89c709520f3c575828f08922954769875101f62dcc68981ad118e088a19cca15167e131c13787fd0db5066e0cd8329967e2b2a0cdc19b0e7e282c0f9419b96f6066c2f342b78bd60e6a144cabd10d5032e4df886a8107198c2ef84df06062da41ec8a550106105c3cf80ca834f26fc5ab419b96fa066c14c8f191e0a366c3ae8d2b02321d9c3238e29170a0b2410e8b3f1b5e16745a3888d192a2a9431983d31e4a3cec1448b7f102e113c5bf877b0606177c25d83d514aa020c4f98329034d0a2659f888b102e3d0c3bd87530dc623d448782d70ffa1ffc2a1832d0db612a459f803116fe205c55685df141e0c0c14483d9032a13ec26f82b716d20a8c026805c85132dfc1448b3f1f8e3fc466e833883372df44698b7d16f60cac5bf844f0bbe05ec5ce8b3f102e222c37b80430a222cfc57b819b102e2dfc34b87fd0ffe0fbc4ab86190b95113e12f824707da138c63d43ef8ffa1ffc0db895713e608b4070419b87d60fbc0cd44459d7e3b4c1f9444387aa12ec4e04091808a0242194c61d13810c46011802107950bd617a83110aa5001619480050aa5107e00c801b07950f4e75a8cc886332e0440b8318873f2e0458a86a6873b113c4664397925a231a1cacf050532322a197cb3f065d0e3e1ec825b10bd0dee27884d681832b6c06043678e722df21b0cb7b008a129c1818abb17de284a1afc5f109e20d4a1abcb7f154633f21a9c1b512750a164f7828486670b3c1e9432d96861b6c4d8409f809e027a18ecc891e190c6659f84ae8617096449342e58db60c2a15ec8f51546131c2728a4a85532dec392843d04b509f61ec801709da0cca13dc3570d7213aa12cc00b101504e624a8138847b198c2ef8303092a1c940ca833f12f207e43788043071107b62a587b283bb158c4ba41c78692160a0e2cb130d56256c3b541bd95ea1e520cbc517029a166a0cac3030cc60a3a0c0c495067e27ea0b2c40f00c2047a0afcb7b067e189a0abc95b074d053e4a485ba82730c0c3318725051e117209bcb47172904d620e8c8881ef1ff438186a110cd03c65bf8695063903b6056871b1582299a068c4ed06a5032615182191391031659f8951189502c60518139024102ae10a8b5c80ef16345c54031899212ec4d74029954621e2005c00b138600a41ee80310f021e2c5fe80c501a20f640ab403181da00a41ee800b07aa33da014c8a11116002c39d805905ae00a40188d0b01a2270c03b86110e26053c07b40298016270c5a480ab01da00a45a48b7b0016270c03b82d700b2153c058813506960cfc1a2871109162df406e839d01ce032406880f10c220e8c38989bb029e24742ed8803150102c600589c31692153c377888b0e762dec02482d700b204d45ce8711026e333c24687f916b602c209bcb49138601dc39d888b0e8a1cb455c8d0b065a197a09ac00b02232d242a48cf7129e0c62076c00b138601dc16b805906be1844389814f01da03de4458ab90bb503b647a8b7d098a270c44580ed10de02bc2d0881e81e30344404865e8193270c445813501d902c65bd85df0162141c17c80dd02e220aa014cb490016270c01480ab8f021e443c580c50b4203440558adb0e5902ae4e189bb07461ff43964077872e0dec0624029805224045bd85d51116002c39d804905ae016403b8029098a2d8a03bc0ab042a01dc0b240ab85ae016430a8b6280ef028c43780ab024100a65bd800b13861cec445802916fe1b5403b88331a16151455c80c880ef002c0148b7f0daa270c2a78b7b11161cec0248059072601dc05a86eb16f6175427382ff0f4202f44aa4077801606d44e189b10a922dec2ea888b0e76012403b40c981a2197a05ac2d7014621bc20f80ab82722e7a03bc94f0b5a1f4a014c00b1386153c5bd85d5036a222c39d804905ae016415180290b4601dc1a481650e9e292203bc9c30a9e1bec1c989b1188e2e045bd82d700b20a8c3448a490052086410a86eb123a21dc18980ab01520c8c2c9813700ee1e1c178859713ed012602280491a1501de0de825080172dec00583d907ba01dc03980a18bbe0c0c5d7407796fe2b0a014cb7d0636304a005c4b9001612545bd400b805212e4254805916f6129c00588f516fa240416b888b1142131405286eb0146) (ReplayFast.packedGroup 6 0xc45c08b7b0076202c37187ff07461cf416b89c30ef6222c26280570bbe021c5ce871100e623b462f81710156232407080a3016a19ac49788f6810f1cec44580490076202c0438b41120202d4052828c81072dec04180b100622e041ec888b0016131402b8b9d092a249c61c82d7036e1c4462f80ab0551020e6cd875d1a5604643b386471c522e14164821d101636bc2ce8b47111a32540588f05154a3c6414c86330106002c2628dfd00623fcc5c0877b0e7a226416b80c916f63d0c1ec88ab043a366c331809f1a263ad41818fa505323c146958aa31f8e3c6475e8cc91e4a3cec48785430286231c0d68b73083a298c69f8d3d1796171c3e487bf0f8a0ef456f867d082621ec7df8faf10a614147c940b196f6202c027800b00622e0406c80b100622e0404180c48163177c5ce880b1116131402b877b0e7a2e7c16b866501621c444768c5f02e215f405588c91605043628183b881b3202c02b84c5019a04b419f80450bbe03640db887503f204bc58187da81b3177c02284c500ae181439586f70e2205c406c40838016202c0188b8116fe1a2444583d906e22dfc2ff8184809f23d4088400b8016020c5be8115009e227c3fc8889021904560188b8107b2002c3fc80830d1e2df408a871f184104565bf80310f31040627c81688017002c5bd40ff9b3636bc168821d1c5200fc0d5807f0fcd00ee40987fd0dc5002e04180ad05a22df40188b810d1e23d40278b4907b20c0c331888b1546177c11d880b0e7a30e43bd88451082002c01d844d0e0a03fc080864d05020844026825b0de205dc50183c70541027e18185df008a0b5404f410d8a620af2080caa30bbe1cfc276856711b60e9c07280dd038103fe382866309be2da43c982a2813f129c0f1408399ea2dec0188b8101060fac04f8495081e1c941818b9d10160f9c12f824f14aa18840db8140818b280c39d888b1546202c5a488f50ef6270c02486e30f0a1a6c3c38b350bbe040451387d3114626ec2b8821513a620fc3cf8434813f020c5ce804f16fa00c45c08303018a1ec45ce88f5013d031657e86b100d3034c034409f9546280c5a58a8f15162bfc1ff873b1116202c406883719a2216c2a08591124e15144e588568107202c0418052812334ac1b1408396f638a46cd875d16fa013c0e187670c8e2e1414c8b4907ae36bc10e88f500523d0c4058dfd1d9200c47f98b811f8e3c642ef80ff16fa013c55185df1c52366c3ae81c30ece191c5c2803117020f6414c8b4907ae36bc10e8f43085237f47648ff31f8e3c64501863101062cd475a81b71e0a320455286330bce1cf469582d70b3a2d1c44683d31d7a3c947698f3b121e150c4c68afb0122344c04f8fa50a82050c46381ad16e6031414240ff9f26198c18185e70ef6021c6958f050b3a2d1c4468c9507a62a9479286331e76238c48788530ade3e6446381ad088a289c3d8825d1a262f2c53140c5885a0daa04fcb8107b21a2427d8485041e0bb42ab82470525024615f8090810f1b8c67b87ff0745020e5518b490f0e2412027c04f19e9014e4448ab8809f2d242f380311702013c1f58b7f09be1a2411684bb10161dec39e82d7028e320c2468241086e3334541404f9692202c3968b7f00622e0426f8b7d11ea2d2434481b70c9a013c5a487ff0ffa2df43f6404f96f62df412380828063205c59f888b006206dc288403180622cfc1e44031809e2cfc0298a21018a0f5401884b7102e1ff43ff8529010e07245bf8a150449013e062803100a62cfc00d809f009e021c43040fd867e010c1e0849501f70c0c2ef8388813f027c01840c5902e0314371404f809e18044b788d914f90316445881700a62cfc51c877b00621ff43ff86db01e22854112809f15861ff43ff86db0a52205c59f8721071e132405789af033e2b6a04fcb7b0ffa1ffc36d8b3f00860f0421e83030bbe081c1c14087896e17fc18d809e80e70c3c4b4403196fa00c43348817167e1dec5be88f500e500ee01d8b7c80e701cc0188b7d051d01ce5be803100a6198c0398b7b010e28941f740878606198c59f83d90ab22a8c43c832d067225041e782e480e700c4062403b875a0832018c03116fe014c4458817167e14441ea80ad0976149438286950f760b440c781b705460f6c02685fd0bd6155422181af053a0e6c33685dd16d20d6a018c817167e04545bf80530d2a02b459f8b7d11ea00c449e8313136212a45bd88170ef60cac168818f060601cc31285550fbe058401d84b5010e03f2039cb3f16fa23d45bd85df060600c440b877b00a60b445bf81ef00e603ec00d822281fb01443a040fb902e2cfc5058073141e2da44e440538b8a014a064c0570bfe083c064405381f62cfc2f2805700a612dc40b810d142a031458a888b0ef61d4c37182d70ffa1ffc388841b0db60b644b58b7b0882057a029cd9b0eba070c3b386471b5e3d0c59f810d018a0a6440b8a15162a278c782888b043a03ec6fe8fc71e3238a42f287530dc6092c0aa8101170a34ac45187fd0ffe3e942ce841b0db62d1c75a8f9310962234640836115e233245528d131e4a18cc79d88e3121e214c7d7892501fa285459f884b15e2205c47a8b35072226bc02984d9122d03f659081ad118e3e6407f8b051f5603f43e386c9050e15dc5fa8a63026634fc69e81cd0f7e0fc47dd410d81f6)) (q (ReplayFast.packedGroup 6 0x261a14bcb7d098a049e0528484806f217401b812681933cb4797846108b611a40368603019104864ea8301082d011e4498a19024100de023803704cd028e42e80a30ead0a365b28884825b097c5ef861b077a3e947c981451e0a2a940968bed13b22e143658daf17990a1e1408b02850b180413d428182f20dfc5f2427b96fa01b40fc82a683ef34ac6898937045a07da131c303092a07bc104846c837300142978ce3121e0a640dc425f828a03f20f3c2c31122079a07dc3c101f50016695800484bb1d2c067422b892a082209ec34d08da2c8c30240ef81de08aa07cc8730a7604f4171400583c637a46898ac904ba001407982b101f109766f48ac90622107c1e589fd04b903ee02180fa84bb2f2c0b1423196f608cc56c817b111e07e41818231171e2bf2127c30f13aa0cea125cbf9121210ac2b641e39bd2344c3458b4503c5091e5498ca10f1907260e48f0c84832dfc37382a0845b020c20241259d922df42228b73085a0492115cfb71866142414b830c8453171c09242259a261a2c6fe8de9168a3b240408ae310ca154c56481e387fa0c7c0f140ed9f3603b2111ca0505b103b67d386871f563f040768bf515f2338210bc44516e627bc17a80050e15044e07f8112841f3ad40b1420d84161a4a0a5cb7b0606173429a84e70ce6311c1ec84a902960f9c128420987c6118a103c95d167a229a0f6cca9139a1a342e389fc83531a1c0d441e39bd227bc2028124822b19f408a412d9e320a6409641d197e2068a0e6c3c113d907262228b7a837b2e044ae8b3d142a11fa096c6330259050e1de83cb0cfa2dcc66f8087028506e64f88fbf0f8e231446588e31f3203fc7d5846a833b22a44f3819c835f23d41e141ad9f7e15920a3c6331d7e238c65d814682bf03640af4071879a01c20d5c2051349068e5d48908833f29dc5378566828f19f43ad814682673e4c099412d91c604b20cdc8a3130506262ff8502830b2e84568411581e21ee408a411381e2044a099cce5160a1f1c66d813317e905c678687c119b505a666d8bf482bf336c5eb41558c662fb4471875b0cfa243c0d1414799be243c0a38bd68287050c5fa41478f6a336a096c75b0259050e5e98cda82670a1c678412f9d6a3202096c67d121e03c408ac9f102272fd47df87c719c1044679b87b681ff153434040fd8d6e17ca078cff10fa903b67f887ca81b33fcc3e540cf81320572064cb6b16e903162518b78811f126406f40178f56023a00ac0170029004e40881bc801f003c009403b80762de2048c0910d4502d611b81b881630cf418a40918a5a162a044c7ff0b0901ce5018a8b15362d2a029c26316f9013e02682108083228c089400b96f6177c468800a804f0e6c013403196e602441f9402789421c92005cc7f01c10006405800100a5000e6fe860c800312f4005803100022dfc40b8b4316f6000c396804115ea009a020c4dd03dd009e445803b08b21ffc1144003801606d45bf85f1102e222c3a982d7041e2d0c39685d509e200441a980030dba264401d87ff16fa0d3c1a386db135e009c3cf40319692202c445851300022dfc5c08c3f04b21cb400183d9001606d45bf85f10a260b5c10788cf16fa2e04344879f030a2e9c537838c80072d240058b7f09e21a240da85f108060c6c28d873d05ae131446783d9064500060008b81102e2d0c5bd839f0e5a1ffc00182eb019e0c5c39f81ee80072e0440b8b430dd200ec36d400196922b2c5a4804f16f60c0c33183d9001606d40398b7d111600ec0188003102e1d4c000872d074e1ffc4b389410081000e005807316fa2a8c018804f0cc60f645bd81b51116202c61c873d08b209640018b7b0cc6002c598824f16a9000e05580b101321cdc39883cf119a0e9c4d8808900061a7c1fa8a408163198c1ec81b5016212a41e7872505c902c633183d9036a1dc450382490df2258c12f8ad28083113440b819f12ce139c2ea841b164a1b0c41f80891932010414f40ab89ce07ba027cb7b00e62df4181800b09ce17540da859f1612013c405407380e62e0440b8b430e5a00ec3ff86db158501ce01d8b49111630e449384c51692002c53d83d9036a0b5c2fc88cf00ae01b4286821704361ffc13d86f50cc6096c5bd822b0e4a12844ce8523061e0172018c8fd11fe29ec40a86e2803b245c52d801c801733d40188361001500c6039800b01e2179c68980ab00622e04039800b1fe63f1c69580b11e8638a46cd875d0d6e14b43b385f31d6a2f7c5bd8b4907b21314182870518fa3e9434780ad10ee1e9c168805705323c1410e8f191b5e03fc2ce8b4708162e1464a8cc9154a3c943198f3b121e150c0a188c7035a2c841d083a90bbe08240c18b32816300c45c083d900e6002c26283050e0a0b4402b8491031206c410840879e32021a055c5e7001601cc33c888b173e2d2416884c500ae00c45c0880b0ef60f640764073969201cc2f240879036021c792409f9e320a6431940878f5232e464e4073969201ca041cd3f0f8a34f2039c07305323c640418ecb1b361d7469581190ece191c7148b85043a202c6d7859d168e22345f8800b1e0a0cdc7928f3b16f600c45c08cc31f4a2dfc1648613154a18cc7f98fc70ef61cf416b80870cc6131402b8a1b173a03f438885ef09a6317a043cf43121e150c0a188c7164206b2039c0830016) (ReplayFast.packedGroup 6 0x1cfc5bc8b81162a0b1448d837280072dd45bd800300562e7403f400396f62de45ba800900f62dfc004815116fa2dd45bd802b013e02447e381df01aa10ac7658d1306b237a40a28d9b0a5a38a42d9861b0d962e1475a89d917f2277c78c8f431be208747d28f9303de0a643198daf11c61a2c6548b211d7a021c48789f102661a1c7cc8cdf072e2fd42bb8cdb0f8e3efc1de80ef056a000a04fcb7911421bec5db863715b502465bd80aa80573e4c5ba8b7d16f60f640a88acb01223d0c782842b1d96344c1ac8de9028a38a46cd852d0b66186c55282990d962e147d2802b1d6a27645f688c511c637c4181866500c605ec5de8fc7043a03541de8daf0cfa1a2c66f8ca917ea2c840b8402b96f600240a88b7d16fe2dd42ef866502f60c0c2998b7903de190c3228acb055a0dcc4508b15104603542d88b9906fe08c40db8167013200aa048c5df0cca0cfc24a8129143603ec0d9803d054901ee358803d0bbe1ac404881b303c100ae431888f00f600ac4db8930812320945e2406387b2024c226841080132df45ba8063170200245bd8b9d07aa04a403fc6b10bbe0c0c07383ed172d00de5a281f680132df47148b7902f600242628f1900c62e043328b7500ae34ac7d28ecb1a260d646f481451e862d245bd842b0bbe02ac7e3803705360b44119868f015a011c03f81df1b36046436585b3170a186c75a89d917f2028c04f89cd01220ddc21d824e8147344c1ac8de9028a34ac6cd81190b66186c3658b8513b22fe40bd8b750146035204fcecb1d6a27647d28b7d1f263af404f8ed311c6050c1fc843c806f2dd40318b8100122de45bd80ab1f8e2df45a48f431c5208746958ecb1f26344c1ac8de9028a37f45658d9b0232021401b85b30c262fc41258eb516423af404f808711c6243c0998f99072e36bc00240f5807a2e5a051cb811f262d841de80a281ab177c0bd804311921be4068c1b71165028e782829902a902166f48d2b023237c46fe8e071a260d640a286cb15261e341168692806f37a469581191be2381c689811f139a318407a89fd0b8e1a4a005cb8101a603545b288bc8013002c5bd806301a205445bc8b7f16fa12fc5c0833f16ea04546008b9d0252270c35885df02f61ad4357866500ae00dc5ba8b8116fa300419f8b9d022a04a438186b10bbe19940db87f90ffe1ff43d5847315b6023c183800915fa136c2da809b03f100de61c88b3112200dc5cc85b10df202641558a0700861ddc15380a30bda075c157808503fa048a094c23d0606125410488ec822b2e045ce86b11346177c0bd8b7d067e1ad435784bf0cca015c069847112062bf44768ba119d60bfc290817f04ea04fc0708047059e080446140e7811a10245cb40d196fa002c0318b8116f611bc00580d500c6034c5c088ed16fa03444c7400b96fa131400540199bd20692005c06317022df45bc8b7b1692002c4808343188e270c254830307ce2bf2005cb7516fa018c5c08b7916f62d2402b8b7f022a077c0058019003e008410680e680172e045a4800a81cf251c67b88ff138620bc4d186650e0619c445b881f074e21f407382c309261be416b803d0d620374030817c8017177c0bd866516fa0c0c41681ef0a66028c31c809706fe09b4459808d036e2bf401e800a822b2dd45be806317022de45bd8b490cca05ec2ef81150032007c010820d128e33dc10886b1036600f438181e1103d04565bd81df0bbe2de45ba8b7d00c62e045a4866500ae04b44a38129014a045437581d90d6104565bf88a51302261408a873f09fa159c3f18670825b2df45bd842b1d96344c1ac8de904be38a45bc8b7500c62e0475a8bdf0c36051469581df1b3604643658b8513b22fe42ef821d02f62d247a186651f4a3e4c782882d177a2fb405183bd1f8e04b45908f0d07b21bfc6fe8daf0371084650c888f11260b0c5df420d970219940fac3d90909077e5bc8b58834b2e54123412d9bd204646f88d1307d232a4436411f823237c46898e07139a3184571820c822b10cc217864e8147038445c8b7d03f2038408181a480c72dfc5ba8b7916f6177c5be842b167e208c10e817b00ae3e947658f931a260d646f4814500c632dc56182211e0a19dc08f81b5036e2f4471487cd1f8e2f9c45981df1b5e366c0e180430d1637c436585b3172a091c654861b17e2092c75a8b211d7a3c344ae8f19013e021c14c80a31e4215841de8114823f2dd45bf8b7916f6018c5618b3f023e2f9c48d411f96ea2df45bf8b79167e2dec2ef8063196e0c0c4118a15162a310c1108677023e3ad40bd8533085608747658de91a260d640968b7d00ae0d042fc88e904260a5a096cfc71c521f3446480790cba12147a180210259047e411839880c72df459f817b00ae19944d184c500c606cc0db8ba10d622f9c459806104d1018e33285df16fa2cfc411817b00ae018c16b8513149a079c0f081f5007a1ac4447893911f60ebc17f81030a71018e0bd85df10462df459f8b7f0f9a232414e8665142a2c5402b806312a2047c0bd85df119219945be8057067e2e743588210823f33dc48080070421018e33285df167e208c0bd8057060607bc29c86430c8a011c3e68079119207e40708b8f0af6023457e406180c2018c08f427b87ce0372108c04716fa0a14005827b013a0bfc1ba86eb076a0fec108429d8682)))) (q (q (ReplayFast.packedGroup 6 0x3324073812101f617ec07689fd006237f44798124806334ac6f48b7b1a26078c20e803081db107c07c88688043344c1ac8b751b5e1fd43b38b79000237a436580fd1be204fc6cd868b043a00640f8800f16fe3d0c5bd8b81167e002469582991e0a3c647d3892312c638a46548c95154a18cc0a1802117960ad44c48ebf19763ad4090841d121e0b742a185fb170e03b408e87d91bfa1b6409c414396ea04fc5bd8b7f0b46258c2324139845e04e209fcb8102372de419440d797020f7462180d704fd039e5bd8b3f0f3a30dc58c84a915ce2122007cb7b17022dfc5bc8b7507aa12ec63c8495093a2cfc56286eb01ce0cc40bd8c7b13262e840c5800f048607a2026cb750b46258c070400996ea2de45bf88a11702208c5bd8cc3001211dc249400996ea22844118b7b097612541ea8c79093a0efc24981b70dd600240ba80e1009a289c15185e30bb2046c199413d9d92074209cc7ef022504963378124826727a40cd412d93de047e5ba8daf023d04a62af855d0a45048e0508b7882433c6414c875a812f2e1c343809719be1f1c0af889f02d1047e10e881c823b3c641ca411996fe065c35d40fb91be03ea08ac2231701011e0c18046822702b434a847a81f7243c2a18b81170e2cf408940f99a5611d411440f58bfa0ada054c0010ec9028e78c8299023902860008b74813f096c1e2409b921e150c4658b870d0e337c5fa8cdb0f8e025e46f8fbe810b14bc538407185322f8202fc2991189011e0ba8294806f34ac6f48d1303da32a405189cc801726044be888080072dd45bd80fb1702177c4d1800b16f2000c41282390d622e8401e81e11789000e0ef8b7500062dec07d8b810016011c02f8b79013e0f640a886b501aa01c45bf8aa30d7200da038cb7f154622845c089a302f619942908be5013622cc52687ff116e285c46d8b0f0d7605342fa89ff173a123a02fc15116ea000c5bd80fb03be002c5c08b79013e2dfc55183d9008e19944eb88a50c921a1401bc03711ea0bc452e40378936268c2ef80e7025204e401b404796f2268c2ef817b0cca15fc5ee84a907b20c0c5b083e702421bac5cb803797420702005c0fb17022dec0ef89a30bbe05ec332800316ea002c11c86b1023e2de45d080e3007a289c37c81e103ca090c10a8b4907b214c41e78ad30ffa1fea005c1df01f62e045bd89a316ea000c5bc8071006e126c5ce83eb097604a46688b7f0016227c35c86b500be1cfc277862b11da123c1f680a9013210fc43b8451008e06dc0d7405f96f603ec5c081df15aa0bfc332817b17ca002c44f8b75006e2e7409484bb0bbe12344e1845301aa1bac04d80e11166025c0db895918d1011e2ef86650fa623ec024400b81f62e045ba8b7b006e000c0ef8b9d19a22dfc55183eb025212ec5bc89a30bbe05ec33280470c92002c4a584f3022a09bc07283ed01521ff40db89c307460e9c04c88eb0232236c49887bf0f8a2ca4587403780e22dd45bd80fb1702077c001809f006e2de45a488f507b22dfc55180d500be24142a4894f074e22cc04d84e714f1017e5bf8aa316f2177c0bd866516c20c0c0f78bbd0a722b7c11a862b0a7a17d435d88db174e0e9c15280e501e900de5ba8b7b01f62e040ef8b79169201c400188f507b2027c5bf8aa31f4a3d0c78c8d2b1a260d646f481451b3614b436585df043a05ec3328f9304be22944eb86f300be14f47e380291bfa02146d787ff144e00dc0f886f51c5232547828b6103c62a9414c83bd028d026e0bd8665111e0a1c56a407196ea2dec07d8b8103be2de44d185df02f6199400180a109362e740918c010d6a04b426f861913722f9406e8903013632c43758043009a1be415c857301f201c2096cb7516f603ec5c081df16f2000c05081230d72300444f8b7f154623845bc80a1173a04a44d185df02f61c0c096873f09de23b416d86bb1206026c4038a7d0a7a0e9c51385b7029d04b63818b7f02f6199456a830705fe053c1d380d511660a0454a41298bbe039c1818b9682472dd45bd80fb00062de45c080a1173a0f8445e874f01cd011e5ce8b810936268c2ef817b0cca258c27383a5036a0d4c29084ab05fe303c2f485f704ea0fdc1298b8b0376336425882010406011c07040a182f6199458988f50e9e2d244ad895f02960e9c18180a1128a08d208fcb9d0d61046606f8807117504565bf8aa317021994255894b09ce2e6a07dc07f16ea2dec07d81f316f2000c08a8b9d167e2dfc39f8823162a11e423e84e712a223b45778ae91546226407289c311ea2e6c2098c5916ae236c26c86ba822b2dd45bd80fb16fe000c5ce826303e6039c4768b79051d03ee5bf80fb00062de40f98b7b0bbe0cac339817b060614cc5a1873f16ea208c58a80d513c604645a180d50e7e2dfc58a882313c619cc0da84e705b225944b385a9074e2b3408a813c8233131c13788f5036e1ff419686db09520b644a08463054a00f457e4115811a2b4a07dc00316f207cc39f866909ce22445a187d114562d3416c40ef913a2d5a073c303045502ae4a787428147028c346404f8432013a01bcd130d1637a42968df11c0e00da051cae30709027e5c0866507b22fda048c619137a0372001c00300ff02845bd407b91420e02015c36d07cd00265bc83bf055a208c450897703d1000e5bd800317022cf40048b7f03de) (q (ReplayFast.packedGroup 6 0x1a1c0278bf519c234a45308cfe818b05ac18e404b96ea1a3c0568305048a10e413c86bb031e11ec2af804b141902ee76481c881733ad468840a98532011a053cf43121e34d44658f210aee00ca04dc0b901c1021648780851a69024625282c10a29021e1ac87f516e901fe7df80d880f73afc647404f9f8e03c2023cc97118900ce5b98f0e802f16645c04015916e005a009c18916e9002600483d900662dd45bf801300122dec30c80410e9200540c08207198501065ba85ff00ae1d2427d89bd07b2131418d8261174231e40864013808200cc0238b7f002601fa023c123008300cc0018a0b16ea2df447a8b3d00122dfc5bd8b7915ba208c44c8047040e2574010804113b60d7c4dd8ab31619011e0198b3d1596366c6898daf0d160d646f4814503861b2c6f88b75043a2e541238e290b66330464a813d00122dfc78c82990c66137c5bc8b7d00662dec5bf8009002a2cf41ec8b75008e0cac3448619043a36bc3338de91f4e344c32a86ed047237f41bd811f1f8e3ad403d40478c322e7402384f70c8a025a023c6890cce035c32a402195ce2c1c572401596fe045c5ba8b7b002a00cc0048021040e2dfc3a486410c7e2e7430c80dd011a0c92010cb7f00122dec3a480330c5e18fc27d89bd06e2131418d844d16ea015c2ff8ba1012206241a183b8802b2dd40048033009e081c0238021010e2dec24a863f032a1c945bf83030c521ad435786410c76188c5ce84e30f6612ec00a8447120604ea043c047113e00cc0278b7516f202a458b8811141602ec4b083a70281013e091804796ea021c5bf818f000600cc004863b0c7e2dec0278207092a029c5bc8619173a2d3c52380eb05ee1c1c02387fd0ffe0e9c370809a808f18fc31d82f30c46190400886cf065e0b2c45a850705de01f402381cb0a8e2b32027c033001200443208b7f09f6044c3f78b7f031e0b44505804e813718fc31188230112097461a404f91ea12040278ccb0291021e44f8acb0066026c2448207010d026e44f8acb0066002400888f50006282c5ba863f0c46227c5bf8b7b0c32026c10389db12ba12545ce8b79011201044118bb101be26ec44c85c915ce032a04dcb7f16ea002430c80330c8218ec5bd87eb012e021e5bc829900123c6468983591bd205145ba8daf0fea1b2c12f8d9b0d1637f46f88e07043a091c0f8812f023e00cc00888f51f8e227c7d386fb1e0a3ad4552863300f73b24689868b06b237a40a28b750fea1b2c6fe8df11c0e091c4ec8f431e322dec7148c6101f23af404385fb121e2e1c2a181a9023a0894695847700f5025e5ce806901b9017e42389db193626ba019c0330f322dfa019cb7516fe2dec6618b75113e00cc5bc80011016039401fcb790d56229c0ab86e2806f1ffc07b403396ea2dfc5bd8cc301ca2dd401f80090cce227c7d38b7f16f60f640fd86ab114e23d44ad80e70bfe00cc6fe8b79159600dc1d3896306821acc35685a70b7e311c2548581096a024c0628537119a0b5c22f80c70a1900de7e38de916ea344c1ac8daf0fea37c470388a712b607ec78288f50d563d0c10e81450d96000c5bc8e291596025c09983a70ed616cc5c280371b3634ac75a8c47165a30e454e8c811992078c75e89bf110e1d7c2118aa500be04d42038d3f1e1a1f6404d40e7807e0394004889f03f623d41ec8b750cce2dfc5bd80e70b4e16fc2d18acb144e059c62340e79d9200fc0728009113e229c4ad81fb1e0a23d43558f4316ea087468983591bd205146d787f50d9637c412f80031f4e2dec7e380e7104a08cc5958dfd16f238a4565809703e204bc70381330ed600dc6cd8d2b154a3ad45968899153a0f4c08f8225080e017c07c8f0f013503b62bb8084813701c4297809a81cf00241ec8c8316fd03965ba8b7f16f6039c00440df8ffe1ff45bd80e50612037c03380eb060e09ea072c0e50e96257c41080dd019e30d204bcb79074e27ac450874d0c3e24cc1748709117e1d643d1403f96ea00241ec8b7f09f62dec30c803f0e9226f4262831b093e17fc02b82611742043201fc03f16fe2dec5ba800901ce227c0048b7f16ea087426f80ec807f2dec5bf800916ea039c44f803f0012137c5bf403f9d923c145bf8b7b16ea3d0c68983591bd205146d787f50d960a6400483d909f63c6412f866700063e9c651872f165638a45658dfd03e204bc6cd803f023e2a941e986330242243c2a180f90bf6025c7e385a312c6121207ccb7b042e3312076c9c316fe2dec5ba8cc311ea1b7c69585491e86344c1ac8de9028a36bc3fa86cb053200241ec868909f63c6412f866700063e9c651872f16562de47148acb1bfa07c44828d9b007e078c64a894f18de153c75f83a7176a323c02681a31f8e18c4319856b123e1114043890f0a86025c1cb8eb50449039e5ce80e70c7201a437e40e79946035e00a8b64811325445058af3167e2ec2010cb790e06222c405808909950026010800316f2002442c404f809e2dd2018c49d090900860048b79063200665bf807e801300245ba8b790002000c113400f898a015c1a08c6c80132de40078f4316f62e0459f80091a560a647828b7500022dfc4118cc31a260d646d787f50ece37a43658df1000603f478c8fa7141630fc56e813f1b360874345801903e200847e38ab31d6a320455286331c52226465480d71d7a) (ReplayFast.packedGroup 6 0x30d424a80e680d32de4005803516ea2dec5a4808300d206dc33388b30fe202340d981b118bd01a601a800b05622de47148de91b5e344c0ef8d9b0d160fa45a48b750106015c03e8dfd168a27bc03080eb015a019c765810f16f610ac0ba801f00461bac0f488b301763c1459c8359028a16cc3658b85192a01ec26080a9014a3e9433380a300e203045ba808300d103067a180ed1a9502ee01a800300121c0c06040a596ea199c3a480a50025019e00480350006280c5ba8057003e008c0ef86eb02ea2d243338b7b11ea2cd41ec826f1842012407380290bbe332c24a8b9d03ce004c06f835702fe28b4200882100cd02b66898359006a37a40a28b7916920184365800b1c522e141f480031b5e077c6cd868b01d60ac45ba808300ae01f46fe8b4513de01ec5bd842b0b66325478c80870532025c7658cc3021e3e942608121015a00d45a48b7b16ea199c05181b1036e06cc45987f1011a317a056c0a716ea01a65bd8b9d00d202b2053cf43014d02b662f88ed0905028e41180f7006a000c56e8009162a007c0118a0316ea077c375817516922dec0f481d7149a2dc420088a30c02053403783b704d61b9c55a8c3a812f0a645bd8d1306b200d46f48145169201843658e29170a0fa40048003140636bc0ef8d9b0d1603ac1588b750106015c03e8dfd168a27bc03d85b3192a021c78c801f00461bac0ba8c21009202bc6658eb51e0a004c66480c51f4a04840518f210a863504465827d1e86025c0bf84ef13fd020e5a480611a260d6401a8de9028a38a42d986cb170a0fa40048003140636bc0ef8d9b0d1603ac64a801f00462dd437581750cce2dec5be8ec9154623d459a83d904de30840248bf110f2177c6658eb51e0a1f4c0f38c0f03d21db41e98a07007a0b0405480af0066014c4ed80d700b2037c0bf810108020d5c41088508067344c1ac80351bd2051403086cb170a0fa46d7868b01d60f4c0048b7d15462dd433382b101e6000c5bd8f1902420a640198dfd168a27bc05d80a31e42150c0568fa5010615046a0811106061b242d587a5041d02be01a80030012280c59a8a8f169223d45518879156609bc41186db04ae03dc5c880af15ce069a057cb49006a000c0048add09a102b65ba8023003e006c25a80f5025102965d081b7011a22cc3f84049801200d40018a0316f62a8c34d8c210bbe1dac665873303ce01243e9407d8466008c00d82d100fa034438d40338046006c11982d10d1e02b459d400b83be002401a800314062dec5bc8b49131a2dd401980af001620b42cb400b815e131400540339702331c56183dd12ce25941d38c2116fa015c26280e5024d002e5bd80af00662dd402b80a516f6002c5bc8009131a07d201bc093084e30d45b24033801602bc0198b75001200d45bc898d0006280c5bd83d91842039c2ef8b9d092a20b42c080df01c208dc213400b96f200d45a480330012000c38180c1116600dc05789c3099a251c5ba8057163e26345018b7b014a330c61c80e5001612545ce83d904b60384049841905ee2d9441c8096801719c434187af00161f8c4ee889481cb146460a40af801200cc5bc898d16f62df447a83d90e9e039c2ef8367092a22c4018403396ea00245bc898d16922dec1ec801d16fa015c26280a5015e2dec01a8de91a26366c2968b7900122dd400e8e29043a000c6d7868b01d62df42158ecb06b205142d9861b0d962e145f8808700ae13140528cc31f4a2d244fc803316f612545bc8009131a2dd400e8b7d00ae131405280e50bbe20b2072cb7b07b2096c07080930a0100ce7a18eb50eda130407280d500661dbc4fe8ac91bfa04b2057c0d5090900761ec821d001200d44c68b491a260d646f481451b3614b436580031406097c5bd88f504de308401485df1b5e332c75a8a270d16182c09b8247190203e46328087003a096c01a80030012280c59a8a8f169223d40148c2104de2a8c4e1869b0746153c4dd83a7116e27244f089d30e66057407b80af0e4608fc5ff401d9e0a12140b3831109f60bf47d2865d1e860cb44d980cb003a3b22065c2991e321db41e980ca81d704dc65340378e0600d40018009115a00dc5518b1f14062a1453e88f9100e03ac00a40e59e323c840728ce30ca1039678c8f2119c6243c0728d4081f338a465340f796f22274443815281d71f8c2bc40e7969200d4001800915460712053c90f0a86029a072c8cb01aa115a047c23b07ce0982043cf19053203942158d1880c3344c6d78086806b2de4091808f01f62dd4426880b001206f45a48b7b0bbe1dec07e83030cc6066407b87fd0ffe0e9c075862901ce015c03080eb16f600d434c8495120612fc06e80f902c90186623885509521324078803d040a037403083ce81fb2de40918b750012014c18540fb909a2a6207cc88b16f61cec02480f18606177c078408f96f22d24091800916f6280c4058b1f109a1384073891301ee1ffc1d38847011e237451e8a3702321c74209815b16fa158c27e84c9097e26ba07bcb791692222c61c40f186fa24aa073c2d70f0901e60bb80790a7d020e69f8d3d0f7e020c0048aa31406150452088d503fe09e45e0879a81cb3b2468b8cc4813f3b2408780b880bb131404f805c81b309e408c40cb82422ce406540d7892a12a44da40cb921e3c842a188cb1a81013e4658543170e))) (q (q (ReplayFast.packedGroup 6 0x5410e8d9b000a2dec689816301022f2c0078279123e0c6c30b40159a0a3c8446580ff00562094249802f0bc21be400a803d11ca2d9402c89150a4e0be443f8516805700140058b79113e0e9c459800916ea00040018a03154623d454483d905a60044606802b074e00245518b7b0bc2320c37c80150d762454472402f99d201fc5fa8cdb035a3eec3b489c91f4900ae674807f17ea336c0d68fbb0ed2328c7d24029800a2dd40da823300162dd4004800516f20004001869b113e1ae4482895307b2270c501801718de2a8c1d382d10992274c61c8735009500760bd8b79116630e4447800516f60b0c0eb896d01c1002e0028b7b09ce002c5be83410eaa2dd2005c1df16f600142e684e7001205ec5ba81b51546303c0158239046e1aa42e18b790bd217dc05083d90006280c005802b04722dec5ba823716f2028400183d9000a06d435484e7104a03dc1288029138a007417c8320801702441e3839b00161aec33d8ba680572dd40bd8b7b000a17340da8c0f09ce0024551866513ae00a40f783d9060602441e3865b11ce281432b806317821a141db800b029a0082014c00516ea06d45bd84e700520c0c4e24029800a2dec1a4832b16f1009e0028b7b036a1c5c4d58248803b2dec0718b9d0039008600281b516f620f419a86eb094230da00ecb4900122a8c47a8a030d36270c63780170a921fb44e983a70fc6225a00bc8f5166e27841c9401387b2199c5bd800516fa0d042fc8c1503ea2b4c1dd830f05fa02341d580550ef1002e00285e916f6009c62b4005806a00145c08b3d0006002c480800914062de4561822112ce25941d38a3b14fd00160058009006a000c5018b7b16f22d245ba8005036e30840e3804119863e92002c02b0016240401a8b7916ea077c5a48667003a2dec002848901ce311c5be84a90686015c0208fa50c32004c130820507ce00dc17e836902610016015803516f22d24004800b1202000c5018b7500e600745bd8029067e0d0c19e8c4716ca12a4010802f1f4a00141818dfd07ce08ec00b4029805600240058901006a000c5018b7916ea2d24333801d16f62df44ed80e707b2104c014826f01ae0d2c1a28afb108e2ac4041803080832de45a4800b12022dd4015801d01ce2dec5be8c4709520014181808f1bf900be333861903550016004800b120200d40018a0316f2344c0ef8d9b1bd2047c00e807316f60cfc0108b4900c238a46d7868b16ea08740758359028a1b2c5c2802b1e0a039c76583d308563ad43b68b3900e216cc64a8bf101523d0c4878543188e26fc59680c1010a27bc002819d084500865bc8b2d1692257441189af01ee0084352402b96f22d2400e800b1202002401a800314062dec4e180bb038e311a00ec00b006a2dec5bc81df16922dd400e8b7d06860cf45b2802b036e2e84459808d0b1100ae0ef8b79001600d45ba801d1d9638a468983591bd205145a480610d962e146cd8daf0d160874075802f1e0a2dec2d98c9517e2021c5be833f1e860d0c19e8b6519863e9402b842b0cce00ac05180408057077c5bc800b006a2dd400e8ecb1c52344c1ac8de9028a2d2403086cb170a366c6d7868b043a03ac0178f0516f616cc64a8bf1010e2df419f8f4319863e9421580410056077c5bc8b75003a2df45bd83d9005e2d24333862f01aa0172015cb7b03be00d40488b7900162dd400e8b7d07b200bc015826102de2d241a1833d16ca199c213830301aa177c15488ed154e038460784a112aa195c342807680833ad4065402f806a2dec00581df16f224040018b75003a2df41a1833d16ca0cfc5a48057098a2fbc333854919ee253c1d38b1b11662eec0bd80d517321804138830f111e02340c2401d803a010404b402b8cce02345698a2706d200aa005c035000600bc005803390b22de2005cd1306b200d46f48145005e2e0459e80610d96000c1138f0500122c5400583e916f63c6414c8b791c52077c0578ac30b662e146cd8daf16fa3b2c08b896712ca184c345842b1f4a0e9c0758be71d6a00cc7a189a90012280c5bd8b5f12860ec451880d880670f4c3b6863516723c8467187b9009d00be5bc8069001600cc0208b75046637f402b80671d9600bc5bd8239036608dc62f402f969201846898359006a37a40a28e290b661b2c5c283e90012000c5018daf03be366c34580eb192a0ac45a289ef00f62dec215810f098202a458f8825003e008c5ba86eb02ea006c07981e900260b0c1608abf057229347d28bc508021ff43ff80bb05ae34ac0a688471e0a032403688d7167218041058071005e3ad41b281db140204442a18d41146a2ec2020cb7b006608dc11c8b75008206cc62f404196f600d411b81df0066002400180411f4a0a6468983591bd205145a480610d9638a45c283e91b5e366c34580eb056208cc6fe8b4513de01ec2d98c95010e3c645ba80570856209400f80230dd605d40f482c1157e0ae41218a4d0ffa1ffc16b806d0c0617b475a839b02d631c426089f90746012404e812105ee029c5ce8b648067344c1ac80351bd205145a480610d9638a45c283e90012000c5018daf03be366c34580eb056208cc6fe8b4513de01ec2d98c95003e008c5ba86eb02ea199c5bd8b7d1d92027c1ec8c21009202bc08785df19963c1405487d303ce303c0f48a07007a0b041218b650066) (ReplayFast.packedGroup 6 0x22ca003cb750061000e01b800f0006001c00684e700162dea003cb7b006e139c00180950cca1734253897b0606001c1a081cd13c9001e0128007113e009a003c03709ce1fa40b983030006129c04a8007006e139c0df834f1389001e1028007005e33e4210850e804b2de45a4800307b2199416a8041046e08e44128019007e309c65a8bb916ea00ec1268801004900ee5ba84e70006003c04a803b0cca05e4163806b052201445b2403f807e01060078763000500fe4128ab880770afc001402780362df401389050155006e00d803796ea0014018c1df0979009e5be82eb05ce1fb2011cb7914561fcc3fb805e804320d40068574803f016c1334019800a006400f800f0a55007e5ba8019000a12b200ccb7516f206cc0d8800516f61094009cb7b16ea006400981d48033042400f80010209004e011801900022dec4e789c3021232bc01082730e8e23bc00980c3003623d45a48a8d01de1b12011c273169200640008b7b139e04240c980210829006600c88f51692008c018802680332d2400f87bd07320062013c009000a009c0014017802e0002005c00b12e5005e00b89c303a500a65bd81b50b9e05ec607866709d20bec1708b79068e1c1c0328963020600044ed80350052165416684c2805300a42548c6e8053173c0da802909b6315c12a89a1132900d6250815909b500ce38a800480531ab40144017802e0012010c021170100c634e8b80800f001c190402f800e147a015c0070c95008e0c88b8080272bbc5c0401184ca001e5bc8007167a00145ba8b7b0f622b12003c02316ea00445bc8007001e00ac01182b2800f2dec0008003002e1c5c04484ff040e001c009402b80462dd4008835480472dec5bc802b0022036c0008017004500ae5bc8b7d0056005c195402b96f62df45ba801b01d1008e1038b7c80372de45ba801b06ba00ac01187828057008c00d828a8053174c330401b8046006c1ea80290046006c0c64029819a10c4339800f0215006e411802112a200a43c48023019a25445a1802900361cfc4118021016d00a60118760804f008c5c0838712ba04ac14188c1030d008e00080030066005e35c8016803f25745c0401b970200841624007904600845a1800f0036001404a8673003e18042ff8b7f142a001c62183270dca2dea003ca15000a003c15f87f1000e09da00fc8231686003c00d8005012a0afc0ba801f042a015c41e8161036e32ca00fc00f00de19cc133400f900a003a00dc5f900ae208c011801f004e0254339801a804f2dec0048001000606d43398387002200a401382150baa08e447d8b7080532d0c40c806c803717e4011801f00360afc0ba81b515a2099a010cb1500122dd408d84bc8007003c001401d8012000458f88e116f6257c410874b019e0e743be401796ea005c002835f16f5005e5ba8017000a2df45bd84e70e2d005e00080170e9e2de200bcb7907c22dec24a80050692077c2ea8b9d003a2df45f98017076500765bd800f0cce00dc00285d512c62d240048003140600042eb814d016a037c45988310135005e06982e0801f2dd45bc880b002e0024000800f00a5005e5bc888b04b2054a007cb79001e001400e86b9002d00760028b75036a2dec045800e802f2dec5ba803b000a17e44458151068200040048b1f109a202c61c8785074e253401f87ff05ae23740a6885500ae067c26481dc801f00040de800880170afc0228a4e8003048c001800117022dec5bc8b3f00122c5441187e1000a002c5be8b750bf20d0460a84c50f1e1154502896b090a015c2ea81b5042a05d40f38b70801700045c0800916f2048c5a18003140a2c544118257022a22640d0896712ca2b9c0078009140a2d0c55188f500162b82007c00516f62de40008b811686048c0018009022a259c4b287430baa208c5ba81b512c6281458a81a115da19dc22a8c4304ae125424b899f06a200c424e804d1062085412482c30572281c3b98771048202640a68bb3107a111c2258c56801723d456e8a8b05110006005889f1596003c5ba8005001630345bd81b5002e2df40588001046e2d9400e801280032dd45bd80050016303400b8b7d0bf20d040da8011001e0f643338b7900021ab435984270a16015c26283ab02da0b3c083401780162dd40028b790002000c0048aa3140616bc0da8b7b0baa258c1ec8c0d002e18b40108b75000a2dec4b1800f07b2199c2d184fb090900860bd8303078e255435d8acd043d005e007800500162de45ba80010006002450185af00222dec2ea83d90cce1ab43598c0d19460a4c213850b178200840a680170541007601e8248802f05ec1e3400f96f22d645ba800500162de435c889f16f606d40078b7d0682005400b8cb5104a18f43168c2300ae131403a816c802f00140058b79113e1ae45ba8b7b001e2df400a88b30bf20d040da85d500021ab4359866502f6303c00e85b103d20bfc3c783bb061e0b7c10d84b2802b00143fe8a7b0f59003e0148dfd000a002c7148d1306b22de45ba80011bd205146cd852d0b661b2c5c2821d036a0024001869b1b5e1a2c0758c95113e1ae4482895307b22dec4b189c305a63d0c0088f190b7a16bc50180170afe31bc47a8aa3074e34ac26489d3151222cc61c8eb503c61cd45458a8f1522221c632816b05321f9421180b9008e1d6c585890f0a86)) (q (ReplayFast.packedGroup 4 0x3840f3851305ae01e45be800b0051000e00180050032139c3328011000e0d1c21987068007000c1b783e70e4a037405f80b28007001400c84e70b9e0c0c4aa80010006002402181cf0b82001c00680050032139c2e7800f060625543328011057600ac35986ad0dca00240218b79000205ec5ba81b5006a031c0f3801506fe163c15c8b8a802b038436980bf15ae00ca006cb7d06ad002e00e8022800300240028019003605ec5ba86650126002c5bd8001060600f400682c305820ae41ec840f119a0f3c250836f06f2119c62b87d702a22204623895f103d0036002800f0126199448c8205003d002e002800f012600240bd8665057e20d401c8267040a0032004c00f0016002404984a902f6001400c8665079e10344bf83e505190026004800b000a00642e784e70602255405e85a48013002c25480050032173c0bd8b75036a000c37587d303d60afc5bc8009002a03c45bd40158ba22df2005c00b16f50036010805a8017001400c8b7500362de40038b49105e311c47f8a7b116e18143e686f8800f273c000400596ea006c0038b7b03be2de45a4800518560052002c00b000e005c5be8b7b003600142738b7516f20d0400085f9128e270c44087d700ae13242678cf70e4e29b40048003140617341ba895514b6154435d400b8df2) (ReplayFast.packedGroup 2 0x32de4009800900060f640004003807a2dea000cb7b0002002400280190b9e139c5ba830300862554001800500361b9400c84e70b9e0c0c4aa800900862de4003800102f62dd40da8665104a08e411b8b6504a21c1c0a881030dd6))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 22, ReplayFast.get4 done.1 0] = [0x8000800100000804000140000000000002000a000000420200080000000, 0x8000800100000804000240000000000002000a000000420200080000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x8000800100000804000140000000000002000a000000420200080000000, 0x8000800100000804000240000000000002000a000000420200080000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 22
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000800100000804000140000000000002000a000000420200080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x8000800100000804000140000000000002000a000000420200080000000 (by simp)
  refine peel_all [31, 45, 53, 58, 85, 87, 101, 154, 156, 174, 183, 204, 219, 235] 0x8000800100000804000140000000000002000a000000420200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8000800100000804000240000000000002000a000000420200080000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x8000800100000804000240000000000002000a000000420200080000000 (by simp)
  refine peel_all [31, 45, 53, 58, 85, 87, 101, 154, 157, 174, 183, 204, 219, 235] 0x8000800100000804000240000000000002000a000000420200080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 (by simp only [e0, iff_true, iff_false])
