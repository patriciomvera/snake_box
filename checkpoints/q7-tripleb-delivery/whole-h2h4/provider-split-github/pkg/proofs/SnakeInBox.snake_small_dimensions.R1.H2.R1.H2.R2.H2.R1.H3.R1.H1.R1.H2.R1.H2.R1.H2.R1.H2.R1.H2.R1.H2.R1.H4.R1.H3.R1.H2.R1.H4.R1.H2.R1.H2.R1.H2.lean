import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1b62744d88b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3945686d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xdfdb836e)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3546689d)) (.fork (leaf 0xf21a433865) (leaf 0x13d84a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc357f23c)) (leaf 0x15e2a4538a3))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x4f01e)) (.fork (leaf 0x14624c41803) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xfb5ef25c)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1ca19431825) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb255d2b8)) (leaf 0x17e27c4781f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xeb5cf252)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da3ac7186b)) (.fork (leaf 0xe21b43284d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd259d338)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1422741081d)) (.fork (leaf 0x12e25449883) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x106605262)) (leaf 0x1d636c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 5 4 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 16 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 9 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xe619431823) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2844e81d))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e638c59873)) (.fork (leaf 0xfa1d42a835) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1288a0)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d6394718a3)) (.fork (leaf 0x1d21a432829) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xca58d240)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12222408809)) (.fork (leaf 0x19a2b44688b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x130830)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x126645274))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xba56d236)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1021f43d86d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12c828)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0xfe1bc3384f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd9dac248)) (leaf 0x1de2bc5388f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xba15426845)) (.fork (leaf 0x13e2644b893) (leaf 0x15687c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x10ce12266)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 23 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 11 7 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 26 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ea3646a895)) (.fork (leaf 0xd619c32863) (leaf 0x114621440))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x14227c4e89b)) (leaf 0x1b62ec4d88b))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ea3cc71873)) (.fork (leaf 0xea1cc32835) (leaf 0x148689510))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe2dbe24e)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf21a433829) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc6d8623e)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x2402803004003004)) (.fork (leaf 0x1922a444809) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xfe5f525e)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ba36c6585b)) (.fork (leaf 0xda19422825) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb6565234)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3545a875)) (.fork (leaf 0xf61cc3585b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc214426849) (leaf 0xeedd63aa)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1d638c658ab)) (.fork (leaf 0xe21bc35867) (leaf 0x13d673282))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd5da4346)) (leaf 0x1de2fc588af))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1aa2744a893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x109e0c416)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 17 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 25 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xea1b432863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1be36c6b8d3)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfe1dc39837) (leaf 0x14685c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe7dc8250)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea39452865)) (.fork (leaf 0xe21b435865) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xce595242)) (leaf 0x1d62bc5582b))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15e27c4788b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1035ff3fc)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xee19c23827) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbf57723a)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x110a1f)) (.fork (leaf 0x2022043e841) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xb215429815) (leaf 0x12d8aa)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1e61ec3b873) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdcdb2362)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0xea1cc2a853)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x134838)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 15 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 8 5 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 23 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 12 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e635c69893)) (.fork (leaf 0x10aa13) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x17e2bc4f88f)) (leaf 0x17627c4d88b))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x2023c4778b1)) (.fork (leaf 0xf21d439865) (leaf 0x144858))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe0dba372)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21a433849) (leaf 0x13065927a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc4d82302)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x6b056)) (.fork (leaf 0x15224444809) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xfc5f13e0)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b235c4c859)) (.fork (leaf 0xea1a432845) (leaf 0x1398c2))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xb4561234)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f23d46a8b5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x148860))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xed5d3254)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfa1b43284d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xd45a1246)) (leaf 0x17e2c4578a7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x15a29416825)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x108e0a264)) (leaf 0x10f1cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 1 2 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 17 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 10 3 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 25 3 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ee35c63897)) (.fork (leaf 0xe619c31843) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1da3ac668cb)) (leaf 0x1ba2744681d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf21dc39867) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xe6dc6250)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1d61bc3584b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x121812)) (leaf 0x1d62bc558a3))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15a2744680d) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1025fd3f8)) (leaf 0x1181c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1c23746d89d)) (.fork (leaf 0xde19c31827) (leaf 0x128649276))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xbd5732e4)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf4de2258)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xdbdb035e)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xa213c2684b)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x10de14266)) (leaf 0x1c2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 15 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 23 4 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 19 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe61ac32863) (leaf 0x115623444))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1622bc568ab)) (leaf 0x17a2744d81d))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf21d432835) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe3dc037e)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023846e8a1)) (.fork (leaf 0xe21a432849) (leaf 0x133e604be))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0xc8589310)) (leaf 0x1d62bc568ab))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11620c05803)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xff5f73ec)) (leaf 0x1ca334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1b634c6585b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb8569236)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023e47b8d9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe214426811) (leaf 0xf0dda256)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xfe1bc35867) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd7da8248)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x720dc1a833)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x10ae0e41a)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 22 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 18 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 11 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 25 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xea19431825) (leaf 0x138840))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1f63cc758e3)) (leaf 0x13e26c4b81f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe95cb252)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1d239464869)) (.fork (leaf 0xda1ac3282d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xca13424845) (leaf 0x122894)) (leaf 0x1da2f4588ad))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x13a2540e815)) (.fork (leaf 0x16224447889) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1318b2)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1c23746a8cd)) (.fork (leaf 0x398370680ce18823026) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xc157b2f4)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x85)) (.fork (leaf 0x20220430841) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xea15429845) (leaf 0xf8dea25a)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1e61cc31853) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdedb624c)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xee1cc33863)) (.fork (leaf 0x1b627c4e89b) (leaf 0x2b9))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x110619430)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 79 [77, 75, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 16 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b635c69893)) (.fork (leaf 0xfe17c2781f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ba3344e88d)) (leaf 0x17627c4d893))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e23bc758af)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x146685286))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xe05b9370)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ba3544e85d)) (.fork (leaf 0xd219c32829) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc3d802fe)) (leaf 0x1171a7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x6704e)) (.fork (leaf 0x18628c41803) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xfbdf025c)) (leaf 0x2023045c8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1b235c64859)) (.fork (leaf 0xda1a432825) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0xb355f2bc)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xfa1ec3585b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x12a8a4)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f63b47586b)) (.fork (leaf 0xe21b42682d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x123816)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x7a0d416825)) (.fork (leaf 0x16625c49883) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x107607262)) (leaf 0x1d636c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 5 5 (by decide))⟩,(bitC h 18 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(prev h 0 7 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b235c63897)) (.fork (leaf 0xd619c31843) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ba354668c5)) (leaf 0x13a2544681d))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ea1d432855) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xe65c5250)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1d61b435863) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcb58f240)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x15222414809)) (.fork (leaf 0x19a2b44888d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x101dfc260)) (leaf 0x38c398670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13b846))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xbc5712e0)) (leaf 0x1822844e821))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf3de0258)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1de1bc3384f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdb5af24a)) (leaf 0x1de2fc5788f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xea1942a845)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x10d613266)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 15 4 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 23 3 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 12 3 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 26 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xce19431843) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x17a2d4568a5)) (leaf 0x1ba2744d88d))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f63dc79873)) (.fork (leaf 0xea1cc2a835) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe35bf24e)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1d21a433849) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc758730c)) (leaf 0x1762bc568ab))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19623445883) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xfedf63ea)) (leaf 0x1ca354628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be36c6585b)) (.fork (leaf 0x1ca1d432845) (leaf 0x13a844))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x11b806)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x149862))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12b8a6)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f63ac6586b)) (.fork (leaf 0xe21bc3384f) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb214424809) (leaf 0x124818)) (leaf 0x1de2c45788f))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1622b41882d)) (.fork (leaf 0x16a25449815) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x10a60d418)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 6 5 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 22 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 25 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ca1b432863) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1da3ac728e3)) (leaf 0x3705009d1342504601c))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ee1dc39837) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x129822)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfa1b435865) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xca15422843) (leaf 0xcf597242)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x7a0d40e815)) (.fork (leaf 0x12223c46889) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x103e003fe)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xc05792f0)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x2022043c841) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xba15429845) (leaf 0xf7de825a)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1e61ec39863) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12681c)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x20238440861)) (.fork (leaf 0x13e2744d88b) (leaf 0x2b5))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10fe18268)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 23 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021842c821) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ba3544e895)) (leaf 0x1b62ec4f89b))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f63d479873)) (.fork (leaf 0xfa1d439835) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12789e)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1d21c434867) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x11f88e)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x15e0c41782b) (leaf 0x2102202402803004)) (.fork (leaf 0x15226444809) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xfcdf23e2)) (leaf 0x1c631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23646a899)) (.fork (leaf 0x1ca1a432825) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xb5563234)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe214427811) (leaf 0xee5d5254)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1f63bc7586b)) (.fork (leaf 0xda1942682d) (leaf 0x141852))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd55a3246)) (leaf 0x1de2c4578a7))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xee19c1b827)) (.fork (leaf 0x1aa2644a893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x10960b414)) (leaf 0x1ba344668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 21 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 1 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 17 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1c61cc33863) (leaf 0x1378be))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1b235c6a8d3)) (leaf 0x3705e0a013a2504601c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf21dc33837) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xe75c7250)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3b472865)) (.fork (leaf 0x1d61ac2582b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xcd593242)) (leaf 0x1d62ec578ab))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x13a2340e80d)) (.fork (leaf 0x13e2444788b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x102dfe3fa)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xce18c23827) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11d80a)) (leaf 0x16629c51883))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x2022043f841) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xf5de4258)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1e61ec3a873) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdc5b1360)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xbe16c2784b)) (.fork (leaf 0x1b22644b889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x10e615266)) (leaf 0x1e234466891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 3 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 19 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 12 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xd619431823) (leaf 0x1368bc))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da3ac568ab)) (leaf 0x1422744a81d))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f63cc59873)) (.fork (leaf 0xfa1d432855) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe45c1380)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf21a432849) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x120890)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x14620c11803)) (.fork (leaf 0x15a2744688b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xffdf83ee)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f636c6585b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x125643484))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xb956b236)) (leaf 0x1822844f821))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf1ddc256)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xde1ac3382f) (leaf 0x142854))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd8daa248)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1aa2744a815) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1338b6)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 22 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 18 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b235c6a899)) (.fork (leaf 0xca18c22825) (leaf 0x11de34270))) (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xb155b2b4)) (leaf 0x1be27c4d81f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1021e42c839) (leaf 0x14785e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xea5cd252)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1de3b47586b)) (.fork (leaf 0xfa1b43582d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd159b244)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16224446889) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x105e04262)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c23746689d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12d653278))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x11e88c)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x87)) (.fork (leaf 0x14622c41803) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12e82c)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x145683286))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xdf5b736c)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x2023e440879)) (.fork (leaf 0x1b62744d893) (leaf 0x2bd))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x110e1a432)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 21] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 9 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1be17c2d81f) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x17a2b44e88d)) (leaf 0x1b62ec4e89b))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x145e84506))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xe05b924c)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa3746a89d)) (.fork (leaf 0xd219c32849) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc357f2fc)) (leaf 0x34c3985b0a814e28843026))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x5b036)) (.fork (leaf 0x18624c41803) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xfb5ef3dc)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1c23646b859)) (.fork (leaf 0xea1b434865) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xb2d5e2ba)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfa1ec3983b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12a824)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63b4758cb)) (.fork (leaf 0xe21b43282d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd2d9e33a)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x14227c1081f)) (.fork (leaf 0x13625449883) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x106e06262)) (leaf 0x1d636c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 5 4 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(prev h 0 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 9 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe61ac33863) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63cc5d8b3)) (leaf 0x1ba2844e81d))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xea1942a835) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xe5dc4250)) (leaf 0x17a2d459895)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x10210418821) (leaf 0xcad8e240)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1322240c809)) (.fork (leaf 0x15a2744888d) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1308b0)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x126e46274))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xbbd702de)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1021f43683d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12c8a8)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xde19c2782f) (leaf 0x14167b284))) (.fork (.fork (leaf 0xb613425843) (leaf 0x12581a)) (leaf 0x1de2bc5382f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xda19426845)) (.fork (leaf 0x1ae2644b893) (leaf 0x1568fc))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x10ce12422)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 15 3 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 26 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xe619c32863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x17e2ec4f89b)) (leaf 0x13a26c4a81d))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1ea1d439865) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe2dbe37a)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1d21e434867) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc758723e)) (leaf 0x15e2b4558a3))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x640a813024043084)) (.fork (leaf 0x11e23445883) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xfedf625e)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x1ca1b432825) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xb6d66234)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f23dc798d7)) (.fork (leaf 0xf61cc3583b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12b826)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1d638c6586b)) (.fork (leaf 0xe21bc3584f) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd65a5348)) (leaf 0x17e2c45782f))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x10a60d264)) (leaf 0x1ba3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 25 6 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xda19431825) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3cc6b8d3)) (leaf 0x3705e0a013a2684a01c))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23d4798d5)) (.fork (leaf 0xee1cc33837) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe7dc838e)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ca31452865)) (.fork (leaf 0xe21b43584d) (leaf 0x13866927e))) (.fork (.fork (leaf 0xca13422843) (leaf 0xced96242)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xde13c1780f)) (.fork (leaf 0x15e27c4780f) (leaf 0x151872))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x103e00260)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x13c848))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xbfd782ee)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2022043c861) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xf75e725a)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1e61dc39853) (leaf 0x143856))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdd5b324a)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xf61cc2d853)) (.fork (leaf 0x13e2744d893) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1348b8)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 15 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 23 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 20 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e635c69853)) (.fork (leaf 0x1021842f821) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17a2d44e895)) (leaf 0x1b627c4d88b))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee3d479873)) (.fork (leaf 0xfa1d439865) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x12781e)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21a433829) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x11f80e)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x79072)) (.fork (leaf 0x19224444809) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xfcdf225c)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23646a899)) (.fork (leaf 0x1ca1d434865) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xb4d62234)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1488e0))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeddd4254)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f63bc758cb)) (.fork (leaf 0xfa1b43282d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd4da2246)) (leaf 0x1622bc5388f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xea1941a825)) (.fork (leaf 0x16a2644a893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x10960b264)) (leaf 0x1a2334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 77 [79, 69, 109] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 21 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 1 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe619c31823) (leaf 0x13783e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f63ac6d8cb)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xf21dc39837) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe6dc638a)) (leaf 0x16a2cc4a835)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e63ac71863)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x121892)) (leaf 0x1762bc5588b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xba1340e80d)) (.fork (leaf 0x19a2744680d) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x102dfe260)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee19c31847) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0xbdd742e6)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x2022043f879) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf55e3258)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xee1d439853) (leaf 0x14267d284))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdc5b124a)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xba16c2684b)) (.fork (leaf 0x1422644b889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10de14426)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 15 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(prev h 3 7 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 19 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 12 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xd619431843) (leaf 0x13683c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x17a2ec568ab)) (leaf 0x1ba2744d81d))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3cc59873)) (.fork (leaf 0xf21d42a835) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe45c124e)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xe21a432829) (leaf 0x13466127c))) (.fork (.fork (leaf 0x10a13f) (leaf 0x120810)) (leaf 0x15e2b45582b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x12620c09803)) (.fork (leaf 0x15a2444688b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xffdf825e)) (leaf 0x1ca354648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x125643274))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb8d6a236)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1f61ec3583b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xf15db256)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xde1ac3384f) (leaf 0x13f677282))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd85a9248)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1aa2d44e895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x133836)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 22 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 18 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 11 4 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ca1d432863) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xb0d5a2b2)) (leaf 0x17e27c4d81f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1021e43a869) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xe9dcc252)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1d239454869)) (.fork (leaf 0xfa1b43584d) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd0d9a244)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xea1541a815)) (.fork (leaf 0x14224446889) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x105603262)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1c23746a89d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11e80c)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x7)) (.fork (leaf 0x12622c41803) (leaf 0x14c868))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xf95eb25a)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1e61cc29833) (leaf 0x144e82502))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xdf5b724c)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023c440871)) (.fork (leaf 0x1762744d893) (leaf 0x2bb))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x110e1a268)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [77, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 9 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e635c698c3)) (.fork (leaf 0x1be17c2781f) (leaf 0x1358ba))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1da3345688d)) (leaf 0x1b627c4d893))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x146685508))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe0dba24c)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1fa3746689d)) (.fork (leaf 0x1d21a433865) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xc4581300)) (leaf 0x15229c52889))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x6a054)) (.fork (leaf 0x13224444809) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xb215422815) (leaf 0xfbdf03de)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f23646b859)) (.fork (leaf 0x1ca1b434865) (leaf 0x139842))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x11a804)) (leaf 0x3785f0a013e2684701e))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23d4728d5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe214427849) (leaf 0xecdd2254)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1da1c43684d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x123896)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xda19416825)) (.fork (leaf 0x16626c49883) (leaf 0x153876))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x1328b4)) (leaf 0x394368670cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 77 [79, 73, 109] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 21 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ee3646b897)) (.fork (leaf 0xd619c31823) (leaf 0x11862926c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1ea3946a8c5)) (leaf 0x17a2744a81d))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ea1d432835) (leaf 0x14c691520))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xe65c5388)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1d61b43582b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xcbd9031e)) (leaf 0x1762bc558a3))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x19222424809)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1025fd260)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c23746d8cd)) (.fork (leaf 0xee1a433847) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xbcd722e2)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1f63cc758db)) (.fork (leaf 0x1021fc2f83f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf45e1258)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1e23b4758cd)) (.fork (leaf 0xfe1bc2782f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xdbdb024a)) (leaf 0x1de2fc5782f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xde19c27847)) (.fork (leaf 0x1ae27c4b893) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10d613424)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 15 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 23 4 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 19 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 12 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 26 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xce19431823) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1da394568a5)) (leaf 0x13a26c4681d))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee3cc718b3)) (.fork (leaf 0xf21d432855) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe35bf37c)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x2023846e8d9)) (.fork (leaf 0x1d21a433829) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc7d8830e)) (leaf 0x15e2b45588b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1962ac45883) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xff5f725e)) (leaf 0x1aa334648c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1ca19422825) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb7d68236)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xc214426811) (leaf 0xf05d9256)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0xe21bc3382f) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd214424809) (leaf 0x124898)) (leaf 0x1de2c45782f))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1622bc1882f)) (.fork (leaf 0x1aa2744c895) (leaf 0x15587a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10ae0e264)) (leaf 0x1da3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 25 7 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea19431845) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x104139) (leaf 0x1ea3cc728e3)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0xfe1dc33837) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1298a2)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f23a4728c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x140850))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x122814)) (leaf 0x17a2c4568ab))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xba1540e815)) (.fork (leaf 0x14224447889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x131832)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12be50278))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc0d7a2f2)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x5)) (.fork (leaf 0x20220438841) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf85e925a)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1e61ec39853) (leaf 0x144681286))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12689c)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xd219c32863)) (.fork (leaf 0x17627c4e89b) (leaf 0x2b7))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x110619268)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e636c69893)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1be35c4f897)) (leaf 0x1b62ec4d893))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc718b3)) (.fork (leaf 0xea1cc32855) (leaf 0x148689288))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe25bd24e)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21a433849) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc658523e)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x610a212422843084)) (.fork (leaf 0x19226444809) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x12f82e)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be3746d85b)) (.fork (leaf 0x1ca1d436865) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb5d64234)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xee5d53a8)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1da1b43284d) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd5da4246)) (leaf 0x17e2c45788f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16a2744a893) (leaf 0x154878))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x109e0c264)) (leaf 0x1a23346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 17 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xd219431845) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ea3cc6a8d3)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xfe1dc39867) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xe75c738c)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1da39462865)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xca12422843) (leaf 0xcdd94242)) (leaf 0x1d62bc5588b))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xda1341680d)) (.fork (leaf 0x15e27c4888f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1035ff260)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xde19c23827) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x11d88a)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x2022043e879) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12d82a)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1e61d439853) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdcdb224a)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xba16c2a853)) (.fork (leaf 0x1b22644a889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x10e615428)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 8 4 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 12 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe619431843) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3ac578ab)) (leaf 0x1422744681d))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1e638c698b3)) (.fork (leaf 0xfa1d432835) (leaf 0x1458da))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x128820)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1d21a432849) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc9d8c240)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x18620c21803)) (.fork (leaf 0x19a2744688b) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1005f93f0)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x390360680ca18822024) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb9d6c236)) (leaf 0x1c22844f821))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x104a07) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf25dd256)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xde1ac2782f) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd95ab248)) (leaf 0x1de2fc578a7))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x20230440841)) (.fork (leaf 0x1aa2d44a815) (leaf 0x185703604))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10c611266)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 22 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 18 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 11 6 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ca19431845) (leaf 0x11e635270))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0xb1d5c2b6)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1478de))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xeadce252)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1da3ac718cb)) (.fork (leaf 0xda1ac2682d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd1d9c244)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x13e25c0f817)) (.fork (leaf 0x340580a012223846010) (leaf 0x152874))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x105e04406)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xe21a433865) (leaf 0x12de54278))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc2d7e23c)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x4e01c)) (.fork (leaf 0x18622c41803) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xea15429815) (leaf 0xfadee25c)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da394668ad)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x145683504))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xdfdb824c)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023f44087d)) (.fork (leaf 0x1762744d88b) (leaf 0x2bf))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11161b268)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 9 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 21 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17164f983d28b871c8438f829c8b7720242dd45c192ca25d22dcc5b912fd16f62fe862e8b77201c14e45b98c5e284431645b78d7a286435d45b592a625544cb45b388be27942304597931606ec2cb458f92fe1d7c2c745638ac6261a2cbc5110a091656406829c866b261419a89e70661164e4b787bb11b50cd619a89848a7f0b4429f40938126260a2c8c29104b916363af86a30b19163e4bf88750c0618ba2c6c5a711ea1af22c5c2e105b60a6a044c0890bbe261a2c4c45b08c6041c241829e847f20ac11f88308b0f0aa438d86770cdd161609984728b07262c38d8581928224922bfc70b0e2215822bec2670382096a2bdc2a90cee1a7c3374579836a09722bbc95f1276240c4b945758eca1dac4cb457392fe021413380c28ae318cc4bf456f8a6613f22b6c889111e265a2b0c8390ac115ae4368865132d159e1b4836b0535158e29888190ac320f4150455f8c6e25fa2a8c0e301ca0a7a2a0c9511282141229ec7f30fee0a7229dc983041a2734104441f8bb6107c1f3897e8a6b02444c14531930e205412188188a5f0d841ae829a8a570cec1a0829e8a5337c4700440b8816314a290c40b18a1140e2058c4e89f7102c62644f98816312a16bc2d716d913de16b8b6a89eb0b5c5b444f385ae2d9a276c2d716c90dde1bb8b5e898f0ddc5ae44c586ee2d6a25ec37716b112b61bb8b5686f30de45a044ab86f22cfa253c379167912661bc8b3a88df0de459c445780162cc21cac39515bd11561ca8adc88a70e5456d444f872a2b620ffc1ff157d0e161c28aae88930e14556438987122a821b2c389153d0bd654882f506ca2a0a223c2f514fd110e4be87a4885f25e43cf442792fa1a0a20fc5df0bb6107a210c3df0799107e4bf803d017d103637a867b0d85102e62380011891102606a805301b50f6645388a905390f560be86c487470c3c02e831687371b0c50186c0871b2adc55c808b8bba022c4c34379966a0aa459b437796a62d5409ac13513050d9e5a189c916890bde5b7869b16e10b5e5b082cb16c50b565908b1f15ea270457b400b95c6002c1ba839516360b545678adf15de002c1ca81ff16360b5458e8b03160a2bd457b8aeb15ba0e6c56642d5961a2b144df8ac680170e8c1ea839515c20dd4569838d15860e1455a837905ae0bdc1b3837705aa002c6ff8dfd1489002e0058a5285ab0b54530437786ee29aa1b3c36714f10bde17b8a8885af0b5c54c437986f22a9a1eacae315e50e8e1ca837503fe2c1c5848af515ee2b8c5778adf15a20e6e55f8ab713722ae217ac2f514da0a8c53742f585ea29c21cacad505562b5a1bac1ff071a2b020ffc39507360dd41b282f515262a545468a81150629f453881ff14dd0e6e1c48aa2872b0e14558438d871a0e241bc8aa4871b0e1455943899536000c54e438595520a9c555437985ae0dd454b42d785ee0b5c54342f786ce0bdc53b436786ee0d9c534437786ee0de46fe8dfb14850de60058a5086ef0b5452f437585ae0d9454242d785ee0b5c53a42f786ce0bdc533436786ce0dd46fd8df914810dd60058a4e86cf0b5452e436585ae0bd453942d785ee0b5c53242f785ee0d946fc8df7147d0d960058a4c85ef0b5452d42f585ae298c17a82f71bea37cc51d42f78016292217ac2d514ad0b5e16b82f51bee37d451e42f58016292a16bca5905ab25ec52a400b92ee291a004c0091402002a169c00913fe002a168c00913fa002a167c00913f6002a166c00913ea002a003c00913be002a002c005134e001a165c005134a001a155c0051346001a001c0051342001a000c001133e000a154c001133a000a153c0011336000a151c0011332000a150c97d12f2264a14fc97b12ee264214ec97912fa263a14dc97712f6263214cc959001509fe484800a84f3225c005426b8f66001a121c7b1000d08fe3d68006847b1eac003423b8f1a000a11cc789000508de3468006846b1a2400342338bde001a118c5ed000d08b62e280028453170400142218b76001a100c5b9000d07fe2c9800283eb001c2c8800483e7001c2c7800483bb001c2c6800483af001c2c58004839b001c2c48004838b001c2c380048357000c2c280008307000c2c080008303000c2bf800082ff000c2bd800082df00242bc800a82d700242bb800a82d300242ba800a82cf00242b8800a82cb00242b6800a828f15840044145881a00220a1c2d70009050616a8004827f0b44002413d8596001209dc2a9000104e61538000826f0a8c004412985420022086c1470009042e0a280048213050c002410782820012082c13f0009040e09e800481fb04ec00240ab82720012054c1370009029e0858000814b042400040a381560012050c0a90009027e0538004813b0294002409b8146001204cc0a10009025e04f8004812b0274002407581360012037c099000901b6037800080d701b4000406980d60002032c0690001018e032800480c3018c002405f80c2001202ec05f0009016e02e800480b3016c002405780b2001202ac0570009014e02a80048053014c0024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x45c08747918df21e42426c2a7012201c23d9c93f0f651d16108811b0e8a1ce23c5c98312ae1caa39ec2a30f151b661538726855b121436c400180020acc20a82ac8b830aa40ac812f021d002600485c08d1f25fc2fd868e8b0b255c2c2898289d3099c2bc448989aa0b3c244834709d118de02f805501bd18c64bf8631141a157a2f8c25713a2096a0a4c2cb090a04ac0cc811d029114162ec82ab0e7a21342f84501931614144f9850081bb18dc06e46898d12262a11fc23f131102b615580ac89fb13f44c54787800e1e1a1ccc399130d1e3e000878e8acb0b4c2b240c3818625fa317c62f12fd18b6316897e914318c44bf481b9036261a416c82d131120d641a8988902f205c4c3489f80020ab240cc819130d16fe00185be881f0aa40874397872e261a1cec39d130d0b36166840e91370a9c03840c7818e25fa05fc0bf12fd0306060897e818b03144bf4899854600aa16cc00505b1225e1658148912b0b3c27440678006019a213c135084d19be154866e840f081c4c142098412260a102c20513050a9600382a48417082c4c1432f865e2612446c2d312e50cde19b8984865b0cb44c2483190622622415c82b131121e6493898a90db24ac4c5484b9246262a424c92d13152116494898a908324944c544ff89fe262a2b4c2a70b91129e0048568891f1224247899488a71a6447a86c08713129c2298b2916422c7c420845316520b5458f8b211656195c5868b1115f62b8c1c4484192fe03aa229c453108221142298ae307122bf4572844f0f3e0e3422483650f5e111c53d89ad14f921162298af715f62b8c1c4484195ea2bec5718388906706d4417c28b04bd1a0e68486831a151c4e389856090532e8437e8ba2904b107414d454d801215342b4481d80c20a7a40ac8df1452235a3d7c7af151d144e2898dc49027144c6e1445388a62c5a1c6c38d15751e7e3cf8ac890230b744c2480d9b3e13946d0480783d2272c0f647f389c213544ca47ef996e0d0c65c47ed9a1220fc685413f861e04fc18847eb8a5e0f8c1e947e9800a0a7a3f3cc2d051e30aa3f0cc0117ba2f923edc98b1192233449247d3817e25fa3e7c31713560c4a3e4c5670a0d1f1e15e89868f8b260c105820308f6025439147b78aaa097a3dac93b126a265a2eac5d30baa173c4c3897f07c602fa3d9c941128a261c15e845a8f63261416e83ff0ed91ace15e852308b51aa641d8837132d15be3fa87f90ade262a34fc2b90906117a2ccc97f018e26ac061445792520ea63fa898686f3260c107820a86ef1a7c352829c851f0a3c4c14375875220fc4c34333866626121b3c6b30d6a0a721a7c2a30b310b5e35786a9053907fe65b834f1971002e1b387b105ae0ddc1c28b5106f2002c57181ff15d6115c16a8afe8017115c16a837516062c640058b328f630bdc5bd4367971a2e2c3d8836716f91ec61c28b4d098e13dc255c2f716f10e1625587b108a62c641c2837516091ec65978453162a2c345968b2113862c7a229c38516022b8c1c4c2f515cd0e1617a81ff15d90bd622987b10f660e141c487af05e91ece1c68abc8f631e7c56547af9516014454647ad9872001c61d47ab98e6001463a47a599020ba464144039a7a100c69f45dd9b2a133c6cb45138bba37042898dbe8bbb17744c544559bc20b4c6f143959bd200246f5437583fe2bc41ca879f06ea2b3a0ffc4550f4a0e340ff47a58f3e2b321c6cab7071a25fc0438ab88f47261463382c918c9080e10189828f3f2b140498ac68f332c7c59086630cc20a823c8c5a30d891e364ae88f311b11e2e2fa859d0b3117ce2f985f5053912366bd848d1af90d6e4098986846b1bac11a86ec86ab0d6c1aa829e8e0b260c09687048f13262c4918a2f1255083610689828f0b236450f88e08edb2614295829f0ec7011419a475d913e228414e47578ca20a823a9c3ff079d1d3e0db81b90535050e18b83a308c6116c0a18107053d1d1e2ac83ce8c6b18d44bf4745937607aa39cc211023607b2398c75f01851cb62a8829f006e032228dc51b042a07a2395c13104051c9e0dc80708e47120c242829e8e231fac3f782a08e1b261c40c8a2710351c2e29583108e0f20544c347058422082a380c203041202ac37fc213053d1b8647a88f7057a0c3a36ec705132d1b6e0f389b503d51b6608e85b28d97121408e845e8d27121408e846080a301444c246918cca199c4cb468f8ba218ba2cac80f0b291a363db829c8d1717e443145dd9b7e37042ee8943130d1a265e387290e6e2492343c6f114121bba341c849108a0a8230dc77b0c3519e63dc88a711b119d629183988cdb20bc4c4433186622612335cba71779085e5f8821717e519a640e89868cbf14640f5464d8daa1b6c35f464b9b520b3c6d5464993ba095a323c28b01bd191614980de8c870a843cb881c8c6f26f406c4633924e288c496462b879e27bc1e5462399b633ba310cd49059a352a30ccdcb0c31187e14880d88c3b27c4282461b8ebe17dc4b486a30b861d422e3c5c71ba918662e38dd28b2f104c2cb461784b2276c12a46158ebe1a8c11bc6bf046e1af2309c6a312d2237a2f7c98509b60cca2f6c5f30b91165e4c585330b2d17ae46e8a3911b517a637b86fb132d177e16785de890f35ec2438d7c8bbf12c423f84d109d117766df85251b81171e6e782d11ba1) (ReplayFast.packedGroup 6 0xb5617a82d507191136226847a942700f42d380be941f3304505cc9719551c3e5d0870f174528260618059017d06865d081a1174528064e486be8ce70f6433949ff8a7214cc43c49fd88ee279c23d49c393861b02375c4ab09ed080610086ea8f1f229c3c749fb91ea2362119c66904661c1a3c7c7930f1d09ce139826d11ea10324fcc2f105d60a6a4fac1c703920a6a4f8c1bd037e0a6a4f5cc55057e315a4dbc481136d08c641a8231105527961388263132921e64228a3910f1080610086f0811302242ed80be835306a444a4673853a19cc33749e1852203524efcd011a2d276e039889a829b01340a649cf87c60f324e4c8e911e6265a4e2c37711b1114e22989c3942a1afa4e0cd671ae636024dfc3ff079526e61ba829e936f11fc4ca43d187a227b41e649b3979e2f924d6c5d30ad126ae2ec881e934f168414e49a588fe135c23d49a38b9e15a24d0c255139e096a321c9870ac615842ec8642933f15841508797103526762f3856889a7134c257499b92fe22042d3899992fe176c3b4862e9327098c140825a92f31d7c4bc4991851603524c7c09f013603124c6c29d0d4e0d3a4c0c8a707b20d9c1a7497d839623da4bdc75912f31a543a846a18e421a844ba85c28d57167c1a746a78d561a9c14e415182a20a6a4bbc28904bd1a86350869d053925d62d0834e9157105c20a829a885b22ac216898a92e70c444f1831492e3261c3ce857692df1d6435187508a4b1494287884492cb17842e4495f927e2102045c08b12fd145628a85251081209635188ef11c5106e20d882492b7048426682bd0d6627dc22c414d805e053444c49598396260a215c97f04ee01e405f4429885610a414d49578332067414f4951810a0e624a3c2bd099a0c3a47bc28904da052c12f46d980f21b62452c98b127a227442048a38c0a15a2439c8a3114a0a72438c87107e6261a2bbc98710d61c1a169c87305a61dac2bb48c992fe031c4db80c0918b020406148c399c633fa460cce319f122f665e8cd29177324c65347ad992632b23d2c7ad0f4922e65fb8c0a916f2fdc60846858d0a2f82459cbcb17c11f9e5e58be689db13b45de42f785ee2e623d5cb8117311e8e17b8b9289f32e045c944bd8892232468844498892231467d44498892230c67244498892230466a444988921f9c65f444988921eac65444498f46112425e84f918b91e8e3d18c9488931ebc22488bd18451ebe3d388bb18191e9e3c188b917f11e0e34288b717c51a1634288b317991a1627687af177d13b625684ed175112b617b84ad17290bde23782f7170500ae007800d0546012c2c5802a80e30a9c03d81c900e117b640485cf054e1c742f385ec8c971dac169887f120625344b945dd8f061a12294c9710f4d0bd617a88f6871b0bd4588838d0c962c9a237c2f508de14a458945138bba144a468c5dd11a1232e46588d0928b35e46c349439aee361a496cd791b0924ae6bb8d849253357c6b649279abe35aa492cd2d0a05248e6838d1c923b341468e491b9a0e346a48ccd051a35245666d8cf0922732cc664490d996a332a485c4f5193d102e60b840a92133064205490197da300a47fcbef180923ee5e28bd68017002c5da48f980162eca47bcb1108dd0bd647b82f515d123de5728afc872b37641ca44f79bae0e52263cdd91bb912ae6eb8ddc870b0e145ce4447870a2e6a005c38500162e7a1c4c44717090e1647b84ab09ee131c1c48385169d23de2238b8891bb111c5c343959bb60e522e3cdcd0b8d144e6de851291a336ec28948139b72204a466cdb7102517766c985dc919736442ee479f9b1e1e7a310cd8d0f3d14866c585208a0734ec28144fb9a7213ea201cd370c42100c6a146218c42353a464ccf7118b3384461ccd1118332ec3f3cca50f571e8c64844f598c613d2279cc6109e5131662f84c48f4b316c25e47a389f21e943d58c590f4631a23d5c7ab18ed1e963d28c84881730a42054499984e1262227cc25089d1eb6610844889f322f427c87ad183e1f9c61747ad8f5a30f245ecc0911772fd445ccbdf116f2f24459cbbb0f5f2e94276cb91095b0bdc5bf446f964a0e3217bc64b05ee13b42568b47164611ba17bc2f716e5192e587852995ca2be21b2ca7d06c9115653d8364872b14a41ca84551bcd0e561ca8dee8a5314a432584551bc9192e1ca8dec8bbb192c6d385dd1b39192e3258db08f3f1e7c6d285dd1b351e7e3258dae8a4314846d185dd1b3114863258dac8a07140c2018d468a0718846a944fb89f6100c6a244fb8c42354227ac4f509f61e8c63844fb8f5631fa27ac7a5191913ce27984f50f4631ba27ac7ab18f913ce3d28c8a898b131427987a318d913ce3d58c7a898b1e9464444bd897a13143d18c6a898b1eac63c44bd8f4a321a205c40b097a1f9c61b44bd8f5a311224cc52109321f9c61a44998f5a310a227c503089e1f9c619444f8f5a3102224c4fb08921f9c61844498f5a30fa223c44709ea0e245a584c4888f0bdc5bb438d871a13cc25e849916910e3617b8b7486cb113c3cf838d08920d9422387ae8b5316a401e897e916334cc1f48d30880f101c4c246dd907620dc36e856088af1444293852308ad1c0638089828e4f0a9c04887268b9b099409081ea8b930a9c2e685c88f8f24fc4a289410f8e118a08bc8df09ca2612087c2a9082e))) (q (ReplayFast.packedGroup 6 0x9dc5384ad1882a29023c7c7b90f1d25f62aa897c944b1c5c2e988a2942b25fc1f1857285db0bb459e45f58f7e17d2249c5b115a112366bd8d7d091a124a38aca25130d0fbe1f78a148cdf1c5433b869d0cdd10be15f842e8f5723743d548c5918a25fa43cc87913152d2e04780da8f2b1e5440f4b1b9636260a5a4c71d0e362d1e3e187c105392d1626484c113292d0e4a0884496831c644204ad392d62b4a59fc93d13152cf62128884967734a427d4b398a72212259bc98b1152160a59ac15b1667013444c4b3184d209844ca4b2f92fe00c40624b2d87b2212a214c42911092cae44e893d10912c7604b80a316392ca64558a4105352c9e2d385a9061d2c963fa898a9573167455c45f58b6217d2591c87913152c764c181b513060a2c29d4b1b851614ea58cc94d11192c5e22e84630246133c35e4a3d839628f258ac26703d12c4e1ff83d696230a2c1ff80da8a4314844934b0f8dfe081a1d7c3af13121fb44c34b0b81b626c406f4b0980de02540f44b0792fe01fc2cc4b059a262c0e5578d250805187e027861e9603027405181e895ff04ec14d4a278132027c0f44a03804200644c1828b0e0118d64bf8571140618d2389c6f9144d1c3e5d08ba30e1e1c4a1d7cd09075e342a57ecb21163e03ba4a5c94b11191a363de868c95f721bc4314617954a185a57cc3df130d2bce242812d13f926b60a78153053526a64d4897e820314f44d640fb936e03ec08087228283050414f4af183ca026c0f54aef97ca2fea540c5a7150107be291808503dd2ac64bf8af715612706310854b13812bb602980c095d706740c24a4992822922004c78100111bfe10886fe95d3241448386a895cf262c29981bb0a012006400880505392b96018830e891f039c074848f0aa1146e0da851a8927124c4ca4ae192fe21d42d388a095a31a5c39e473b97e21cec5f9470b95a214fa0d9c4b70e1506c60d881b313292b7e2a58d6695bb175c1504adb8c22183c14e4ad9810a021c2bb4ad7812620aa56ac04501b9022e3ad85db0c5d021e043808a95a71c644a0892e95a320fc4c4470b85be1c2a567c03714e926f608c81e482870af40a142079306082c4de8206959b09dc0f24acb84fa0792188c03706212b2601b829e958f039c152458f92fe169c2c74ac581b201d406a4ac387c60d8c1e84ac18c0e26723abc98b0a722624401884489a702fc04c80c0896312c4269464f8c9e1d5a55fc1e5020a07a255ec2b7062d2aee07380e9132904460888127824e103a55cc67f11de1af255bc77b12f52ad62ad855310812ace04f809903c50b261648984956311bc0754a6d8a2228f2506c52f139d221e2aa88a490fb21f44438996924b261c4a08a4a9163261c50688168a4322c4492445588aa1482201c8b10805237640688dc8f4b27ac3d244c593d61312279c9eb09e5242e4f5890a888f20342234389901a0e2217bc365101a0bda1c2c80d07091a1640683650d091e0e40683650f0511261b289eb101a11223d1c365101a1e8a3d7c80d06ca1eba3d3c365101a1e9c60544ed901a0d9427644ad901a0d94256446f901a0d9423742d5901a0d9416a48fb801623ea465c4551195144e22a851291a31154468479f88aa1e7a310c4550c4124a65368928924f29b449344fb916213ea281c8b11a5e140a557ca6d1ab5152e5368d5c8803221c44642958a6e136420082950a96129a556c5fb0bfe0f62555c131081d2aa614584e895331d6c54c4aa7853e1c8c15d845c954b05640ad829a954725fc1f38a0895430a7c39182b908b92a7e099820a8beb17d435786aa953b05840b1829a942f085c5ff473f8f22168c37c8a168e771cfc39d82a09537012c14d4a998ef61ab43a849a9818a26a40614a25902e289440c4a978ffa1ffc14e4a17942e1afa54ac97f07ce2a4e01880be949321bc5244a91806225ca547c97f04ce1662546c341006e0c52545c55d12d217c2544c2e305ce0a6a543c987010a148c1cb4a8584ce17c2541cb210cae2c7a540c7690d7929fe145825a94fb0d9440684ad105219aa53dc33d067e265253cc52b058a0cda53bc085010e1c1a53ac97f018226d406245ad8b5a166c1a74a7380fe084c0f64a71824200ec266818494df26143f78cc494d31fbc6604a678b8e233430c8a68938b23d44e248f984ce15542f8400b901a23e45378b8f0342299c0054a6f888e002a0d0c1a116f929b66aa842d1aad20365a1812316891156406898486cb0d942d4845494d70fcc4bf4a699bbe0e52533c3890709267e4cf898694cb054c1214a6382aa298626d84ae94bf182c52ec5b112e9296e4bf826d005e02fa021c4db08e500b6021802d113129660ae815f11b1295e14e82d70c1616c41a740eb964203ac58f4a5587c60f5a529c6070c160a72528c6f908a71a6422942438096293a11ec243047a20d2527c02f113129363298655132d292e4c382bf1493176c3834a0d941a19a2020c02d00822262523c4dd095d29160ae86178522185a521c4cf06ee17aa520c2b511091a0634c8a2e8ce70a7416b86810ce52216163889e87e70fcc4428986947f00cc44c434986920a7a51ec5330a0d28ee0488070945f1bd433d840d140e1b124edc08d13b528ae03d884c944f1bd41504a23890e360250fc2e705c627d250ccd711afd2856264838d8a3a159217accfd1a25) (q (ReplayFast.packedGroup 6 0x283e6518985191e1fbc5074c458f463112386c5610bae1c32624c3f310de0f3a623c28104bd1bae28988130dd53116414866a94d3328c4c28c99195629a261cc20f04192f663ce87068e131e6c56e47038e061c2415045398a7214cc4244bc5968e2ede448886295c7024c1064ab1825a225a53ec8d311aa2102502ca05187215c2375c5c70c321baa466c8cd0c311426284850b132924a6293893d08b50d965718ab086c70d8c5db8ae306c924565db8ae314f922f61b188bc91f70d8c48a462386c6188a17bcae305ed1a165718bb70d091e0e5718bb70f0511261b18bb715c624a422447a395c61e8a3d7cae3176e1eba3d3cae3176e1e9a276cae3176e13b2256cae309590b5657182d48cd72edc33547f9976e23ea005cbb700162f145ec45c78ff2171a30cc7f90c31310e1b18cd697872edc5e14bc1976e2f02620c36319b116ae2938511108100fe2d5803f062d16ae44085ab0c5d30fe19180dc807f0fcc01f4c3d87fe0f2a61dc0330055035e04780d698730fcc187440f850e03b45a54125824a103a61bc96d0c061d42533c7f911a2299a47bc9f511ed30d610b8bda9867001c4ca4497985e125a618c8ef0d462362617c93d010a261a45bc8b7089d30b626788d89857262c49f8b40985327a41864c2782322e620a0c8ed113a2362050c0a100c20502612c52b12e5308e2d282a0984313341864c1f93161fec5a14beb82422e623fccdc70ee637221b1cccd06c633344c487f9199d0d8e4c38363199d1f865f587e08f170ffc145899100960a6c4fa878a84770b2411d8442983b04d43b989fc8d4f1a9c3bd8750940b15c4502855e9773261c3f8886f10312ede5db81c31771285e4c18bdd17d2285a27fc98b0a1e0d7c27f4c1b88c6272c22f4c198dfe201a60bc3e717dd304603f88069383345c4e04c0d95be35ca604c3f115c9055e1f88c0882a3055c0a84c058e8a3012605c8b90f4906ce14f8037036500fe01f862e981300dc18c4c058dfe0a7c04181ec98070af422c4c01851626825fcc7f513112fde0ac815b0acd2fd61ff83ce97df0ffc1e94a3195c62c3407584ac905b26243368a3110592fb61b683ca95f3202c40187f515f20f4a54bca97130d2f9e37f820c88df2b8c2378ab097c72f445f2834897c32abc657435b930e22042ed835a93832cec4e04bdf8f721efc14e42278a56089c53d4a83823e079a237c46f05aa2a0c5864bd7854e0a7234bc7bd0d2d2f360438085102d2f2e1fc83dd079d0e7615f82bd07392f2602c806106252efe02b802906252ef615c869f1396118a5aec3db16b92eee14f82bb0b111aae30086aa86ab32dc1aa8cb89493113c5fd8c0e94432c0c6b1457984ca15e24f5ca211095203614584bd836a09721ceca49130d02761cc809d0739100e4c385db1769043e098810e86cb24a4201880d13d60d9425e8d26889f24a422747a592521e9224cc929093124264948908881724a42054bb5930e25043834a21944221225d9c8ab0e4616ca5d8c41b096e12ba5d7c28904a90126024889883ef07ec0fb8806975309944bb458193161fec2c049e1809e27825d3c12104ca27c403e81e4974b262c4b5880310952e7e3ad8750973b047c242846097371fb467a4b998a46079224bc527127e079224ac495092e0a7a1a4c21717f507fe65b8cb903fe0d22503c6c5140e1b0a4cfc1d703e6267a56ecadd130d2e564b58b938e322ada5c8c07f0191082641f82d88157260c14582090156080a0f5c21103d52e360f581e704fa021c3174b8b820e118a56ecadd0ac51e6e4c388390f352e2637a86c0970f027c1044a03811e280a5c2c215041e26525c1c0170022159a5c0c1230eca1bdc1ea4b7f811e2c2a2e4c5e30b912dee4c18211025a081a5bcc4db022d26c64c2833713620cca5bbc71b0e3a0a72388ccb70e2232e25bac98509c6013c1964b7392fe099c5b8c97f01c62c1a251c4e50946237a5b7c98b1016212a058c3ff0096226405880d89253307413e8c1a870b24a41c289d7172d0e161c28bae93af2e845d189d7171d2db62ff86aa8cb709940aa88328cb3196432d82a096d7021413b8b6983ca2d9e4ec81e285870b0c44f4b6582ae090a304c6050c120a720cfc985009e0ffc196419b833e066c4ca4b01931220ac516882c90bb217417483cc944f0a7c37f8083015b289c5808b09015928764708a1d11ad0e8e1ef82bd0745192613682598c9209625b1c3e9103125de0da897696c317dc3a84b5f8dea19f4361410983d62bc4084852a9017202c4c4479b8f3622c25acc18116b12d761f2899496b7047c22c49bb83d626ec0f64b5986ee1cf25abc079153923fe47f8bdd17d12d5643587fb10c52d4e3e188d896a3070412f4b4f839629fa493c527127a2b9a2e0c6050c120f622a5c1190b81140e281854a898b140c493444f889e1312223c447175d24a61c28bb08a97152c4944b4d8a9635a227ac4031a1e349a279c4f313d613d46504b3d89e63272557c4f31935100e2018aae89f734ac27d43d58b520f523b9c53913051396272898484fb09f43b9897e8853005421441018306040254cc5f71531290e25b8a4295a71564133815d12ed2b063f885d315812906175835d14812a7e3fd8ad292a3261c29189508013241c00448878aba221a3abc5330ead297e4c18539153d1a5e34b8a5e94e3) (ReplayFast.packedGroup 6 0x1bfc056829e81af035c0794c39936e11e25b0c75f16c12a8e0ae8559095d06ce10881b283a31bfc0e88aa292c3011c19841b3842606ca142c285187121fe43f89609a6f1834448868d16a92d0e4c5871916852b2e5b38aca92c3258449c888c96572cac4c541ed80f207b262ec21914f528666b78487143114f629e8c5c845f01ac14d422b845e08ac14f449b89362252166c0e9059934d60958196937f0bbc4df4d3392da2d1c43140ad80fe02b2698c1a3112d34be2d6829c9a5b179c4154d2b84fa1d7c05f4aef979e2bbc2274d298f5620a45d54d27859220aa5bfc0e316fd3496095848513f9348e108811f0db534860d181a7053d34763fa89888aaf155c4b4898a9a37038c5a54bfb97f6126267bc42d11ad338e4b488a71152338a676caaf19d9089611288968bff25fc2ff8cf681e703cc14f4c9d88de3272518c03b07ce0302516c97f15ee28c21adca2d06b5344666288fa993b1eac5d548b191622b7262dc98519461fbc64e48b18f2e22c2470c8e10bd61abc1ec44039102100a263c51f18b50e5626383949a1f1eec4b688da9a1b1d6c61b4d0792da18344a64d0583861c6427e4ca199422c82660c49909e5316601d8cc08bb3176462c4cff9a2613ea639cc7309f533ee14484bc99f32cf465747119a2a13ea0ffc1ff0e2126ae41e89aa8baf2c843488b1e89ef175c41e881e895712ac27b4cf792fe22042cf808a99e30b745894cef85aa13e2676ccaf19d733145d64c418122226a61fc03b07ce02fa61dc56707ad0de61408378986b0c7c61f47a79a06345a3c1c4130a222b9a207cbc70f06302c61a87a686af103c4db4351970a0d5c1a84c158a4e22c2113c227044a29ea5ecc0210e03023c3804bc383ba071456e4a678a560cd208ac14f02291c0e5d08703174525165a68d73090e36044a28a66974f16bc37643e990de0fa2058c2f10161242600a800d174d152e20b81bd0a9513ce48484f28817102c279490b9212242a2e3c40b1215131e2e384c68957171c25548fb988223ea5e0cc4119d92eb66208cea888f111c5e14385870a2f0a24ccc1509312e565d68bc0962f271c58b4a57968e295a339cb770ce51cc613e8730822b06dc08a4b5997b2261a4cfc1f5133d196e2ac865a95a718345ca47bd82fe2d62080c17f020110a600884288edf06d456945c58ede1712355c7bd0d55128e26784a287ab048c1ea4a41882a29023c7c7fd0f1d110e1648442977f2efc4c14be397c6260a45cc15318751e9645c87a4938334044e04ce583963322671c36717be236a06dcabb01b52b560728ad4975309b4664484d80f221324a5c04501e6036244fcd1719e63402160c2c1113d1c9e03e87269107220c4a54b1982962ea23d3c7a70f4927ce16e83e7182e27cc5fa403f807e25fa24fc49f1af517164418b1881af03bc06b41d3930606ec0e9820a812b080c04a820a87d30fa42e28c48807f00fc1894ce197f622da5e4c35f197d2efe5ee8be2915f2efc5e480dc915b22bc45688b086a30d4437f4cdb99e633f266cc2cb0ac1335e43d899699ab072c14587b68117022c4bf44bd84ca12f2669c5fd0c020a724a6c89112991f963f287d90bd51f9e0da8c00864f0c9c19480d48cd719ac3f34cd185ba1d4a45cc685042e22e2661c83f0e291a2e4b387bb11221a2a375c62108aa1baa5e2c86f0bf22f1217ac2f509f5310e6618c42999f262c1ec8bf2999b1c8c4fe4ccb885a104c5f94cc9935a20ba660c3e7063132fe1ef83d291e30a6c4fa8aaa88032574478876f080132f6028834e981f13341f3803b05ba1b2c2958318947f2a2451f4a0f941e303a65dc6cb053d32d659080f3163d271e23189c708b932ce2938462995b00ec26683e715120c62650cb1f18d703d46354bf3931625a45a04bf18aba15544208941131507fe16581fe8e7732843d2434985260352111c3491305087e5f88bf30e76088c10f87e899532fc45f98223043e14aa653cb4d1ae532962d4862e9943204c45c4c9f991e261465187ef11790886110862e993b32ac6414c9b851615e264ac4cf0bd5090e237824315e903fe07f80fa99270bc45324c91899e306a646c3d919170b5c40a4c139826126224acd7b092a35f2644c03b18ad0d961b284f897572eac5e04a3591b628d446b4c87829e043a55ec33b1579045608a8aaa990b06b453d4c839982310a640c98b12821c74420435186a22e1263fc4f90cd531f619d82d893b32764102449f893e35f263dc66b17a131e60da85cc902719ac45946199026186263bcc99195531d65818c9718e7344c6558cfd18e33304607cc4319cd29a65348c4297b324f45ec444f981e113a637c29f0a560b62636c66b17a22f92533c62114cd31ae07b899498d3147c4ca4c67836a146410a85cc98cb0b745ae8a7b062926be5078c428f5f0c5c4d7831489431ebc3d2449f893e128414f49658c0a2592631c03100552266018889898c3099c4194c5f8aa22c2a4a6c86b0f76218a4a4c94d1292265a62ec29d144b179c5124c5b87d6159245ec8bb1179316641e871498af0f9c1874c5592ce16025a0c98b12822d025c9c9691725314e047829e940317a45004c5185160952627c1b5130508de2d388f5046d313634c88ef16bd050e1ef814298971bd433d86c495cb0f9c5724c458df2168c35f4571971e3112110c2210ae1)))) (q (q (ReplayFast.packedGroup 6 0x21b229fc3f10076251a1d5c9870a2e0eac1cb42c18a7e2812157c2af058100e601c8aea9bdf14cc6f6c98302661f1229ecb370a790496089812489231f0c1a7448f82322aaa245c48f0916124455d4a1b825a11ea18ac2b706291aee50d86ba9847134423f847c95bb0084011898505be14ac16284db13610ea609181210b6d07ce0f981c503ba149c288852315ba0ea44c541418ab215740a04a1187c6284a4cdc97f13361da42ed8a111abd2b5e6118de895871fd45618986952f0ba43dd8753130908160188ad680eb01d404f820491f3070447c4825810e021454b8568903b134c40e89728acb09c42b2475d8eba20926f5c1530c9136de44e8db69bd31a6438989c29bcf1a0c00189b885770aec2418c1a975327d45d44db7927e21b26ccc3d913152a8e1728aa29b2f066408e818498bf0a2c62f4d8f8a66104c5794a7994f20a7a6c1ca5f105527664ec82029a7f35b44e98aa896a309945a84c3f92d20f644fd455f8526013c0cb453f8b52157a24ec215093a14fa2f0c0410535172e2e585e10ad12e8e5ce89e31ab92e8627284db143927565b182bf061d26364c381c503ba15843fa88168b9b14440e085cc88af144422b898a8d1b0a742d8898c888f111c5d0838507122df44ea8ba28caf1a346cb41d585ba34fa06bc65701ad07460ea81d09163261c44088b0978b1fc45e24a05940a25fa536c1bb14d913b62768d8e95af00446cc4a99930604b4103810d13f925362768ad68bef1fc44a643778e322a620d5c1ab06ed0d9e0bf8366850b0a144c144c78bee131a518ca3112fd2f0e61f897e9467180c5b845d98bb2261a201c403130d18760f98bc289fb262c30e84fc90db262c4368a33108118ce319898a92070ba46db400185b60002441c28f1b0508ae481822a829b0bc40a6484d8ee2220a0dcc1b910992d961798b64880324ec20047838f06262a512c7f7144926e64dc8d088ddf260c3a78be6832304d40c886ee9807203c4d147b38a4e25043d9898713ee300a6f2c60707b1378e01e80be8f6b1ed44224de185d60bc44fa82eb13f226b40874ddf91ea1a642f54ddd913a23b26edc33700ae0cb26eac0391ba91c065bd8d6b13061c043d844fb89f6344c68a87ed19be23026ddc75f1b75376615f8a769baf08f41504dd5868225ca6e9c2cb0d05374633e839a9b9f139446f4d499a92262a446c771111937365bb88409b9725fc5048d5896db09f43af825a953325a454c4b2987b20a8c594447d88fa273423c461591ea169c30a437786ee23d45b64dc9813601bc1024149842205225f5c1210a462d9c5f549b99a160ebc4dc4dc78e261b02231c75f164e1af21c5c987057a25421c3c9f5105d03fe1c3838b08c503ee07d80ff01f21c8a5b6c677150105ee1ff804f158905e60bd8179017d231607188c4897310442ac82ef097101ee4c383e300f60e621b3c7bf06ce2db26e2c28b13ea0952683c7f11a0d370e1ff83d29b83154410e8aba9b7f0f8c5f74d9d930a138c0278d9d16e92a5654a829a986322746184dbd8ebe1a5439f4dbb8d2a2d7a5f3cbe7130536e614d8aa5009a065a6dbc2c9065925166d9894480030b1c00049fb8d4627ea63fcd031246148449588cb072a23343108d811ae62b7c59d8cdb1a311d160da82650e8923b64768784908f2e3c5be882918fd210e4218847132d36d63b48c4a9acb359414f40a993061bfc14f86db0152081a6d8c29f057216226d7c97f006e03940604ad79b1e113a06fcad701bd36b668a8b029b570a4c5bf435396f61db201fc7cf007d0d46108821306a20d4c1ac829e9b5326145bd8da7853e14ac16289b09b4b0d145c24da3810e2afa652c399061e021c6524da18eea1df43544d9f84ee1bfc056811b0db536764f4832e9b3725fc1f884d29b332a945994d97853a294c4ba4d9585d21eec3154d938bb6220440f439f857a0e7a6c8c72315630a7c37f8ab0879701ac1e54099987e02645184d8f88de23745cb8bab177d363634a8a2e8e2f1c5c2b44d8b91de23624f0c3ff13c113de44084f69b0f31844c1434981220d226c2cb0d01d61e8a347c97f11021a3a535c34d11290fb61f68a6a9b07024c31f80d49afb260c14d874f0262082a345c87510061a2a1c6c4cb071935ee2a4854f13292dbe1af8b6e9af30a2c4fa89a09aef1fd44c44d6d84ce06d453f4a6395ee25fc58680eb081d25166b78944897f12fc53144b98972298a6b5c019003600743d84d69953a31822a2c2ef0a89359e5bd829e9acb1c8c162847c9abf25fc44085a70c59357608f848508b9354e4c5893d1aa5356e09181210d81356669180ac8a8b137c20884b71545131e3bd897884f712d42a2827b098d2b360908acc9aaf047c0f14d558a4e348a69ec5a70d7d34ae69e8d2a9aa721cc4204bb78fe22eda081c0fd08ba040c054819697172e2c22d40fd821603f40cb4d51812e14fa6a7c331027a0cb26a6c8411092070c52f4d4b8a6a080a6a4c5c31081351e4bf8277187d3516296820a9a870b1c2c248fd8c462462441c8fd1105350619f87ce9a7f0f9c2b38b12844f0cec1a082269a7b01e414d4d3b858a0cec19c487f8dfe0d2c5c2476192ae065a115c76110fd089e115822686130c2418587d2959709f45654d399282190a088c11114430b1414f45819a26288450c40f393161c644b58580815b) (q (ReplayFast.packedGroup 6 0x34e07e8389070a002c12180fd130a042406989f31316049c6948389070a04f44858bd5142d090e5e38bd311fe285c48541d593062f7410b8c30824f0b542378b0d06ee2bda069c985021203f41c483850486099c4c18bdd08e20a2c0da821712162ffc5f48bd317aa2f1c69481d513161c642378af70eb60b5458689851be630b431f86410f7a0b744c5871908de2bdc16a8b0d1c12034c65789890ee6268c093473d81c6020406441d58aaa1edc0ea81591be5186e15c87ce821303f41c48385180e11c42e340fd930a0b7408488dd070a002c07e8df317aa23fc50b890a88e32f744c1800b042e240209ec00b17aa23fa07ec983021223741c2800b0c3611c45be814b04da261409e80fd00762b4c36083ff0b2a258230dcbc717a623fc50b890a8b2b13346cb40fd96fa0f9c0a5898504da00ec148804f07fe381c2a4854f066a1ae407e44719316260c4be8b7c827b042446e838500162df460385c7130623fc5ea8df3029633ea084c109130a385c5be826d19aa260a084c699027a1cf44c589671c12261470b846f15ee0b545868b7d04da04245c98aa9130504265e387f91c56131c5b0861b03861c844c18bdd0b2a2d1c453821707fe2e84480890b17fe2fa45e98447171e013c0698133066a14e42af8527021104f64c282d51c0e27cc1ff8e1708de2bdc5868b7d1c822f1c3fc8e4304a2093c4c18bdd042e24044858bff17d22f4c2238b8f16ea04cc0698d6b058a2f9c04784e3009e0ffc0cf813d08e21d82721caa9130539064c583771c57260c14584e89c2f2df4121814b171e111c0058e2b16fa053c34d82d508de2bdc586877b0ebe094c1f381d51626381c297898b186e25b44c387210e3e385a715cc070b8e260c10b8bdd12011cf62378af705aa2c342d887c30e79090e1708e2b071223745be8153048538ae00682e11c8208144858e2b1be62f5450b4e419c56002c170800d11fe2f5472082051be53906008800d071223745be89ad048538ae1c28447071238ac5c74e3f8822383271ece31053d18ce29385110c65238e5a388e29c771fd44c444a989ca12a42f54e3986c21c9a1a4c3ff069138de2d38b1697930b745e444e781ba260a06fc0d9080e037a14bc297080a139a71acbdf13f50d2602783488fd30ba46df89848f0f2bf465a87e90f31043608686da83931d943c3407780ee02341b081c91135129e29b84a69717008400c82670dfe01fc0da880695832ddc56046c185162dfa232cb8b023e1b0408684649c6700f401d86bc89fb13f44c54e31823e1bfc0f748b393160f644594c43836a260a5ccc08517310d1e4c28347066d015e02b806101b9191e2a886468843004c006852f084122ee6218ca3117538be1f38b129c5b101427084a68717261c1f8838a9c5705345be4e29930e1fd44924a93858e2a72360c527127e30bc0f1467592fe01e46a3407d930e01f433a46bb8d761b020bbc97f010a0fc41338a92821305dc0844e2784ee1ce2045c97f0c06022a712c9f5021e0a6a5b0c71f0ef62d82711c27d0eb2096a710c4ab0ab60e5270fc2bd096e10445c585890a56055a620c2ef0ea5153614584db080a14dc2a6419993ea310208dc98b0fea2d0a07ec4e30a56089c08d8199025603f444b4e1d91de0e6a27ec42309f9386e65189850fde244a639cc9718e51cae4c185330e5538661a38da483db089c0f64e17978a262201ac0e5006a03226bccdeb1af1385615f8706827b067c09e83309a971dcc6a54a2b851628ac0a9825c94570a2c12e814f135a14bc5154e1385360a9c03c83d90b562b32703c3e705ba2fd22c8c14b0b212e464c283ff1c0d228e39088a28d73038c5c846b78d721adc46c4e118a4e20626f9cb8f1052382a6b3ca17182531563b98a031acd13c63b984f1109522ce62a898a901f2a746f944d9954a2eba268c4d109b226522e5c80f0b9515c62b888b29c1f0e0c1c081e49ba7374c4dc4dfb9bf63422706c2c5090611f2657c8031311034e4c18133052606d45018b7b0406034c4b0490d921a328c65744f988de13e2111c223089d2bee3f88afa9c172e5c5d54e0985aa11bc58685f915ed1ef63e187bc97f32fe429c481d8a46348a09fc41702250306060813f103937f632d89829aff0a0414689949ae706d4133825a850f0a1c06d4d71977a1bfa334c9870fe219a269ec2df1be530ce37c85be98632fa45ff4b0391ea34f23c0c7790f02265a476c7bb11d929be33b85b6908725a46184619978e085c250431186221bfa1ccc527185e0e62289c8ef0c250676023819d032d11566518b3d195e24345378623175a340449185211256345c59d8adf1ae6360431085130956186422a8d7f1ae2358c5818d131bfa33f21d2cd091a160e9461988429407280c4c14e07930a0b1c5ba4e058ebe30b2696c969131530b63518c36900b201469644fd931614cc27e44a5885a12946164961930a14ac271896114f1380e29582c5066538065ef88d889cf139c253431586760c526ffcbdf1bb937f664b8dfc916f19fc36346858d0a085c45b4db79b6e262a6fecc5b19cd37ee4218d0a9bf30cec1a08a26887710ec22081e483d7047c0f54df78d462d826fac93512a62c8a6f9c4b714c137c61ea830e824f0f645d241138226049a523c4b7148d2bae26784b711bd267645483d90b762672502c5270a1e) (ReplayFast.packedGroup 6 0x26bc1ff8cab108e339c5e48db317292f0614f8bbf858a31ba5d6cd0913720dc4541c21115052e566b78c7e90ef21dc4f6cca319550cbe19989ed065d2e465ef8c3e96d70ffc56a4b618dfe2f9c0498d828c8b024402785510c892cf6102829a8c370cec30d4b0f86760ae41894add80960382561c16300592ad612081e2955f0b14236846b161d00564c28017002a27e45c84a9f84261c8c6b84a798a3231a2536c4111835275e15c87ae88df11bc5d58b9513ae13e212ac29104a907860ef81e1017d25de552826712ed1a4e3498db0948f00dc02b830c945714ac508c03712e527ce01b8d5893d7021450849d38cd62924227897b842e24024a8c3e312a116461c482d516fa2bd413b859092c72eac0d081dc9117222c433c86710c517ee2fd862e90ff052c67d44258a462daa021c425058e010a395c4db08f9073e0e7872a869b21fc1a686fe90ff369443f49158f8a285a486c4f9102524065ed88128cbf26545c2865e91f70ae463e48dd88c2278c22e48c593062f7410b8be517f507760ee8bab172a275c677488d848637ca3fccb7d10523272087c7f9021d141e3db87c511fe285c28342f784860bda43bccc71759211e6638bc0904b331c47d480d998a2f02402cb3d1219200659e8cb08fd32abc486449997fa1262227cbfd089d111e2238bd28faf111c5ea400b888e002a1c2c38517a51f161c28bd48f6f0e1400547ab922a2f42237c46f0f550b5623788dc83bb0b543d5414183ba0502342c2df1c3d13b6276868482ff05fc412475594f22612399c96b1a6d1a7634e8b608e5326b47124199801a0662346c6090d191c9634a87750eaa1d422e5c7bb0fd1107616e8e2e822710740b08112891f181c2e54399927a0e620dbc1b7091d1726462897e8a272274289449d8a321272170c8031585081617082048ab7104c53644a985d212a2238c7f70b9111964f5898a86cf23cc4b1887711190c0e4c48891100906060c083668357060c0d542fb9122200443141718e2622da0a0c7130cf61b1a09ec52713fd049e0448bb4821f23fc23240fd8b822e4a079c0d3191e03cc21687c5147222744c2890107ce05045f7880b01fa1c64129824704a2093c09388dd070a260c5ee8471027a2614631871907ce2fbc40583ff0076043c3f58987128227fc57981710d82131c2694171930a0ffc60782b90ed904f65be813d1a52156a09ecd6b130a0ffc02784e3033e0cd46f6830305f627fc2338cb281fb260c48080f301fa034c64787d7130a0f9c480814117de202c0798d6b0f8a155447a8a39085a05fc2d087bf11c21394706813d007609b440681210e5104f62728171027a06d44c28e0d1ad6315209ecb230e661c9207ec3d9054e03f416a846f161a2bdc2f6898881fb301c46e838501fa35ac1f3803b04da133440681210d7205b434f8d9081fb2df4694813d0816304c07e88471722099c552880c8e531ae40b68d908e4b1cdc2db41718e521c942db414181e61f5c0698c8f1ad61f142aa889d130a23d445388a914721a642168593078e13940a089831c1a32bc3db88b9099a09b401d800107ce0a2c65789f504ba28ac0b889ad130e1ecc4ed80890aee0afc60747b7836a0e2c62a894116461ca45bb87250b4216da0a0c4e50e322b4c3db8adb161a13344bd86e70281240616e89848faf15643e24141971e111c16a88dd1be604f40a047c58f8a381c4c247c58c82034c64780f30f8a10b434a871912d622a445388f515b625ec3738d0f02ba0b9452347c581e610b40698c8f0f8a1f5c0aa8d868faf28e445488a70f7626146ef84cd09ca1edc32047c5971e111c5be83891be604f43208ad3161a0b540a047b78e322b4c56d897b07fe0a3c4c18d1b15aa32bc706829f0e46363c57987c70ee621120a0c84701fa13cc5df849881e703cc0a086419ada260a0a0c14115a62c3416a88dd070a034c647841913062f74238864102aa05746f9855a8c8303cc630455b908e2f5450b8be3198103ce0698c8f02821064079855b100626222adc55313a6156c6158aa913050506079893f01a6323c1f38699130a27cc70382dd17de05042ae880b0f722fa2283cc13081511966b3840a88331a6440742bb93060d741b0852f115627d409887c481e7034c64782670c821a5438c87b712d6203c25b841904a2154c079898707160fc40428523057a202c55a84f10822280c23282ba8833034c64786410d2a1edc4078ad3130a0b7c480898512d61c646bb8b41153e16ac20c81c10ee6141c5c187d700d6260c0558add18bd24064c3852313061b0470f42bb85761cb2407c8f50f791f5e16f880e8f6f24043ac87190d2a09442ab8559102227ec40a8985182e1f5c3ec87bf09ca202c3db8d6b09e22dcc6d449019c0e2612320c6411552260a320c0d3191e1a6c320869b01a6323c4808d3f130519063208d3f1305190647a89850f7a27cc1f382dd17de1904703855d1016133409088d90cf21ecc5f4464191ba0e146038b7d1a5204f4205864118252fa63df8dcc920311bc57b87690b4e0b5458685f511ea26143db87bd92ce1eec46c47b793e6381c1f382dd0aba2fbc46c867910161f445bb85ab080621044ad87370d791a7e216889d0d3d19065ea8a168c7f260c5ee821712010126018815b05ce0122121c2d511b904264c3852f071503f65ea8bd10fc1))) (q (q (ReplayFast.packedGroup 6 0x332c2b584e302660b741f38891176e2bec2a688e911b609fc35f803d09a609044b9827104c614dc2968a7a8ad72a8c2998cc48abf070c38c898b0a660a2404a454d90ca18344b6896f0eee1dfc2b5894909fe1d5c4ac8e0889ff262c4a9811a80932614024829102f50e7e58e839e8093019c0248983130a2dac55144df899a1a4a024c9830a2205dc0e5853300ce26243f88ccb0aaa01243e48159036d04be4ab8d35053d019e27f817715a6019a06fc5b50f69019e14884ff0e3205dc4c489830266019c2168413174a32fc102898480cf260c1488987025e0af41f884ff0e3205dc4c4880312d626145bf80df09c6383400d806681bf331439187570f8e13042648b7f09c6013c66287230ee614b429b80df08f90fd61488b7f16d628ec520829f13ea2a9409f8a3c834f339c4958cfd119633fc69e40678c8a019a097c985025e137c0bb898909fe1044401898713060a24099815d07ea15342af8d7515aa069c31b840707f6024c4db8d269aeb2dfc706804f198a1c8c14f87730a5a11f40d280df8592037a68cccf311fd30e648d87a7098a36ca2c5c92b1ae911264658d18880b11241ca432592361e9c68942f7923a230426287111a0504be27f871902ee25ac35188f5101e343c33c88a915b61b9c4b74067809e138c1a08037151a0394033830d0b16187c0d384c9025e10141fd8325187106860ee81a105ed13fe4c58555130e262c20981c109fd34064a18d008957358c4968c031446232c2554d15981a34526e4c9df1b6527064e088cc91ff247467e852111fe36ce4958b3b1aeb232c69ecc0d1a330e5468acd810891344e2908b3b1a0724ac6068d0191963604255c4ab089318844664363889234541b14b4d9a260d8a27acd1309e924b65a6892c99832d346ba4adf95be24b2601cadf1ae92f8e6818d18923b340448e48ff9a0234623dbc7b711fd002e00588fe919736cc46548d19b662342466cdb311992d660438568955f2abc4c14a3f803638c20fac00d147d060e0098a0c828307d40a0417f830605fa036c06d130516560a585948fef1fdc4c34ac38bfa300a544cb59130d0d3670c834c93b30b745f147b3882234f22a3c93f0f650fd62a383f485e70bcc561497793b2260a24dc4c30935073e0e78982891f1c7424741b7882e06da102c00d040921762ae885c8f5733044c246a788de1eaa0bbca8912ee262c4b4871913121d640bb87f5168228942e088a70d4d090623d8ded0e4609042694177951225dc4c58377130e05dc70a4d279a4e11ea6d5cdc901912dbe4c3842d115628141b0807a9513260c4bb898516d636ac551897713161c644b4898507fe187c4c1834902660a4c4c383e314822a945444aa3931626243fa8aa295130b746688049167a2f8c1288b6f024a154251dc36114750b0e54482c296df10b465f88ab16de28ea09ec47b027a2372551c98b12d2262408d8ccb0ee6331226ec41109ba2a8a70ac54b021125de2aa8e1506d20dac4bb89829c2b156c4c14cc589c633125d5c0891c290bde17b8baa9c130a3c04a4d4b8c46246a618c4cd186101b6048806d0a75349e3b98d2708f90eae2958a7b01020eaa046c08d17cd32fe20a88ab13ea352a25ac2dd197d0bae17582f11479022e4bf886f01150fd625a851d07ea1592551c4b7154518fe005863e98bb2bdc6c249ed98ba14aa423c9ed108d30fe5908663163d143e171850e973b14445ce8db08a1f00ec26682b318ad11362aa850e888311042264181830230fa2f0c9f90bc1373664c8c5a9b4b14445d14b9d8a222e722cac26d007616526cbcbd5117936364bf803b07ce04740604d87804600841aa4d838032006c1aa4d7782761612694c98b0e3234a24f4c4d30a5514fe01d83f1057a14fc4f48c2081bf2aec06f47f78ba61fdc38a4761812a1d826b8c96d1789359e04981009a77159c2ad450f8826143a69cc9410fea207a10dc21b054934de3358c54972f023c07048bb9176339a4b1cb9712c534a64b48db69a2f145c22c4d0b8e32262a62fcbdd18be260a684c2dd0682284267acc7b118928f61a4829a86b7261c44082bf06b6292a287c35f0a1e28f2676cc83108d30ae4c387f51855335635188f512d2236a17dc7bb05f5331e1b08728998b34946b240d781ae0362660ccf918d10eb668483ad1a1532ce64b88768b0333f42c04c5f98f6317a658cc7b0cd532be3d688ba90ef200443b4c9d8fde33b263fc9830dfe297a5ecc98300322f62637c4b7099e1a8c46c47fd8a460e7a3cac7fd127a1e5246bc4e509b6235a05ec0b9017a201a536c72314d91cee4c18bdd042e1cea634c7ef19d52bbe10b8aee98bf2f9462ac217149116962d28a5098a71fc43214b879306023c5c34c31857a0c62616c4db1c7d248e64c8ca314d232ac67388471a06248c2628d171a321fb467a8cfc97772e745dd4c2b9a72261a55ac523010a207408f82111569235e35688d6981f23d46224b87970e2c2a4a8c951130d30263ac8d8c97ff21ec40c4bfd90521e92383c3ed07be1c1a5f4cc990f59257e4af898a893706bc24d4be389c6013c1ff8d3a85870a6c29782c297b7260c6298be696b322045ac4bd58fde26125e9c9ed10492f4614f852b14212f262428bc894230f9c5084bc9825a11d2173c2bd05ce3022359c29b115604643594b95991e325c68f89851946) (ReplayFast.packedGroup 6 0x2f8c2c583df0a4635ac5d68cf0830326144bf8bc713122bd42468bcf05aa0e1450b88c50f6e13cc40280d7090e1d7c34c8d610fda060447a85a70d1e328c6b78cf907fe28f4679891903e2180c20c87bb1a1e19344c041f19b12347c68989df0f56337416e862a830326243f68bc7130a2bd42468bcf05aa0e1450b88c50f6e13cc4028d89191e325c4008a3d135e211c4c181b51ad61734391818119ba148c15e83df19e20dcc1c18a831781060667387a70b1633cc67e40d794b225fc3af8bc715ea12345e782d5070a285c46287b709e620144c189891b1226143f681f10c06328c67c8a3d14ae0ffc0da826505162a8c20c85a70f76163c570868f1bbe0604216808709ca014439c8e0d01ad2a8e64789af12b6325c4238cdd19ce1e9c2c58cf319f907c64c487ed090e2f1c57a848d179e0b541c28a17118a1edc2798805130636246b089851a3e328c6b78cf9147a07c466e8c691236344c67989de94b3256c4c34a5792d21a7426387211ae117364c1828b036a007c0108a03139a2f6a0f8c265036a295a08ac265036a04842888413022a17342998af105e2054c5a8802d03e2333252bc12117d6383c1c883d092b7148c4ad48e78d5a239c4828d0e947b1fbc6884a258c46344466e8d871b06301250fc77b12d237dc390869d0bea2e424f6c5f50f1e0a72386cc4d0e1a0a824bdc265199112665fd897b09310c961928557187124365be8829121925ae301896b12f127466e68ce686f3260c0da8378938b12dc4c18411153e14ea4e1c89d12ad26560b081b6925b358c49641158826045469d458b9ac2162a2a6cd61090e2b7c6b78c0d1b0233cc2a6497d99ce303467e8b050f3d22c62b088b0895735844c48cf30fda24644ef8cfd0a422cec58284aa8f3f3584243879e92b332d461f8dd2925b3304224c92d0891255e477869911bd252668f8cdf19e6247467e852117c62cec56f88cb072a23343108d811806358c1208dac85ef358466f8d6f05ed23e61af855a80fb261c1b0807c91a3347c68942f799e60bda2c5c91b098a33fc0d3451799e6247467e8be31a25123616a8df2887335bc246858a82771f5c50b40498092260c09d814b19f505ee148817a87eb17b42fa83d8834f35bc6b084871a0505de4d781a6827705dc468813b085a10e44c58985130626243fa8465026610444fb84e312822fe423a82c9166e32041fa886d058a070c4c182891a1231fa1fac78f07e910e64c284e313060a2425389890266261c1f1813b13ee105420b841111a210b40bb898b040a0b7459e82bd0a5e0a9c03b8b6f00f61c6c21884390a3a145c23d8abd062e23dc5e844a787fa153c25348f794f627b469848d18092260c144855d1ae5055e1a0815690cb22746c5479f9ac6360450c88d10f3e2334710485d9b1234023e3c7691605086e10d898a8277012409d8983051213a22b5c60115f500264aa800888f723d45ef878487eb2f7c4e24305847e2b5a10dc96710061192033cceb00cd04ee0bb815b1312262c1fa894108f6261427187f513060c140998967166e04ec4e8815902be0f9c16e8d091bda14dc5fc852d0eae229c38e8777112215ac3e383c1078e000455289db0e461d5466c821a8f8f05dc4c587f512ce2cdc4c18049132617c41388a7b12e600f452b447b930604ec4e883e7130a0b7468484e31c1a00546e186ff00da2a9210dc47908f60b2410d47b5913a36dc5a48d8a8dc7339c5ea8c8287eb05640ad8108827723d40af813b02ba05dc4c58967101e22a433c815b02b226241fa89830cae1dda1fac9850276261c1fa89828d270b1c23c465794a617da1fac8f502be1eec0ae81771316259c2f584e51c1a203c45486790dd20fd2033c91900cd0fd60ad815f14820fd455282a70cad191667e87a719fe131468146379196277c1ca8b3b1a29101646584048b0b23341ca43cd982633e209dc13b130a1ee40bb898b0f7e2ddc174898902b627441e689410fea2c8c4c1877309c60c1409985850406269423d82c709022a941538bdf07b22cdc5f88a8b17960f2c1fe89e4879b26143dc817713161efc5bb82e902b605640af815d130e14bc1f1885d15a22a941538bdf07b215ec3718814860b262c0e189f51a862c8a10dc773106904ee1f38177131623d4024815f02ba17ac272898902b627440ac82670c8a25043fa8983079a153c2a4855d14b21a4c4c287770c6e0ef409d817713160a9c03483d90326124c19a8305017d04ee552813b066e11f41968ddb067a03ec4db87230312086a31bc8f502be05dc4c58001154a0a9c1ec85a10c6d1dfe0738a7a8eef261400a8a3c8d270b744c243cd931617c40e18a1f13ea2c8c6bb83cc8c8b056c0ac81088c6f1b5c4e1450b8a161592306ca75160e2b222cacd890c41160610e89ec8ad72d1c5298d2e8abf20ec4cb454d8b021baa2a2cc7d07570e841d3899484ff261c15e83f1075509066cb88c082ef23e4024c0490a8a2612033c5211b91012603381771312012468382410a1e00ec266898307ce28944b687f104da25f42ca8b37199e2f1415180c1079223da120c06702ee26240248d07130a34244c187f1199604cc2b5855f130a138c033817713121fc466580491a0e34244c18a25051209043e18ccf12b237ba120c6a30eb205dc4b680490c1a260c1448067130a26246838d090fe2)) (q (ReplayFast.packedGroup 6 0x10b4272854d930e148c5d18d6b057a02743aa45178ab2035a1c9c5231aba0e4c54144ab808a015c19840d7930a035c11b8983148238e454e87b288ab20a43358ce117ba204a204c3ff0c550ce6541852a860f03bc4a5829e846f08dc0c08982846f261406b82370f6605840b18d3b13050bee4c382cb1746158460a423799ba2f1c57a848d179e0b541c28a17118a1edc2798983042e2f745f2898501ae115425c817319c22014311898712fe1fbc3d989891472229c45488d30fda1fd46798919067217cc24983d90bce17444518c0718160c1c44082fb046d0c1e6b784871ac2261c3f68cdd193221dc4ef84c51256323c18387ad1a3e320c59d897c86730bbc4c184db07fe0a2c1158409008a0d040488a93067108ae4c1828b096e06d42e689c5045629b2183c9870fda35bc2438cdd1ac2323c3f78cb314ae277c6038ca3135e131460588bd19ce24ac46188c119fe13d4606879e846f261406b841111ea260c4c4897f09721a6425b85a7036a261c3fa828b18822db418383a9046e303c49488b088ab260c4c280d7185a25fc25c81b505162db422a85a711ea0ea44c181b505162db434c8b031ad61bf42e68d9088ab260c4c280d719e6261c4c487ed19ba2f1c57a848d179e0b541c28a17118a1edc279821717ba2f9425c817319c220143118919051606d43fa8c2d1ade10442438d61191e32cc64b89df098a24ac1dc8c071816316c6738cfd19fe30343cf84f5193e23021dcc9830e0235ac3b989cd0c662e8c5ed430d800a3642077c0ef16950bde2eb87a2845702441598a9c83e31fd44c441bb83ce201c13e83a8834f09a453d40d79306035c0c0c597131505d634c87670dee2c0a08ac4a30ea9035e5e38af5091a2f3c5ee8be51306085c06b8ce1022a05cc1328833029e054c69d411595ea2f1c5ee8983042e12345e78be501ae33840b981b5130a06044c18bc715ea12345e78bdd17ca085c06b8a49036a301c6708989130a2e3c4bf8175022a1a2c3dd8b0d0ae232d441484190b1e377c409842d010e139427c8e0d16fa099460c4175978e2bd42468bcf17ba2f944c1821701ae292460389690d5a33845c7897f034e20a43af88f50b4e287c409868f07522c3427c857116fa2c8458f8afd196a0994330883302ea05b46c880050e261e6436386710d3e11ea0d3cd1f13121fb45e38af5091a2f3c4c282d5070a285c3db88c509e636246b08c8f0fde0b743f48c3d0ea627bc66e862319e6246429081a71676277c6758ca317c106064c38523121229044bd4173971e243208ac97f178e2bd42468bcf17ba2f944c1821701ae29246038989130a33845c7882914ae204c58684f90ae22df457e8cb502420994266883302da05cc6c88b0f05720cec1dc830c81af260c4c280d7037604544b3818108321eec21689111242377c1ff87571406156c27283c51c1a0d4a0c0c98301ae060447c8986830325fc4c28d8913122f1c57a848d179e0b541c28a17118a1edc27980d7022a07c46038983090e323c64b8801135e211c3f68805147a20a46b08b8f030223e439d8cf319ba327c49189df19ce230c4608cff09ea2b7c6b18cc11446286437541f19306156c3af851108262e8c4c181bb0a66280c29582dd03e20edc6b584cf12e62a842d483a8822b035c4c184ab130a2f1c57a848d179e0b541c28a17118a1edc2798805194633e451e8d1f1306035c41489891b1235845c787ed11f233cc66e891918d214844ef8b3b0a2e035c68f82f713121fb44c18cf311f233746518985178e2bd42468bcf05aa0e1450b88c519f231a44ef8b3b1ac21edc2798805147a246429087f511ea1a644148bdd1b122e3c4bf875f0456287c58681150a9a2df430a8c0f1606339c45886fb14d22444499861908aa184a28bcc0703021cec5348ce70a9912ae47c898688ab241c2eb42f79306035c17b8bc715ea12345e782d5070a285c4628c8f01ae260c47c8cdd19e6121c4c487ed0f6e13cc68f8d891ac235bc22a42f791f2261a0f8c9830a66104c0dd8a031ad62e7206bc69910522f1c57a848d179e0b541c28a17118a1edc2798805130626246c48985171e25fc06b8c07036a07c447a85a7194633e451e82f7083221d43dd8ddf0fce0a2c0c08b6d0e76303c11b864d193229a434186ab19e6211c4ef858b07b233f42fe8ce70c5e174466f42f7930a2f1c57a848d179e0b541c28a17118a1edc2798805194633e451e80d7180e20a44c18d891ac22e3c68f81810e763264534884705ee26142558ce719ba0b741ef87528957121c68f8d8909550bde66f8ce7090e35bc28b41f181ae301c4148bc715ea12345e782d5070a285c46287b709e620144c28b8f191e1fbc64b8801147a07c44c38cdf1966256c5be84f90e761eb46418ce705ed1ce648d8b050a4224b217bc48719be362464f88c317c60bda0f8c985178e2bd42468bcf05aa0e1450b88c50f6e13cc4028c8f192e200451e80d713121fb44c287ef191e301c41489831b122f1c5c781810e761eb46418847193e33a43d38cf319fa162a0c0caf509f21f9c5be40d78d3226144bf89690ebe035c0c0898703e223d42d38b030cf20ffc6ca8ddf13f619343688aad0d4225e20f8c989178e2bd42468bcf05aa0e1450b88c50302337c6478cb30f6e13cc4028623130e260c4c281b51b1233cc4d78ce719fa) (ReplayFast.packedGroup 6 0x1fb43f78c8f05aa2f1c23a8385091a285c4858c0718261fa46518be11a2235ac6b78bcf13062f742e6821717ca1c8c52489af101a246c1c88c9f181605cc09084cd19361a7c0b68ab08723121c6b08ce90f4e131449588cb072a23343108d81181a33fc6798cfc813b35ac1ff82dd090e35845e3898719be0af44ad852307be2df46ae807d19de274c5ca83c7013a1ec42958aa1066a046402582c28673260c0da83ff05ba0af429183df096a0e8c18b83830b9a0ce2186c39f1a3e26140dd87ef191e2bd416a8bc708ea0e142468a171216301c60987e919462f84688832d01ae15741c887ed0aaa121c6c48bcf1ac2260c5ee821717ca33cc24d8a4919ba26bc6758ce706190e7e06b83c7077626140dd87ef191e2bd416a8bc708ea0e142468a171216301c60987e919462f846888d6b065a15741c887ed0aaa15242a78d89161a2f3c5c78d6110521a6402b8cdd19d6246c1cf898503761fbc57a82d5178e0e142468a17180e304c6478ca317c20cb406b855d0aaa0b741c883bb078e1a6402b8cdd19d620a423a890b0fd234446b587ed0a92153c6c48b0d179e2e3c6b084cd0982128c5be8cef0942274c4c18bdd0b9a327c5348923042e06d46d48ce9118614b43d38cff19e632845a68944873f260c5ee85cd042e2f9467987231492277c4d784c519ce33f467f894509ea230464f873b18161e8c0b98b21163e319c64d80f501ee31ac3f9816d14f6225202bc2dd057a148c1cf8523057a35ac1ff82dd0946260c2e681b51c721d5402b8d5c873f2af42078083073d103e6b5872316b61ec21c8caf505aa2f1c1c2848d142e304c66f81bb191e2f3c4c3895b10522c345c78b7d19de274c659847512161fa431180d70aaa26142438d891ac225fc65189af19ce0e446b5898707be148c15e83ff05ba0f1c04e8723081e261c34c82bd07be01f41ff82dd094615344c181b500ad103e22c8abd023e1db21c8cd1f129233cc2078cfd12b20e4228bca9b066912866778bc70e75126e3f782d5178e0e142468a171826323c6518be11306085c5e78bdd17ca29244d7880d08ea242c3f48d11090e35844ad81731816327c67487a716761ce46798cfc88eb0e143db4473896e0b7c15c833b062d0cb62ac80d680af0ffc20b88ab13f2012c02b8aaf0659015e02b8762861b33f44ef830c880b358416a8385091a285c609810f179e2f9452488050c46328c3d5891d0a42277c59d8c0d1286288c202421388ea27dc23941bb81ae25fc4c28517042612844c18d89178e2bd42468bcf05aa0e1450b8a1f180e35bc0878c131c36157c0dd898904ca04846038ca30aaa06d410b897f094215742438d610d161fb468f8bdd17ca292467c8a251936126c66e87ab1236148449588cb072a23343108d81181a2cec67989de83772df44c4898515ea0b545e38385091a25fc28b80d70426128450f8c07021e285c6098e1b179e260c4148b8f09f234dc6518cf9147a157c2ae88f51ade169c2a785490aaa06d46c484871ac21a2c3f68d1f0e76326453488471872339c66e81ba8abf261c4ad898901ae145c6518af505aa2f1c1c2848d142e25fc10984a1143e301c6098cdf179e260c4148b8f16fa13e469b87ab021e386c311855d1ade15546c484871ac21a2c68f8d1919ce1cec53444a18aaa262a24dc523148224244d644898d621ab464d43918f4e0c3667f87388427035c10985551315084e4c489850b16260c1098c67042e145c1ff80d70a9e15242aa855d1ade328c5868d89090e35845e38af5091a2f3c16a8385142e1edc3f6830d036a0ffc34c88f504ca04841e484190b2610b42728e0d0956173460c8d91010e05b42c78c9a861b347c1868cdd19e62f744628be509e6386c31189190a4224ac4658395119a18846c08c0d1676277c3d58ce10ae22bf465a8ca109aa0b7419f849b0ea90d462448d90861b06d41ff8265024238e45f58e0f1bc20e441e9421381ae157c4c4897f130a035c28b858b1306084c0f8828b036a0ffc34c88f502ea0f2420c8593131210b42728905120e12ac70686ff0b9a2c6c391829f012611f408f812d0e0a225c37e8d2705921dcc581888906a220b2109cd1f042e2bd416a8bc7070a123450b87b710522f3c5c78b7d09f219ac24c84f31c36084c66e86230aaa1a642ae8d6f194623d42d38b0d1b12121c6b087ed17ba05cc6708cf918d230e46738a690e7612846038afd196a1d7c30a8b0307521e6437e830c8abf15544c543518ee2157a109c0d712fe145c2c5854f0a9223d42d389850b2e260c0da81bb8a460ffc6b582bd096a0e0c1b981bb04260d4437f87230be70b1416c45d191960e5467989c08b2f0ffc34c88f5079210642c9842d09ca260c0da84ab1c1a0e4c2e6829e8b17261c291858b1212035c4c28a410a92153c1ff898318f21ca46f085968b17035c2e88cdf15ea0b545e38385091a285c3db8829179e2e3c5be84f90cd6126427980d70a2e386c311898711ea25fc2d38d89090e35844c2855d0aaa29042a4854f07fe162c4c181b5131238e42f98c070ebe091c12983a9036e26ec4fc8597053517ce68f8d6f15ea13e466f8ca3161a2f1c4bf8d3719f231a468c8ce714d2103c5908b1f12b203dc07a891b0a4210e459d8cf313bd17462aa898a8b2f0d3402583348b170ffc47a869907920eec1e384190b26))))) (q (q (q (ReplayFast.packedGroup 6 0x3b64c2804e809b015c03e898501ae013416d82c9058a0b74180833309c6152c1e783db07ca013c148833505fa0bfc17c8b3518360884391846701c20a5c07689b686671fd44488983026606d414482ea8603006400d896085d72d844c142db80ae3672130c52f096904ae08f88f6809b261427187f505ba25fc4f0817b0c3e013c6b5801505222dd404987550e460cd416482cb0256047c5d1833f067a146428f8c431a4a1dcc580866d08ae15842d18663009a153c6bd82271a6101364bf8b6d0c621d3442b83cb0c2d01064c2854b05ba138c2888413038215545d180410aaa26142a5804d1a76260a020c98304c234ec020839084c3260c09982890a66025206bc07d0fda261402b8af505aa2f1c1c28a170fde328c4b48c07021e304c48980d7130a25a44b3855d05ba1fbc2438ca31ac2013c1ff8cd1148a102419a8cf31b1233741808623191e24645f08ceb13be35bc1c940d7930a015c2ae80d6834f09840d3406f80de2f9a046c983011a0a7a0d4c9850a96138c0bd804f07fe0a440978d4f05d6260a041c47f098206a203ec057130a138c04180470682025c4c382bd07be01f455280a38a96178204bc985058e0b6c1994083930e0af4291805707be01f41cf8083072e028c04b8983051206d429d439f930a0b7415e852309c61c8c4c18289026606d41cf88ab009a0e4408f870508b214dc296846b099223dc197439f930a0b7415e852309c62e8c550829f0722046402682c2872715744b388d087232614701829e86cf008c37e8ab0867312dc536432d9b4e2612192c985009e36745628a20861b24e41b3404182b6010202cc05912e50bee123840884ab0ffc25a4221930a0ffc61e83cb15fe067a06bc96912ce070416e825517ee30f202bc0d700ae15544c541bb8e0e375204ec7ed1ade045202bc989130a06ec3f78c8f15ea0b545e38475070a123450b890b1946244c5e788c517c234445ee8be51306085c24380571a3e027406b85591b1215542ae8d610fda35bc08a89af19c205cc4ad8cdd19d6246c290892b11960e5446686211b02303459d8cf313bd045668f87ef101a246c290892b0ba103de2d4897280af26246b7848701ae02742ac8d890aaa15744c281bb191e2bd416a8bc708ea0e142468a1712161fbc651891312fe015c5e78d6114ae1fb44c18bdd118a301c10b8be517c2292468889af101a246c07b895b19ba339c3d384c51256232c1ca88cd0c4236046068cff19e633f207bc7ef191e0b545e38475070a123450b890b1946244c5e788c517c234445ee8be51306085c52489af101a246c2438d6102e6302c64f8ce90f4e131449588cb072a23343108d81181a33fc6798cfc813b035c2ac8d890aaa15740dd8c8f15ea0b545e38475070a123450b890b130a1fbc6518913179e2e3c6b0898719be188c04e8d1f19e6121c4ad8b7d105213e4335849917c233ac6b788ff19ce26bc07ac98317ba085c0b98ce0813b06ec4c382bd07be01f46478af505aa2f1c23a8385091a285c48589850fde328c4898cdf0c46148c06b85591b1215542ae82dd12fe015c5e78b8f078e35bc4ad8b7d105213e4335849917c233ac04e8c07048e0944129869d098e260c39081eb036e2d1c6fc8b2918de0c5a04ec98712b62df427c848719be35845e389d3135e339c679891d19fa2f8c262892b11960e5446686211b02303438888c10e76327a02bc9890376261406b832d013a0c346b583ff05ba1fb43fa8829191e2bd416a8bc708ea0e142468a1712161fbc65189130aae121c6c48b0d179e35844bf824f048e0944129854f0a9215544c18bdd118a173410b81b717ca2f843918d11022a06ec4c280d7065a02741868d6b12fe1fd42aa85cd0e46094c4c181b70a92153c128824707fe0b743f688290ebe155c6c48af50c060f1c4378057085a103c66e839118362a7c5de82bf100e1ec4043822105f5015e196898501ae06ec04e830d0aaa35bc1e383bb0fde323c57a82d5178e11d41c2848d142e242c6518913179e1fd44628be11a2235ac2e6872317ba2f944c182170a92153c128824f05ba1fb43568557090e36245868b8f1ac2015c66e8ceb12360c945578cf313be131449588cb072a23343108d81181a33fc67e8ce7135e115467087a302e62c8458f8c6701ea03dc53d87f313610c964c183b91c1a128c5de41159a3e04542168d6f064a0af429183931bf2103c51383730be50c9666e8ceb07220c9460d8bbd19ce0afc3d889af08720bea08acd1f0fde323c16a8bc708ea0e142468a171216328c4898bcf118a2f8468889831ad617341ff82dd0d5a121c6b08115073e0ce46798cdd123233ac29089df16762b7c4658395119a18846c08d6f181910e66708c3f0ae104566b587230772008c08a8bbc87231fbc64782d5178e11d41c2848d142e242c6518913179e23145f08d1119d6246c6b78bdd17ca260c10b8b0d171e35842668b7d02e633844d78ce707221e9c64f84c50c322c8458f80f501ee10e467982f4881f00042918727072637e428b439f894610c40f58754861b027406b8985130e0af429182dd07fe35ac1ef8a4100fa091c1288253130617340f581b70a56145a04ec98503761fbc6478af505aa2f1c23a8385091a285c4858c0718261fa46518be11a220cb4186842d01ae15542ae8d89161a2f3c5c78829013a) (q (ReplayFast.packedGroup 6 0x2efc3b64013930e005c4c283ff02c236244c482dd13162be46b58983051600e466f8c071ade2bd44bf876911ea169c0d582dd12fe12e445c819f02560854300801306c20b420d5c1a91a3e33cc34c85b714a21a043e38683043e06ac21688df0d121b5c5ee8404835725fc4c580390d321f1c4c48379161a169c47a8a510ed21a04341882915ea0b545be846f0f8a1edc0d58d891946261c15e84871ac2337c6b7817b182613cc70d86231232148449588cb072a23343108d81181a2cec4ef87ab044211bc36b8b8f09f2317a110cddf17be1f542e7862d01de1c8c2918b16835323d43dd86990351058620882dd0ab212dc530816302c106a64bf85a70ed204ac6ef864d0d55067e52088b9198e09520bdcaf505aa1fe43e28b7d0d3225fc3b487e10d4e2bf42918ba317761e1c267840c82e7024c561416185ba15643d9816100c9016624282dd07fe05ec295861f00b21c8a00bccdf130e301c4c48d6f13162bd416a897f081e362444e8017178e0e144c1828b036a38e410b822116fa23bc237810f142e2f3c609869912ae20a43c28811022e24144838985194635ac70d87ef07fe188c57c8bdd0b9a2f941968da9092a2924011812d0ee614e43d58be719e6149c4988937011a175c0b9852d1ad60cb4096898507fe0a2c253869912fe1b5c0cf8015009e387423384d9066a048c2a488f682e72e3c0b98c0b14d2339c0518cfd04c2024c67983ff1b12262c0d48855191e20ac03e89030a060bac0688b0d06c5098668f84b505f22eb4582422193060a2c00b840f130e0f7c4c587450af209bc0a9814f05c60ac44c283ff04c206a43d78d6b0b9a14aa00bc98b081e22744c383df131225fc49f8db703861c7438d8983051611244c28983130e0ffc45c801713162624207889d127e36dc4c181c305ba0ffc57c85390e3a0884145871b130e0f7c5a38785099e2af4380401784c2005c137444991de1da433f82210d3216dc4c28811157216a42dd83150a721c0221cc98302660b741ff804f13b2138c57c85390ec1103e4c3855907be261467882ed06c22a743d942fd8b5e0bf2176c2b105d90de634c88f50bea19e45bb837887cb25fc3ee840287c316744cc43cb8ffe32020d0c1a109190b7e16f84be877b1be42d188b687731a9455c4149910205221d9c41108b50ec62d3876911ea1a640a0437991ea1a6433c87690bda0fd414e8379191906a644e81a88603262c180884a81bf1eec30188751316100438c875b12d2200c431888f1112239c3568c370eea037a1cfc04b11050e36356871912d21d6c5568751085a16343e388f502461b4466a8ce31b2a0a9c40489a304a6220c5558a9a86f3169c47a857b0cee1b3436343338d5a2054483890512fe1d6c0ba858d01da169c43e87350bf50cc64c5871912d225fc4c389410bb617fc08d87f510da1c541ec8aad104e268a17cc48705f109a648c8644808309a40204301946e2112176c35d05d90bf6328834318650be659d850305d7329c680855d08910b6e22589fc85a321d434583ff0546167c357849100a226440488215053622ac7148884852f1eec4bf86991bbe04ac37486aa825725fc43a87690b4e106409583d882930524150429191020522137c28b097a38e44d6426599be325c6598cab0dc63462120c5f5131617b42ed888112821fd443684650b062ddc4f68793104634e2110c98b127e21b438d8dfe842b290439441a992ce23b20a4c5db0ac205220d1c3e104de0e320cdc493053905263cb8d38825725fc2e785bc81db06ac47a8e0081af1ad43df88d88147336c5f1408d99e6247203ec2410e2101be458898680d715fc35440658a5e0f7c1eb40578e4220244254041970a3514598403980721e0c4c1403980ae01044bf8121099a09940a5803900ca261462184b905ba152c271806b07f20ff44c1887f026605241448c67163215241de83b10336000450f81971b720c844eb808c80d726140208121099a015c132814b0072310c16e8983026605241448961004201bc60c40658242052c2668265007206a2026c9830266261416e84e3009e0ffc1988b751ad62764557870117ce2f6c233852d0a6e023c08f8ba30a3e23da020c989130a01f402b87f501ae0104026842d044201942a7854900d6089c4c18133051208346a6820b0a4e14b40d381eb161214aa035c98507fe015c4c284e305ba0cc40764065930a015c026841500d6138c4c180650512129a035c07d130a015c0268415034608843fa82dd09c60a4416482c508da11ac14b840707f20ff44c1837905121a64101820b05d6085404180a316ba04ac03583d0852f261402b84e305ba0cc4027429180ae261427182dd033d068e02b807d01ae01344fb842d00821fd44c282dd09c627840bd804f1ad60ffc1488b7501261d5419a82c908da11ac08f833f067a0a5c2a78549044e353444b8527034635ec385866d189e297a14bc98505ba0ffc02b804d082a2dd4235804f066a0a5c03240a3954a028a095c97f16da101c18685f90d160ecc4b985a90c62295c00486550ca617c450082d1166101364c2804d07fd01961a0833b13060a240da81330dfe2f9c105852d034e201c12f8065154901361108057009a153c2a4898505ba0b6c16280ed066a0a444c282dd0602138c4c185cd0e0204cc3aa87230a5a04aa110c1b51305) (ReplayFast.packedGroup 6 0x4ae4bf898b061a21bc3b48989130625042ed87f508ca14e43c28ba1036a25544a984cf11d22e1c18b8b270eaa18b45e486910255052e66983e082570c7406e409d9b12262c3fa8b3712fe17b45e289af013902364c1817705160232077c97f1282176c3fa888111ea169c095828b13360ffc4bf87690bb6357c07785a711ea25043fa82bd02c206a434c8a510d0216dc25a829115ae35ac091838109ee1c8c22c845d0fa21292095c5d90a6237a2070c4871ac235bc26e8d8919e618da033c0671309026e4ea881680cf004c4c4898302ee121c6b0898b128225fc2ed87f50fda301c6b78af505aa1fbc25c8d89025610b465180ff19ba03845c7848d0276141c60989130c46019c2f6871d161a2c8c4ff8cf315e624640978d1f0a4224ac4658395119a18846c08c0d1676277c67587ab17c2323c44085d90a621c0c0a58c5e80cf26240bb8013130603fc66e87ef1946301c57a82d513161fd44a0812b085a038424685071226188c5c7813b1826229c25c8d89166e121c6b0897f0bb61fb46b782d70136262425c8d890fde262c3fa8b37090e25fc3f68d6f178a0fd468f8c8f00cd026e586817b0256262c1ec898902ee004c4c180ff114e10b445c82dd099a1fd459b894112fe176c1ce8b4719a615ac5dc86cb1042307c0e18c8718020eec1e3800105a21ca418b80911136026c295417b9a3e33cc48c85211256232c1ca88cd0c4236046068b3b13be33ac3d58be1191e100444083e517be176438a853111b61c0c41d8905120e0bdc62f414b8f460ec43c3412f8e3a2b0c4138bb88137026c58d40e187fe27644c1828b0266138c0a5804f033a04bc03a808f13fe03840e1809f163504ae009898913060a2c0bb84b91b120b743f7898b0fea2cdc2438d61128225fc3f68c071ade2bd416a886d190214e40e18c0100fa2e3c246813b0a0e304c65180ff1c3635ac66e8623025633744c587f519022cdc3f68241178a323c68f806682572e1c0958983117212e416e84cd12fe0e745a383bb078e1e1400083e50e520c5c04880ab0a5504ae68f8cf31232148449588cb072a23343108d81181a2cec4ef8ceb17c204ac64784e508061e4c645406797c233cc0334177802605dc4bf85db1312262c3fa87690cfe21344528b2b11de25544a9817b16ee1a643c88c4d0d8615842f4887b0f2905ee3b483b882ef26144c5898900261fd44a08983113a14e445282dd1bfa35ac09584e512ad04ae0e1801680fb260c145814b0871005e5018da88027337c4c38c07131235bc57a82d5002e358401c848713060a2c4c28ca30fde0ffc0b08d8901fe2df4009846f191e1f143db85c71226188c414807d1a3e2454609826518be13e45c7808d836a013203ec017130a26244c3898b0072260c07f8699002625fc3b483ff02c20b7457c82bd07be04ac21689f7082e11944aa895302f601f442887c310be1f045bb8a050336262c00b8039025610b44c4898500fa1f0c3e08b7710da24ec4c383df057a0b741ff8af902c2260c07f817b161a337c65187ef180e004c6478af505aa2df423787c50f6e171c4898623122a304c5f08ceb011a11944a9895510521a644bf87691b12121c6b08d6f099e2bac2068c45120a1a0c67985d713be12b42628c5f02ed066e593830f194a1164450852f02462e0402585b71392199c06e407d930e0f7c00b898b00720af44c2898905ba0ffc57c8161130603fc095817b161a337c65187ef180e004c6478af505aa2df423787c50f6e171c4898623085a24546098be119d602345ee846512a62554414869912fe1da46c48d6b090e35846b7878d094a1e1418b88e9195233cc2eb84ad18be26bc67380a319fa131449588cb072a23343108d81181a33fc03e8dd318161e44344881282f7262c4c4842d08ca254c4aa869912fe1da44c282dd0bda17e40cd88510f861f045a38b770cee161c436893b02f62c9c35e88a111d229320cdc89112fe17e44a98955085a1a643b4878d094a1e144318b2711d221a452685b50bd20b043bc81c90e5e1b120bdc4cf15d61b34361412b9312261c00b898b0072260c07f8829130a1a640098b7d07fe05846c482dd15f21fbc6b5828b1ac2301c57a897f0256229c4548cd3032e05ec1538091168e0a744c8859d197905ee57a8989180e005c6b0898b0072260c1458d6b130a1fbc16e83ff15f2261c0b08d8901fe2df4009882902561a6466f8ca3191e29044bf8b0d02f633cc6098be119d6040c5c781730336133c359419b95ea2df4237882909f2337c65189850fde323c16a87c50f6e171c4898623011a00e44bf8769090e35844c48d6f081a311434189df098a24ac4658395119a18846c08c0d19fe33f46738c5f135d065e45488a70bda2d1c0cc4173914e0ffc151804b07b22ddc0b989908207261452083ff05ba35ac14582bd0266138c0278aa5064a187c0cb84a7066a2bcc08181370a5a147453d41998bda066a095ccdf1946323c16a846f0f8a1edc2e389130c4626141ff84871ade11943b9891515e6304c4dc8be119d6023403a8b8f09f2317c4d78ce70146131449588cb072a23343108d81181a33fc6798cfc80eb04cc0278cc500ea2e5a07fc98505ba262c1ff8af9148235ac14588b9042a27d40488361033201dc07f842d08ca1dcc65f80ab08d20cb207fc723099a261415e82ad01fe))) (q (q (ReplayFast.packedGroup 6 0x2f8468880f104aa04541b089af020603fa020caf505aa03843fc89150f8a1edc4bf80ef1312004c6948a411316027c4c1837707fe0274128838d191e242c3ad87190d5a157455687510efa10b416e8af9011a1fbc4148b7d1b12121c6b08d6f081a31143418ca3122604143f78af505aa03843fc89150f8a1edc4bf80ef1312004c6948a411316027c4c1837707fe0274128838d191e242c38c855d0eb61ab45568751051610346228ca3122635ac341877d085a33cc16e8af9011a20a45be8d8907be0af42438d611ade01d41ef897f0026262c38c896b1312260c69482bd0eb625a435683770dce1b4c26e8297008210b44c28349020501d65c784f919ea2f84688891900ea26bc64b884713be131449588cb072a23343108d81181a33fc67e8ce719be046c09582a70296268a082c25506c2040c5c784f900ea33d44d78c9719f22f4c08a40ff971e13b2078c56d10d2218a03ac82916fa0af45868bdd13062bd44bf84ed0a46357403a40ef9312262c0098719013a25fc35682dd06ee0ffc57c808d01c2027c2ae886d08ca0ccc38c855d05ba0ffc57c84f107be260c128824f0a92153c5c380f107fe0b744c184a31ad61d540968a99041632fc10c821d009603ba078c547157a0e8c14f812d020a082a077ca7b066903864c480131a52256a04fc559013b25fc009898b131225a404e89870fea2cdc08d8bf3155a027c4bf8719155a261c3fa8983128227fc66585db06ee26144c38cd101c22d8c19d82c509060ae410440e1851625fc66883ff15e60fcc1838634813f261c4a085db0fea21bc5dc812f104234ca04ec09d07be33444c2409d802625fc4c5871912d625a430189891006260c1458d29057a1d6c356837707be0274216898501fe35ac16e83ff162629040b9816106c206a429789f50262038456180930f162c2c29d82030a4a027c09485370a5a1c8c0a18b17098213242d48c6481c322a4453897f07b22d1c2ce849100a21b3c3728ac50d8a290c0918bb2813b0f7c009897f13161c644b5877d12d2180c39289891006260c69482bd0eb61ab41bb886d10222e9449d8935130a03fc1ff8b13148205841b081a90f16024c56180670a8e2c9c1878a0107aa222443486c90cde34ca046cdf51315019e3568aeb18de1b7c3378b468083262c436881115d637c42a3401380262612015c769077900564c385db081a31142b140138026262c00a896705ba121c01c8d611306157460389891ade2bd416a897f036a019c3f687f50bb625041458cd108121f9c62883db07e62d8c12d8cdd16fa1a6c492870f03b6077c23789150a0e33cc609804100562e3c64784f90fd2317c3118cb31232277c1c98d89096e0eca033c0131316259c16e855d130e102202cc0190b99013e15b8544802b260c4c580130aba26244bf896705ba334461e840905160fcc4058987127a1e6c30e8015002615743f389828083260c0da84e3051204cc5d785f1094e01040c684c108fe0cfc44a40158d321c4c70e867d0e1206d400a4033953a1eca007c2dd08420f7c10a800f02a600cc0fa862b064230c200acb6d0e7d004e4c280131316005401c893d13121fd444e8c43130614e45bd828b17b20b74477869916f235ac196402b92fe1da44a087f5110228bc32183e5188900564c28c070026262457a82d500ce2df423789151826141c5ee898313161fd40bb84871ac225044bf85db0fda35bc0778c8f0fd2023466e8623013a2c344148015171e13e462f8c97100200ac640871d085a2c8c4ff895512a604bc57980750f4a32bc08a80591b1100ae4c480130fda301c57a82d500ce2df42378507122a304c4c58177130603bc64787e9011a33743118829002a2e3c27c8c5f192e20042438d611ade013c4d781150056362203ac6990ed22c8458f87870cce19944e4840c80b326241ff82dd1306262c4bf87f50ab212dc3d98c49124a22bc115404f9312004c3f68c0715ea0b540338b7d08de141c48a8c13131605dc4c180ef191e1fa40468cdd0c461fd404e8829002a2e3c27c8c5f19660a2c1ff82dd090e35844bf8d6f073a35ac4d78ce70056362409583bb19e609a2015cd6b0ab208ac3d94015813a262c4c4801302ee260c03380ef05160ffc4a087f50266138c30f84a7002a320438e842d13fe01d44fe89a501e212045ae8058802b262400987ed180e2bd416a806716fa11bc28389151826262c0bb898301de323c3f4808d19ba188c67989190fde121c6b08d6f01c20274009898913060d240bb84dd009e019c4c587f501de0a2c1ff82dd12fe0e746b58015066a04ac55282ff077600ac6e240e19a3e148449580e119d6328c5f0409d980e2bd416a80131312019c5be846f0a0e2454609898b02ee260c0778c8f0fd2023466e862307fe0b744bf87690fea2cdc2438d610bb61fb42f68bc51a3e20a404e87ef090e35846b78cf3194624645f0852119d624ac070409d971e13e462f8c97100202742ac84b70f6631242dc89250b520c4c1a0822a811b301c57a82d5002626240338b7d08de141c48a8c13131605dc4c180ef191e1fa414583ff05ba121c6b089410fea1fb46b7897f07be0af452081611b1202345c7882909f2317c64b880117a602746b589af022a04ac153871d15862c8c0a5c0930f1504ae4bf886f1312262c3fa8b37168e04ac453814b07b1) (ReplayFast.packedGroup 6 0xa044c982190a761c64049808d1646349c49d856c80e3260c4c4898b00921a6408e80f30fde328c48983e7191e35845be83891be62e3c09d8cf310520ebc3608ad3032e301c57b8c1309f22f8462f8105141633b44ef84c5056233fc67e8260806709a44c189890066072c299842303c2097c27e85010a4e080a019c9831312262c03882c1036a260c4c28989185a262c1708a4100661dcc10d8a3b153a055c360828b105e02c414d8b6b02260a7a019c98300662612038c9851316259c4c4898300e2261c15b8773023634fa161c263188d09a64c28e0684bf113416041e1930626141f381cb09b60bbc0f0825f04d21ecc1b5800113b62a72160c9871282080a0abc8f51312224434b83d9091e179c18240339482104426d82ef057a12dc019815700ee087215bc9831a1210444c584db043a1b045698d3e80e30bb4019836100e20242138c27107dd0ac66b78d61090e0ac2037c06f15ed0ac6606885c852f0a5c4c542ad814a2eca150c2e707ce0a2c51d8d1b053602945238bb2852f1c644b48ab70b822fca148c48514350a36091867717ae23c205fc52b1b5e02fc6b28723053e279c15c88fb18420e3c661426f891627f2134c55300650996028864684771e84294823a84c331c410f8cdc84bf14cc2098af31456087204acd7f012907865c182b30851067e47e87ab030b14844ef8184833736bc0f084de830b2cec020cd6f090e010208acced022a066c0cf411d92ce1ed207cc0870c4a03da040c03b07e2042c618801f010209fc07c80c882170af4618852b023a06140d6810b1a2e29ea127cac1053909061fb84c90a86142a11bc6f9174d08d6174861a840723d42d2820283eb2f744c181f518a9080e1018986846326cc57b848c802b261c3f88014845719ec5c4422199de06ea10fc267036a15cc0458550843b2bcc6b24209891a2e3c3d18208842b04c414d420b89a211f2104c82918d9080e4358c5283eb22345c78b7d105233bc63641eb8e3a238a0a8c41b02a204920efc77308c9076e4fa81248017111c00541d38fae002a0e3c12b0fad058608f801f00361c8c0b041bb99623154480844e8337277c05187ed033503fe07f80a319fa13ea050c0dd01420cd20d9c2bd099a30a44a341ab87fe0e7a0d4c9df033d069e1188dd683471a640a58c45099e0c5a0cfc521167601020cec3cb1315060e5f488ba8083303456f804082f724ac6538041822e04a42c2402b927e1e6c4c3800911de1a643b4867f02f600ac3618b5f0306010437b86fb0c9e17942828cd68337337c63841838e263744150417b92ba213208accf3022905de658849882e711446c641618036007c1b3414b8b460bf20a1c4e1051a129a097c00d030504ae446824312c504a66c08594822f36244654115904a2472088c623123904166888918820731ec3f040ff990633a207bcde312fd03c615b82c281df0eb41d240e188e606ca04dc7150135027e36d8b8c813b12ac4c2408b804628fa041c549034501f60e38c868013224c0044075865e261200bc55d09e1004e0098983089a005a01fc4cf183500e626b83590105005e4c480130aaa260c009803f0396005c4c2869900720a2c299898712fe300438083ff05ba001403a83e916da1cfc386401780261554009803f130614cc0e58b7b14062614295828b1ad60ffc16e825b002e0cd40ef81d308d2012c09887c8802b1da4437801480eb1fc45f6403f931200fc4c24041930e23bc4a78014807f260c00981cb00260b741ff8983007e04cc2998d8f052602544b0403f87fe0b7401f897f0ebe261c00989830a661a540208075046e104c2ed828b03960fa42a0856f002a206452584cf11e623a447a8da100fa25fc702808b1a0a0edc593407d987a1e0c20989830a660ddc2778b87115e162203ac01312fe260c020803f1b7a072c16e83ff130e0fa43af8c4d0826261c493856f0e11015e6dd870880831554009403f807e004c4c188b90396321c69d403f8aaa004e4c5801312d2262c01f80390082261c49e898900261fd44c1897f0f36227435688a5102214e40e18b7b00ea262c4c48013007e00e40208987127a1fd4356889d102222940e18b2b1ad6261402b83ff130614e45bd895512fe1d2402c801700fa14ac2728117066a23ac4728051046a1bb436e88ac80eb36f43af88ef189a0a844c28d6b05560ffc5bc875480af196c4c14041807e00e44c580130082262444e8811130a0ffc4c18d6b0a26139442185cd036a2be43aa8da90a721dcc293805706021c7c5a382fb03d501064c289831c720a541ff84db05da0b942ac81b50516016454e825f1ad601d429681a7008101d64c181b509b6005a020c337066a2abc0258111053500fe4c48013013a01044c5855d130e046c4aa87730fea2d0427f833104a2093c4c2897f0eb61c6455686ad0ea21dd41bb842d1306261c4a085db0fea0b745798b870a5601d429582dd12fe2ab42668121007e1a7c15f81bb053d01d603a88f311d227246d08bfe80eb261c00a85c507e621ec07b8a008083261457a82d501c21fe43e287b7122a20a45be809f1b1226240098d29090e02744c5871912fe1d6c3568377161a35845ee89830aba35bc3f782dd07fe290457c808d01de10b455687510e4a09443be838d191e242c02088bf11e623a44e48dfb0bae1a9c46287e91946)) (q (ReplayFast.packedGroup 6 0x262c4c282e112d21ab41bb898302261ee43df812714521eec4c28143000e01f425c82e904da0f8c4e78d95025e0d745068083135a00bc0168a4f14b62324269832b06420dec1b8837f01f60b644e3829f085a077c05841278a7a261a089c985000e14fc14b898682171f444c3826d07ce00ec3ea8126801f003c4c140df930e21ac4c589410f1e229c3c9821b104619a2021c985000e29046498a3b1751003e4c4898b0086003c4c38941130a3474003826d07ce00ec04487150ac2000c06f898b001e261c4a089851a3a001c13683e7007602244b88e0681bf381c00384cd04da0f9c01d800f130e02244c58941130a0b7468e89670aee2cdc15f87dd0f2612e462c87850cae0cec21686c11975003e4c282dd000e00ec1f3826d1312044c1ae8361135a09646948083099a12e40a1800f0216037c2694113930a1072021c983000e00ec1f3898b130a09b40aa81570d5a25a40b7880b0366261c5a08b43085a010c3b982df09a6044a0b7c98b0e321ab44c282dd000e00ec1f3826d07a20f5c4c48d0d05c2134c0d989731a121c8c4c3831b063e332c23e4157800e143c6bc4155930a0b74003803b07ce262c13681570d5a25a43bd86c114ca107440581b30a1e261c1c38b411686055421687730225055e14780071bd6268428789f481f31d04378404392d21c645568b9e800f260c0c080431306001c0ab86f501421a64139898513120b841f387e30fbe03e42268bb482af260c14589851c0e260c4c2800705960f9c34c80430396388c625803d05ba25cc29586c1067a0cfc20684cf061e09040a1844d130e38ec299839d15a603044c7899313ca14ec28489b71aa103c62f68bc4808703c400386f50d3226240ab82730d0202843b5876500861fd44a087e50fc61f7c20f8ae9103d010e024800702ae302437a89830d3209cc12c80f113121fd44a082cb130a30b453f8163038627d44ff87db008604d40fd81910d0e09920abc98505ba03c44c487f51306001c1658125099e186c5e886c1052e35b2092c2dd07ce19ec37a82cb0d3208ac206839b007a09f44f4897282030a6c09c830e81e3261c00386f50d3203c413989eb014103c64c38983057a261416e8143130e0f8c00382cb0d32290413880ef099e1b8417387cf007a27d413f8c4b0502388a077c2dd07c619ec37a82cb0d3208ac206839b007a09f418a8d9b17a102c65798bc9085a373a050c8f508a501de34c868301de241411b406783ae071416e83e70c360cec267807712e500ce54e8bb0800f001c01987bb04d100ce4c18181130a0f9c00382e9131200cc3a98983089a261c4a082410826363c29981cb05c20ba40a189670f861f045bb8067115215ec050892f026a30740b5816f09060252050c24108260f9c15488a90af624bc60e8481136e29ec1fc8a911875019e3e187c116ee217c4c1844d130e0f9c1748b47049e040436080930516107429581cf1522159a019c98507ce001c174875313122614170800712ce1f0c3e0885110be2ddc0588983036a26144c48983000e0ba452087c10f862ddc42f896700660b840928ad31476019c4b38c1f1166359c3c54067814225bc21688ab05ce318c01881ab00ce09142ea8568814334244c186c10e4628ec1ff86c1057a0f9c133852318c22a1c04588dd01421db4052804b01e104964c18d6c8163261c4a08c1f1166174c0808827103100ce4c2898907ce001c1748699006604743a9408d886a0b9c4554077807a37a2019c93f113a23bc4c4898505c2001c34c8a7d11aa233c134871b03d5001e4c18181131200cc4c18007130a11341608e068067260c0c089851c0e260c4c286990066001c299841302261b0456989831ad901c607e896913f5001e00389851c0d01962608d40800f26244c2898b05c200cc34c8967000e23d43de8ddf0cf222a44828907011a0492003c98b0d3200cc4b38983130a050c68483e705ba055c5208271000e27d44ee82a3152200c4173833b067e1b8425288db0f0a13941ec80710e46087423e877303fa14b4164831b0606036a003c2dd1312262c34c8d0912ce260c52082bd000e10b420b84a504362e8417387cf0ee60a6c032831b06422f2403b8390800f260c51d89831316262434c811d057a09c452082dd1a12050c00384cf05ce186c3e7829b067e0cf409880950ee614b410d8a7b00e20ab416140079306262c4c48699023a0af41388a4105ba0f9c684896705c2050c46d878509ca2414706807117a21c8c10e87730a5a001c53d80b104e2290416e83e7028629ec54887cf05362d1405283f911ba29541b782cc81632a440584157931626144c482e11306261c0ab898b130e25044c487ed19ba03cc4c287ef191e012434c8033023a35844b382e116fa0e246f98b8f0276260c67988290ee614e408d8c0718261fa447e8ca317c233ac4ef84c5056233fc67e8c71141607d462f8b0d09f2065c57b415782ae332c6b64157930a262c34c80331306044c3608ad31ad902364c582d312ce1c6456d808d0e4a15b44338996824b35b44c140c593120b041f188a905a623d44b386990d2e1a2c529815716ee222c4ce8953132e17a43c08575010e1b0c35f872f007a072432e80c482272bcc16e8d09043a2f442728c950c35025616e898315e627f45e88481012902c6092829a800f260c096898b000e) (ReplayFast.packedGroup 6 0x196409e85af16ee166c2df40438d0e04d40218015130a000c2aa898b00760f9c16e8973067a0cfc266861b13063424287854903862ddc04a82a30a5a1ca46bf80910ddd010e4ff8af313fa025403480fb049236aa015c015130a260c00380030aba15544c589891282153c2a4886d17f2070c015403f8d82324c145850f099a25cc30d806913ea1ca419f812d01222c446e0820c805700ec1f382dd12e60cfc266861b0a1e260c1368c9305161ca429a853b015637040158068805b261416e8015099a000c2aa898b000e250413683e70076022429f809b19120afc5da82791a1215642ae889d138623bc33f8b2b087e2fe42728905120e22d414c8af3043a15d4135800f055618a40b8402b80e6032200ac989130a1fbc16e8049171e2df41c488291c16001c001855d0aaa04ec4c1898b0fea1fb434c894101e6323c2a785490ab233cc0158b0d0d822dac6778cf50fd2328c5f08105002a347c01f802b130a005468f8d6f000e33cc58680030aba15544c18ca3090e323c0248b8f16fa0e244148e0b027633bc67a8be1131603cc3f4828b0fde1fd44a08559148228ec0168d61022a282c0fa8c0704a61c646658c6311e227fc0ec8d7c807f337467589df1676140c0208d61110e227447781c317f2373c196821d025a10fc21a82070b021f3a00ac985000e000c2ae8555130600ac3608b6b19e62c3465187230fde323c4c580f300922e3c5be83891052382c09d8cef19ea1fa43f68be1020a03ac5ee87f50d3225042ac811d1ac200544c280070056000c2aa89830d822dac1e380010e46262c3fa8941147600fc60382530e32332c63189ff042a27f201fc985000e000c2ae8555130600ac2a7854905ba33cc58686c11946262c15e806500921a642ac811d011e133c6b083c70fde323c0798b8f16fa0e244148e0b027633bc67a87e90fda2f8408280eb17ba0f9c0fa8a0b19da277c262804101fe327c3d28af70ed2099c04281b501161ff439683ab062a083c01e83a903dd005666e8ceb13be13140208cff19fa31c450581f509da301c57b8ccb073a00fc00a402b99e626143f78049171e2df41c488291c16001c001855d0aaa04ec4c587f50fda1a640798c8f1ade156414b8c0718261fa42438ca317c2041401589850fde323c0018555131603cc0248b8f16fa0e244148e0b000e157409d87f5052e301c60987e90fda328c5f081051a120b7459b898307ce156415e802d1ac2010c0788dbf07060dcc1338059036a022c3918bbf0e59010e6478b8f16fa0e244148e0b0276304c6518be107fe1fbc16e898307ce2bdc27c8c5f141633b44ef84c5008233fc67e826106760cd40678a148057337467589df00561fb41c48e0b0276304c5f08ceb13be262c3fa8b37023a03c46b08af7098a13e40208c5f18e500ae68f8b3b0a0601044958d61022e00ac1ca8af7119a13e40948c5f18ea329a003c987130a14fc4c48985011a261c0218003057a260c04784cf024a0b741f380650a9e15243608b0d04ce021454381b501161cb41d08de7062a2e14003803d03de301c3ac83a8811f28ec3608a4107fe0b741f38abd05ce0a845e8829b1156076a046c985005a261a041ca3b0e5101de29180591775019e47e8ceb0309010e02189870a7e2612021c98900922e3c5be83891be61f5c41480030aaa262c0218c0706ee2bdc27c81030aba03f44088ad31a3e1dec38c8987057a337c07983e7191e153c2a485591a5200244368d61127633cc4c28ca30fde2a34032891319ea2f8467581110a42010459d89df1ba6073403b404387ce261c15e89890086261416e808300ce260c10f40838ed2068a021c003130e0af434c83e70a9e152402182cb130a0b7407784cf0dc22af43e7803d17a209fc6da82630b91010e4c280030aaa262c4c387ef0d0601245be83891be6337c0798c8f0ab215745c7813b18261fa40168d610086347c67988fd0a42010459d89df19d6328c5f0404380060f1c1c5402d800615544c582dd07fe2be44c1828b14760af41f38a8d0d3215642ae893f113a23bc6db811d011a373c29c81c3182e2a647068d65057615440478adc800f323c0018555131603cc0248b7d071237cc5c7813b18261fa4243869919be35bc2ac855d03ea32cc6a580070fde337c647898b023a347c6518cf31416277c6388b3b19fa140c582817a800f35840168d1f000d00b61e3838a800f33cc0c240039306001c1368003005a0da41b58ce4805b260c2ad8002801f0264034400380060b2c4c58985000e2624170800f13061b0403480430216262401680030596003c4c289830d822dac14f898b05c2010c4c38ccb1c1a1394003806909723352021c983008501a61f3803b05ba3092016c9831ad9003e4c5898513120b84003800f005a12e40388112801f0f9c4c580031312261417089830086003c0588083000e09b412c82cb00d20f42058c987080617b42fa87930ce501a60a7826d00762f0c26980690a5626b409c8cac8107261c4c5896701be2cdc32b400f9306001c6f5826d0a1e27d412d828a8007003c4c589850092262417086410d5a25a401683ff01061efc54b8d9507da261c615894102362fcc6658ccf0006260c46385d30fee1b0441387230e2e30743a5820081070ba44c2800704da14fc1f3803b099a381c4c38c8910a225045d5402d9a52)))) (q (q (ReplayFast.packedGroup 6 0x23d400b842d005e010c44085db06b6169c3b4899f0e261b1c09184cd08bd010e02480030aba15542ac8007130a262400a898300561b045b5803f0086301c58680eb17ba2bdc035803f19ba33cc4c480150fda000c2aa898b0ab201240038b8f00562c34446813b10522bdc6c28cf50c7e13cc70d88fd130a260c3608b6b01d600bc136855d0fea2cdc00b842d1946003c6b087ab13be13140208b3b1a3e0eec01d819a80d70824111404393161fd459b8017085a23d434c89410bb21c8c4c18719023627fc60e8af3043a0a7c272800519c61c4c2e987f70de2209c3a58568805f15744c589890fea2cdc00b842d194623d44148cdd171e223409d863f17ba260c3f68941001e35846798b7d0b4a00bc6778cf51a3e13cc70d88fd0a42010459d89df00861eac60384ed181201ba01fc9890006155400a802b0aba1564003800f130a260c3608b6b0e46262c3fa8b37128200fc035869911ea005c57b85a5085a22041d88769029226ac15f85231c6d01ae0018555131615640248007131200545c7802b161a223409d8d85105233d431f84f31c3615743fa8b37002e10b465188f50d32003c4c289830d822dac39183ff01d62f744a08d6119e62df42768cf9005e347c0358c0704a61c644ff821d13fa12a40988c630fd501ae2438d6f17fa31dc3f78114807f2904038402f91ea16942ae86990cf21c8c4c487f512821eec2c984e51c1a087423e829f0ee61d5c16482cb16ee15842d088350142215c36a89748057000c2aa898b009215742ac80071312005400487f5007e229c59b89410d3223d4325806b13120054001855513161fd4003855d005e156401f842d005609b44c18941130a1dcc57983e700762dcc04480be80d721e438e8b7717be23842d885a1069e241431e863b0c722c04418823f088620ec41b806b0f5215d437985dd0282109a01fc98b0fea2cdc00b402f93161fd459b89410bda17d41fa89ed053a119411c88231b2500ae0248b8f1312000c2aa80150c7e15744c587f5166e1fb42ac8007001e35846798b7d10521a6447a82970712382c6518679180e04ec32b8c130816347c70d801707ea2bdc01580030aba15542ac8007002a262c4c487f5166e005c216869911ea19e432b800f130a09546b5838304ce0c2403b402b89f2337462f819e802f067423d4015802e26144c38a41002a00bc0418982802f26244c3802b002a001c01f80b3002e10b447a86991502048c00185550ab226142ae800f13061b045b58723061616ca00bc00711ea1a644c283ff000615742aa8559131603b43c28dcf0e3a20242e5898309ce005c5b5828b00960aea01fc03f1a3e012400a803d000e028437a89890df21a0c0018555131615646518b8f00562c340e3888d16fa33bc414810311ea1a640e980eb19be261c2ae800f1ac233cc2a7854915ee33d42798e1b11fa14840208b3b13be1eac4a68c070e321d642918a150d7a0ea407d873710da10b446e402b802a00ec4c48007000615544c585590aba1a6401585ed07ea03b2015c0070092005401e80a10dea1bec01580030ab2157434c8555131623d433c898900121eec40180c5101d00ae68f80030ab215544c586990aba23d433c802b180e2e3c5be83891052382c0e987d713121be43418ca319be003c6b08cf315ee13e40818c130816386c47e852100822cec4ef8c5f0f55005634c801480e3324c041402d8b822672015c8f501fa2e4c3ac86090cee161c50386cd0c2500564c28987000615742aa8559000e26240078a410a9e152415e82dd002a09b42668081029e054c4d6852f0a4601ea00ac0030aaa262c00a880b071500564c287ef000615544c580f30ab201240038ca3122623d42d2855d0cf220a44c38989001e290466f8d6119e62e3c6b58dd311fa01c466f8cf3130a1fbc0018555131603cc2ac8049000e328c48988f50b4a26246b58dd311fa0ffc41482dd130e15740078a4107c635845c784e500e601244828cdf19e626143f780030aaa262c0798559000e328c48988f50b4a26246b58dd311fa157433c8b8f16fa0e244148e0b001e35840158c07002a347c29080411676277c01687850fb2028409d86cd1826161c3d58bdf18be17b41b24073961a00fc68f82550a420d840208b3b13be010c603825304a2091c631873d053604fc3aa40719bbe20543f285930f7e10b468f852100822cec4ef8071000e000c2aa898b0ab200ac603802c80e32c340218c0704a61d6463185b7051a260a021cb7d0712382c3eb8cef0206304c62f87aa807f000c1e3838a805b000c2aa898b0092001c5c78b7d071220a470587d71946337c1fa8af709f2040c6098c5f0f5500563dd8014805723d40388b930eb21f645378608802b000c2aa898b11ea15642ae87851152262400486790d2e294c06283d916ee267413985d4801f262c6ee8db70f7e1ee45bb4007800615544c58007001e1fd44c4400f8d32260c4c282dd002a00ec1f380030a9e152401f8983000e000c2aa8049005a261416e8015099a262c4a0826d07ce00ec044853f0136322415f8973067a0cfc30d854f0a9226244c688390e2600ac21688a70086000c2aa898b114e10b44c282dd002a1334003894104da0f9c01d80890a7e026c41c8c89057e263438989730686157459b84e5118e06640078a3102e60b2c242812d0ac2) (q (ReplayFast.packedGroup 6 0xf9c15c833b0eaa186c032897315220fe41fe8c6f08621324219803d0e9e2e14428809e818b262405f8483130a0b1400280210046260c019801312da031470684e501fa046c08b813b01c2260c4c28e0d09ca00cc3dd818481c301a416e83e7067623ec5de897315220dd4267803d11b61f0c42a8b4700b203843b98c1d13fa04c408484710e2603e435f40e1931200140108023003a115c4188aa10bc6048c38986ba8067000c4c2801302ca260c1f38d0901c200cc25b841109b60bbc0b18559095d00ce133841109b60bbc0098559033a06d4163880700f200ca0b2c1671312000c009898512da17dc4c18b6b02c9059e4c18013130e02141f18989130a059c5b5826702d628220b3c985036a30b437f8013010a148c0e04165985a004c20884db0ab2099c0ce81b510660b1c5ab8c1881eb2df41c48df310522e3c27c8cb101e9043613d84110415030e2918a0901862acc086407780ee25fa085c16702ca042a07ec4db01f90336066897e833b06740094095812a25fa040c0030101074e3428012839f14cc4ff898a805700ac00940e581ca25fa053c699014d07364e1898a805f00bc4bf4015802a26120e5c1b5058507262998bf9131507162998b388193099c064408d8a920232003c267000d01ae001806a8383000c58a41bf837e226a0dec0030a3506ce0018b8a8357000c63341a980062f1c1c284470b222e3a0d1c013099a32b401d86cb0d7214aa0d0c10f1c35067e53c8d58833b01fc23e4077803601da001c0030025066e00180128333262c390896481e303c44c540a18142262a07fc0ff1315026604c898a8087010c4c5407180e2262a016c02d1315065e432898a832307c44c540098012262a0c5ca1f131504f609e898a830f210c4c5418599aa262a0c0ca89131505fe20c898a82fb203c4c5417b8952262a0bbc513131505ce0bf898a82e3377c4c5416f9bba262a0b5c68b131505a6617898a82bf125c4c5415d96aa262a0abc5c113150556545898a829317ac4c541418d42262a09fc679131504ee453898a826b243c4c54129923e262a093c91713150496390898a823b1fec4c5411b913a262a08bc8a91315045638f898a821b148c55340fd8026139446b84a3102a08d2066c3e70c1900661968019003a1db2065c12304ce021407b85730fa615440be80051b8d02c65c2880681532d64403407f80062e2c391403f930600fc3a68d3e80b3170c4c5403f807e261c15e803f130e01fc1f3810d004a262c4c18d3f0c060394308860f052a1044172877310b6218402c833910e6257c420851507320e5c1e3835d019612cc25d80a9074e02c41d540cb93060f9c69f860301ca184430782e510be21843ae84e5095e058c3a78da881632aec13a8598815303944c1829f015204b43a7816311322cbc06680cb12ed00fe01289831a7e1844307885b10c2354c133827b00fe0f9c08689831a7e180c07284110ee628cc2cc80b1007e03a4073851905721344148829e80ff0f9c01289831a7e180c07286110c1e104442d886110a6021403f89b5130e354c05880fd0671044e24180fb0c1903960728ace8163180c1f38a3301610436086886110b6183c3088025165a262a086cd3f130502c66d78ba3016100d60908277006a1bfc076410b82d605a4143410786ae1c8a082c1c316f5040e090842481ff2dac3998d08815b01e460c401f8032007c01080ac81fb149c6ec40f3961a03ac0d040f182ba057c432405d80ba018406440ef92ce262a076c80703c6149c0e1884481c7061c0c5847881bf06d44c140c589c63832047c4cf11ea023a05fc803131502c625b8db081571a6c34a8256814f1efc52e40a597be269c34640a192d219e204dc713160502664b3880f0d2e37942fb4095807610ac4d6408f85ba186a012c025002502361f58564811722042cc4025930600942aa855a80af261c0ff8355107a08cc40d85271b45009e0138334804b104c012402b8056047c46e402584ce15540128b4f1305009604a83c5077e023c1f3836906d6022c001826701420094050809501160f141df808f0d36000c0e0826711de2614046809506d20dac0458985135a23bc126808f13120d7c4c3836d0aaa149c28684eb1c5a026c4378dbd00ad02360f28123014a02342b380e3004e299a012c5110102009435c8098814302541b4836b0116093404789ad13120d7c4c3836d00060704133855505962afc6d285270a1a13ac4c28e2d013621bc6de87088137099c54a8a8f014e09ba04ac5551c0e2612047c1c1011e260c2998b7a811f023c16e8984811f0da41b5808b153a155403f808f0afa02541ff8984812b260c2888ae7012a02664c28d6b0a562a8419a80a5004e159a04ac5131ad61394196408f8516260a046c3e704ce1cc471980c88117155463089828113000c0094083991e1fbc0698912810327c44de829a80f707745c78829044101de00c89850a5600dc1f38aed066901ce011801f1a420892038c00313e2384a037c987056a2542035c1bd184d01265e38243070a223450b8b8f16fa20a46778176808725a4452403f96e20ce2017c3e3018500ae083810c802f328c3d540158fde0412007c8fd0351001e1418ac6800726144c480030aaa00544c1802b0d82001c4c587f5128200fc2ec8049161a15742ac800f16d61c8c0758b370d32) (ReplayFast.packedGroup 6 0x79201bc0131306000c0da826712e6049c01b80ac824b004c1f38125130a05440afc01313060cf419d833f0682000c0da82670366356429585270a3e14640af8d7f0ee61c120a8c1250f760ba41538985024f004c4c181b504ce000c0d98a9112e622ac01b8e0d1ab2087429381c4824b004c4c2842d024a0f9c00989830366261470687bb05d206d4133800312e600dc6ac807f043a149c4e681cf045a215469341259306004c0d98e0d000606d41338341067e0cf42958d5900fe067410e811f0a3e2ac4164831b063a1dcc29b865f026e0c0c06e40419306004c00181b504ce306401b834107ce25ca019cd61032a1574020402b802600cc009811f00561b6c4558227152100ce2958a91053622ac019403b8026000c133850f07ce00ec08c82dd053607b44b940e3858e1054071411b809622aa08cc0130a3e132404640e18026000c13380e080cf099c0094057930a33cc4c48cdd00ae019a06fcbfb136622342638b0c8143004c2ac8d688073136c2088039025a12143494097956a004a01fc0130a4602142e48a09007e0a7a03ac52d093901ce5208e390535011e28f8564807f1bfc6ab401f8026007c01f80a08073004c3a78e2700f2054414d4025804a037c0928d990546260c271842d1c1a046c09981c301420b7400983e7025200e400d811f090a01cc1088af317462ac423e852d0a6e147c0d282c714f229ec1fc833507a606240c781b7045e14ea01cc12901be260c271842d1c1a04946cc82a30236049c4c48053164a04cc0e182dd00261a8c1f3852b12c22f4414f840707fa0fe447a85a1006e00e4023809700ea0b244158093050a29e40e081230242046469586bc8383237424089b7168a02320dec02501bd003e012800e833300940cc4149804a05220b8c02502e105de0128176803f009400f405d804a01720d3c0251a5903be01280ee822f009408b413b804a04ea0cbc025039903c601280f08133009404c40ed804a03b201ac0250069010e012804280e300940384067804a019a016c025005901060128040832b00941584193804a065a0c8c025032100260128008831700940c54181804a06020bfc02502fd05ee012817a82e700940b94187804a35220b7c02502dd0576012815c82af00940ab4155804a05520c2c025114905f60128788827f009409f4059804a01620b5c0251b3102fe01280be82d300940924167804a2c9208ec02502390596012811a82c7009459f415f804a212208ac025022905160128d0a80a32f1c4c18bdd042e01420a0cc5d12fd04f64c28ca3191e327209ac34b008a0fec19a413195aa1bfa088c1111311039602580d481bf260c16e84e3011234b40948053002604cc4c48b2502621e242d5877304260b1416380df13ee35ac14f86ff023e348c072889681bf014c696813113122c942d580431746037a098c05313122c94021813309c604a42168e0d0262006c06f41318e460a7c08f813c81cb1d3c0c680311665037e094898509c6260c70687b0801f014c4c48cf30fda003a050c013004a007c050896d0c06037c351812907ce217c07288d9053e023c4c240df8336004c4b68053004a007c050811d0e9a16ac4c180df1a4504a600981b3130504463f6889e821332cc6a540ff824209dc5b38acc80af32e43e68cb90f96015a07cc19503260972070c52b044e3042054c60504ce02a2064c1111736352a040c54b167901be4c18bdd15dd01464d9805080a7014c4c2406b84ce06d47068b6b1ab1014e029838b0025014e4c383611306004c4c380850a4606d40e0820f0006207413381bd00a6020403589f907c60af40188df9150e032418c814502862d12035c26700d501760d08a17079a019a029c013130e0d74037402984ce017419a805300520322062c40711222b52050c13b022e2b6c00f409f971e20a4705405199c220a4409403d894a0b1423e403382322372010c8db146a33dc648401f8026099c04f80c500660614272896d13f6045c21688f50d460284001803d0042260c009898505ba03e40e18125025204d402c814100a2262400f8013130a148c4e5851f0a32261c539886b01fe0a7c10e8c19059614dc04380e10ac5007e5d1801f1ab214ac07f8335077e0e2a07cc98505ba027c062896d000600844c180130212149c29189cb0eae261c0ae80f9080e29cc1a9410980260f9c04f80c5006625b44fd811711ea1a8c05080030042260c4c280f91ab22dac4c4865702d6261c0428dca81f306d44c1409f8042260c00989850336342407c8983036a272c4c280131306066c0108d090dfe027c16e880714e601e414f8723059604b40848087007a146428f85230a4e047400986a3018a260c4b687730a6e07143ab89890276016407085610ac62f34427823d034e08ec217410993fa22ac21b843115c903e60da8d5881c3261416e85ad0b360d3c1ff805101ba1dfc19a40c5818a1eec0cd89850026260c0108d0904ce06d46ac40c580261eec3e187c100b225b442c82e90042260c4c285270b561d5c2168af303662f4204fc987010a06d4403403d8042260c0198013130a25b408d819b007a1a8c0c388ef16a61f0442c8d4900b2149c0b481b502be07a40e886ff1c0a1dec5b5403d84ce004a010c6a3033625b44c280c5085a03f44c18033002605f420a842d0042008c00e898505ba))) (q (q (ReplayFast.packedGroup 6 0x5453c8bf5028e023201ac0131306099c0da88068067004c4c1800305961a543af8c450d7e18a43128097036a35542b1403193060cdc1a38345069a29e40f3402b8026260c58580b5015e2dac00181b518310086009898300362c2c05a80af016e02cc1ff80e516fe2dac010898300262c2c07483ff01ca042c5bf8b6b0e46148c28f8519130e1fcc0c886330ee625dc096829f058a043423e88ab086e10c40d3808f054e0b742d5878518ae04545ef40218042260c0098695082a1d3c0018d5903ca0b740478123087a10cc23140218d2a000c0d3801f004100a65b489828043260c00983ff16d604c46ab829e803f260c07e8e0c8037004c4c18b7f0042014c0d38191000600a40188013130600a44c480530322000c35681a704ee2dfc1ff8b6b0122006c29385ab0392041414f82c501fa084c10e811b003d006e4c1801301220644001801b0d5a2dac39181a702420ffc07f8087015e037402588ab0066132c251802a806711840b1804303020724082806880632c2c05780ff0a4e16ac0e48169022a041423d80688053260c0098b7f16d610b40b284df13060034009802102ca3584216805313122c34121819100062f1c1c287b7003633745bf8b6b1ade069c10b849f07fe149c28f851917ba0754014802b09c2138c26a888d157626cc06e8c3517f60ca42798e1b001e04f444084cd00ca3162015c9830026024c5b587230322048413b83ff043a11f470687730a6e07e40fe82c9053e3644076866d035e06b405780bb107e197c06e831d059900a6009898316fe0ffc5b5810b161602dc05780e90fe608747068773006900860cd898300262d945bf8b6b130630b401c829e803f004c4c180dd01aa02bc0fb401b8026040c4c140158162260a006cd1f000303bc0098983003e0004006828909d2056c0ac898911221dda006c0131306007c6038003178e06d40d4802b0002003401b802104ce00c412d83bb0a9e0f1c1e4802916fa285c60981a119462e3c6b08cdd130e20a44c487ed11222c3403d8cef19e633e43d580150e7604444e8801a8053004c4c189850066101c4c3811d000606d4090807d02a626b4455803b110a0abc15f802915b2149c6cf80c5131100a60098983036a099c0018029183100ce0098983036a01e4048889a8063260c14540218026260c00f8aa8803b004c00e898280030034000401d851203c4274400d806e003434c8192803733f42628cff0065000640889830026007c0da826700020f0453f40018026260c00f81b504ce00041e38a7e800300dc000800d003605c4000801b006e0074303860b006100760098983006e261427281b30056261c08e81b5013a0a2c391817f085a383410e86ff139a2b8c693401b8026260c01b802b130e047400683e707ae153c00d85fd0c0205ac50e81b9130a13940af81268037260c009801f006e1a6408c83e710a606cc0158987023a003457b80410a4e272c010801304ce006c00e8a1100c20332010c72300ca0084272804f0026260c0d981b504ce0a2407c84e91a9e06346c8404f891a004c4c18b8f006e1a641f381b30056261c08e800d036a1c8c01084e5130a1d540278211025a181c305816b038a081a032c0131306000c0da8267057e0ae453b8c188083260c00981b3000606d41338d23022601044c18013000606d4691826713c60ae44f980c08083008427280770ea90006006802b130e057408e886310de21c44c280131306007c01b869915ee0b5464780d31ac206d40d4802b130e33740018bc71052301c0208b8f013e285c60987e91ada2aa41e3898900021fb404a8b7d09f206ec6598109141e028c262803319fe33cc67e404f8026260c64780d3003e301c0018bc7036a06a450b8c130fd200dc6b0802b19ba261c41481411ada2aa40dd83c71966262400080c90fda02545be8a630306028c262803319fe33cc67e40418026260c00f828909d206d454283c705ba34240d9800d09c600043918aa500f2010401e861a806f260c009801f1a7d00ae0158984806305ac0bf402b8026260c4c4802b07e2000c042800d036a099c0188013130600ac00f800d02de34fa018c1b30a462e6434c88f514260ea46ad81d30d6e014c04c8171085a1394035402b85ba00460098983000606d40428267100e083c40e81b30a560af45cc83f100ca02b45468433088a132460c804f1c19003600680bf131100364c480131306007c0928cdd02a21eec4c2803709c2138c5c782e9130e062426a81b3000606d413387ed10a20f9c08c8d0900fe00340098983130a328c0418c0700062f1c22381d5182604f40648d61105201f45be83891c1633cc088806f098a283c17a8032801b0654006801100622a440158323063e038419d833d069a149c4e58519059604b444b8c191afe29e404381370ac603640a58a74832b260c00989851946020c6038003178e111c0ea8c13027a03246b081b5105233cc08884c5006633fc67e8a0f00de382c1c48b7d031f048401d418989ca065a0a8c03709b62612092c0131306000c042803705d206d413387bb130a0fc42918b99103a201c15e8df9041e019454687cf18321324222804f93ce138402740ad9306004c1f88abd062100de00989830f8604940b587bb130a0ba400181b504ce057c01b83e7002500de093803700f2186c70684310866) (ReplayFast.packedGroup 6 0x35643948527054601640168186801f260c009814300fa06cc0d581b5024201a401d83e7042212140968897190a2a42003c9830026002c03e814319260ffc2a481ab00f20a6c163800d1bb604d426a81b11af62e14003400d8026260c005807d19260a6c16388ab0286006c00484890aba09dc0ce84e5102a059400683b50272068a006c0010026260c03e8c9305360b1c455819d09aa06cc0d5812117de0abc1ee829f1b2206b46bd4005930600340098277001e2e3c5868b6b000a2aa46b6812b038e301c24481530496053c2ae8549000606ac0a1801b00e62f1c66e8011002a01e4455829b058e067427284d5102a2aec0b28c351ac232dc651806f00b90056009898316d601fc0a181ab036a000c0a983ff006a30641628015058a13541a3401581b607dc0fc8091115611da008c013130637841e18079012206fa005c2dd13061a644c4805302ce00442ae800b1ac2058c0b288ef038a2de44c18013036606d41ff8b7b0031002e00989830016301c0078b7d071237cc5c787d700062f1c50b8c13021e06cc0da82670022157400484871ade386c00a801719ba021440e8c270a562aa41ff802700e500565be83891be601ba008c00b1306004c6b640098012261c009800105de156409780108013262400089830026059c13d8c2d05de000c13381b5097215640a18bcb015600440978079100e005460c834d059e2dac68485df001223d402f805b0dfa022c063817507362c0c3b886a902462b2c3138e1080230004009898300220b1c17785591796050c4ca81b504ce000c2088c2d05362a7417984b10396067a008c0010026260c2ac826705de2f2c0a1827b09b6104423e819d184612044db80fb170a35fc152806300aa17ba007c01313061dbc4c1801f1306004c008800f011226240298167036a099c0aa84e3026605940b1879d003a07243ea844114ee10ec16d8028803f06d4144804c8023004c27182dd0112099c10280110026260c00f8289036a099c4c4805302ce022468480251ab231fc319401f9306004c0da8267051204cc044825d003e004c102826709c60b740448010803f06cc6848723053e306437f811f00f2225c07180808023260c009861b1c1a10c4455843300f200a2007c1a7037a05a408a80251c69002e029898900460044007800a8023260c0d38167030a05940b181c5020a04a41ff817705ba139400c400f93060a4c0de81c30099002e00089830026003401184871ac2000c10b8bc71ade069c5c784470016323c70382dd01a62f740ea81430022094c66e81b718c6006c5be802f13662fec3f4813d001d006e4c181b5031d002e00989831312059c011801b000600ac01981a70d46099c00f8157022e04ec5e38b8f001600e401b84f3036a121c0c588f5014e029457b802d033208a40b980a90422008400983e30196030a010ccdd0042351c07a4039971e111c0ea40379306085c5e381a717ba00da00fc983025205f400f877315e61ec201bc0df04622fea019c0131306006c4c48023000600ac1338bc7171e002c22384870d46085c0b381a707fe10b420a8417102a2f740ea84e503160b7447a8af701ae12344d98bfb09e600cc00980f5192601c2019c02119ba0f8c039803f0096353a015c01b0046069c0b48115005611ea017c3891052382a015c11502d204ec05240238026000417783ff07ce1d1a00dc0050822004c0008983000a0bbc1ff8b6b052a09ec616813100361564002401b979626fc083872b058e0a2c03680a0800b004c4c1812916d6014c00d87230d46069c0028267004633745208523010a00bc07380e900562eec267803305d20bc40bd803d0e9e38f2019c0130002260c5b58bbb07fe36fc315837306fa051c6ae829f1c1a01d43f9402b9306004c66e8005010a38e452084171529008e011802b037a2e3a015c0131306001457b80f3161a090c3e28003178e285c414821702522dac029801b093e1edc0a08cb117f613cc02880208047004c4c1812916d6014c00d849f161a090c0028af701e61f143db8145178e2f7448a8067042e26cc5fd84f30046260c0098743028a070c00283e3010a2e6407b803f011e0ea2011ccdd0042004c4c1800515ee03cc5ee8bc71366085c0758b0d00a23384516857116fa152c0a68776804300346b08d6f034e20140078ca30f55005e0068017001d00164c1828b0009006e4c1819102c6069c0c281650392070c16e8983002605940d38b6b0d5a36a44778dce800b004c4c1801b16fe00840098983131202441ff8b6b0056260c0098695131202445b587230ebe127c5868023000a0b140198c2d130500ce001808f0066004c4c1800d161a2df40ee82430f8a000c50b80530322023c0d38b6b1312008c4dc86950f6e0ffc04289b5017202bc05d80dd0c3e012c5c78049115633bc2798e0d003e139461a817b02ca05244b98ca31c3606d46b0805119f2015a019c0330026000c02985a7013622041d4826703e600a2019c9d90a5623ec02482dd0002004c0068c8f01a61fa41f38d6f034e014c60b8a9106e622ac66e801f02ca04f46b0800e805704c414f80011306004c0b086950ebe014c0018b0303220f9c70382dd17de00cc26781b504a602f40db8c63020100864c18001002600ac010842d161603a405a80af016e0ffc08580031c1a06d427084d5064e)) (q (ReplayFast.packedGroup 3 0x3400780030002004c00481a70016001c0068cf31312014c3f6800507ce00441e780150026260c2668415058e0acc62c8341063e067200ac18b0129000e324899302da000a006c01307d6132c02340038026260c0a181b3035606d4001812104ee1fcc32f89b7098629ac1a840078026260c0a185490006001c01a834d041e002c03e8c930036002424483ff0aba06d4679898900a61fb4002812104ee0cd4067804501a2003460c86d9054e0b1401883b509ca26a440a85f502d5004600989830d5a003c0a181ab036a000c13b805302ce0f9c2668a7111ea062c0bc813f0cea28c4043805f026e29ec62c82b90566) (ReplayFast.packedGroup 0 0x130a0b7400089830026002c0da80071796))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x840000040000040a00000000000000000a0084020000820000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x840000040000040a00000000000000000a0084020000820000084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x840000040000040a00000000000000000a0084020000820000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 53, 59, 77, 86, 91, 101, 103, 173, 175, 182, 206, 230, 235] 0x840000040000040a00000000000000000a0084020000820000084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
