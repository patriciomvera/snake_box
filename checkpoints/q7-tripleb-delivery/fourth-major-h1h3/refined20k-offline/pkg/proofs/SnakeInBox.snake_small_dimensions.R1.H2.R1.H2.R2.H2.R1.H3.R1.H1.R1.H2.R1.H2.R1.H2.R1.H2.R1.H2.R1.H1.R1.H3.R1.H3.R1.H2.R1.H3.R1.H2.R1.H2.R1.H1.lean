import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15e6b5294)) (leaf 0x1722dc4c839)) (.fork (leaf 0xda1a432845) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1b22e44c889) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ee1dc39867) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1de33c5786f)) (.fork (leaf 0x1762b4558a3) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1857032aa)) (leaf 0x1a631461883)) (.fork (leaf 0xe21b435865) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1ca31452865)) (.fork (leaf 0x14227c4c821) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1aa34c62855)) (.fork (leaf 0x15e27c4888f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1e22c456891) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x14f86e)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe21a433865) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17a2844e895) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1a233c64851)) (.fork (leaf 0x10ea1b) (leaf 0x123816))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d479875)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1a232463889)) (.fork (leaf 0x1e61cc29833) (leaf 0x11a804))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1aa2644a893) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x72064)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 49 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 60 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(conC h 6 (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 126, 58] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x164ec2582)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b627c4d88b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x19e31c4784f)) (.fork (leaf 0x1f61ec3983b) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f63cc69873)) (.fork (leaf 0x1622bc5388f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2bd)) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac2782f) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee39c53867)) (.fork (leaf 0x1c629451883) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1b235c698c7)) (.fork (leaf 0x16224446889) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1e62dc59893) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x152874)) (leaf 0x17e2dc5783f)) (.fork (leaf 0xde1b435863) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e639c718a3)) (.fork (leaf 0x17e27c4b81f) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1b6354698c3)) (.fork (leaf 0x15a2444688b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1822c4578ad) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b633c6588b)) (.fork (leaf 0x1ea1d439835) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1da394668ad)) (.fork (leaf 0x1ce2dc53827) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd619431843) (leaf 0x15222414809)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 51 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(start h 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1616bb574)) (leaf 0x17a2ec4d83b)) (.fork (leaf 0x1ca1d432825) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b62744d893) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1de3446788f)) (.fork (leaf 0x1021e43b839) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1f63d479873)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x18bf102ae)) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21bc3584f) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1822844e891) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1ea35462855)) (.fork (leaf 0x19e2bc4780f) (leaf 0x12789e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1762d459893) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1736df2a0)) (leaf 0x1822fc5789f)) (.fork (leaf 0xf21a433849) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1e639c728e3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c234466851)) (.fork (leaf 0x11e23445883) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1d236464889)) (.fork (leaf 0xf21d439865) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23a472869)) (.fork (leaf 0x16e2bc548a7) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1c23646b859)) (.fork (leaf 0x1aa2744a815) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 50 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 62 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 55 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x168eca592)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1be36c6b85f)) (.fork (leaf 0x17a2844e89b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x122814))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1de2c45782f) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1e61d439863) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be35c63897)) (.fork (leaf 0x16625449883) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x7)) (.fork (leaf 0x17a2d459895) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e6f55e8)) (leaf 0x2023045f8b9)) (.fork (leaf 0xde1ac2582b) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b635c69893)) (.fork (leaf 0x19a2b44e88d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1e22c457891) (leaf 0x13ee764ea))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da344668c5)) (.fork (leaf 0x1ea1d432855) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1722c454889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f636c698cb)) (.fork (leaf 0x1422644b889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xba1540e815)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 52 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 58 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x14b866)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1ca1d436865) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x17627c4e89b) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xc658523e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762bc5582b) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1887092ac)) (leaf 0x1a632c61883)) (.fork (leaf 0x1da1b435865) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1822844f821) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ba3646a855)) (.fork (leaf 0x19e27c4788b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb215429845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2d4598a3) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1706d929e)) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x1d21a433865) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023846e8d9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1c2344668c9)) (.fork (leaf 0x19224444809) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e29c4782f) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b232462889)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1161a5) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1b235c6a899)) (.fork (leaf 0x16a2744c895) (leaf 0x12a824))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 50 0 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 61 6 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(inc h 54 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x165ec4586)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1a433827) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c237c6789f)) (.fork (leaf 0x1b62ec4d893) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1de2fc588af) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ae324638c3)) (.fork (leaf 0xde19c2782f) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x108139) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1c62ac51883) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be3646b897)) (.fork (leaf 0x1a22c448889) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023fc60881)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x153876)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0xf61b43582b) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1d239471865)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1e6354698c3)) (.fork (leaf 0x19a2b44688b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822c4578a9) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba334658c5)) (.fork (leaf 0xfa1d432855) (leaf 0x11d88a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1da3345686d)) (.fork (leaf 0x1d22a453889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f63746d89b)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe619431823) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 51 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(bitC h 27 0 3 (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1626bd578)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c23746689d)) (.fork (leaf 0x1b62744d81b) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1ec3986b) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1f63dc79873)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x2b5)) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1de39c71867)) (.fork (leaf 0x10e1a1) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14224447889) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1762dc598a3) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x176ee62a2)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d21a433829) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1e6394718c3)) (.fork (leaf 0x17e2844f897) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x19623c45883) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x19e3346588b)) (.fork (leaf 0xea1cc32855) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1111e9)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1f23646b859)) (.fork (leaf 0x16e2644b893) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x14620c11803)) (.fork (leaf 0x1ee2dc59897) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(prev h 50 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(start h 2 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 56 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14e8ec)) (leaf 0x1822f45a8ad)) (.fork (leaf 0x398370680ce18823026) (leaf 0xea1942a845))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1be36c4f85f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1a233c66891)) (.fork (leaf 0x18622c41803) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15e2ac5382f) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae31c61847)) (.fork (leaf 0xf61cc29833) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1d239c72869)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x16626c49883) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x5602c)) (.fork (leaf 0x17a2e45a895) (leaf 0x14be9028a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x181efc2a8)) (leaf 0x2023045c8a1)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ea3b472865)) (.fork (leaf 0x1c22844f89d) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e635c69853)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x12681c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1da374668c5)) (.fork (leaf 0xf21dc33837) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1de39c678af)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1722644a889) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x13e25c0f817)) (.fork (leaf 0x1822e45b839) (leaf 0x14a8e4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 59 7 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15eeb6294)) (leaf 0x1822e45a8a9)) (.fork (leaf 0x1ca1b434865) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13e2744d893) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe1dc33837) (leaf 0x11f80e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023c4768e9)) (.fork (leaf 0x1762bc558a3) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x15687c)) (leaf 0x19631c61883)) (.fork (leaf 0xfa1b435865) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1c22844f891) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x108153) (leaf 0x2023e4748d9)) (.fork (leaf 0x1e22c456831) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x16f6d729e)) (leaf 0x3783f0600bd1742d04e03c)) (.fork (leaf 0xd219c32849) (leaf 0xd219c32863))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1e234467891)) (.fork (leaf 0x13224444809) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1de2fc578a7) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1d232463889)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d239c64869)) (.fork (leaf 0x1ca2b452825) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1aa2744a893) (leaf 0xeadce252))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x7506a)) (.fork (leaf 0x1ea2e45a835) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 49 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 54 5 (by decide))⟩,(low h 94 [93, 96, 90, 78, 126, 30] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1656c3584)) (leaf 0x1f62ec5583b)) (.fork (leaf 0xee1a433827) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x107131) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x17627c4d81b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x102a03) (leaf 0x121892))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1e638c69873)) (.fork (leaf 0x1622bc5382f) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x63e)) (leaf 0x1ca33462845)) (.fork (leaf 0x1de1bc3582f) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1c629c51883) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1b235c69897)) (.fork (leaf 0x16228448889) (leaf 0x128820))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x17a6ed2a4)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xde1b43582b) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1ce38c51863)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b635469893)) (.fork (leaf 0x15a2744688b) (leaf 0x12589a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1da344668cb)) (.fork (leaf 0xf21d432835) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1da3945686d)) (.fork (leaf 0x1622a453889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1ae27c4b893) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 51 6 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(finish h)⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 57 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x161ebc576)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1b62744d88b) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c4784f)) (.fork (leaf 0xfa1ec3986b) (leaf 0x120810))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x18ff1862e)) (leaf 0x1ca334628c3)) (.fork (leaf 0xfe1bc35867) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x14227448821) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x10d18f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1e62d4598a3) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x151872)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1d21e434867) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ce394718a3)) (.fork (leaf 0x14227c4d897) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1e234466851)) (.fork (leaf 0x13623c45883) (leaf 0x124818))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x19e334658c3)) (.fork (leaf 0xf21d439835) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1d239454869)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1b235c64859)) (.fork (leaf 0x10e195) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11620c05803)) (.fork (leaf 0x1722dc53897) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(prev h 50 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 63 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1696cb594)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1722dc1c837))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1be36c6789f)) (.fork (leaf 0x17a2744d895) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c2344678cd)) (.fork (leaf 0x12622c41803) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15e2ac5388f) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf61dc39853) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x13625c49883) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x4e01c)) (.fork (leaf 0x16a2cc4a835) (leaf 0x149e8c516)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1548f8)) (leaf 0x2023045f8a1)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d239462865)) (.fork (leaf 0x14227c4e891) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1e635c698c3)) (.fork (leaf 0x19a2744680d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1e22c457831) (leaf 0x13f6774ec))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1da374688cd)) (.fork (leaf 0xf21dc39867) (leaf 0x11e80c))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1d22e454889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1f636c6589b)) (.fork (leaf 0x1b22644b889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xea1541a815)) (.fork (leaf 0x1822e45b8a9) (leaf 0x15b6af292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(prev h 52 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x160eba296)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1ca1b432845) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13e2744d81b) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1a233c6384f)) (.fork (leaf 0x104177) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee3d479873)) (.fork (leaf 0x15a2ac4682d) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x15787e)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xfa1b43282d) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1c22844e899) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235462855)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x143856)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1508f0)) (leaf 0x1822fc5b8af)) (.fork (leaf 0xe21a433829) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x720d419825) (leaf 0x202384688a1)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a233464851)) (.fork (leaf 0x19226444809) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b234464889)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e23a472869)) (.fork (leaf 0x16e2a4538a3) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x10aa13) (leaf 0x2402803004003004)) (.fork (leaf 0x16a2944a835) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 50 4 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 62 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(pinD h 55 1 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1686c929a)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ce19c31827) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021fc3785f) (leaf 0xced96242))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1de2c45788f) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1ae33c648c7)) (.fork (leaf 0x108a0f) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b235c63897)) (.fork (leaf 0x12e25449883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x5)) (.fork (leaf 0x1111b3) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17def42a6)) (leaf 0x10d1bf)) (.fork (leaf 0xf61bc35863) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1b635c698c3)) (.fork (leaf 0x19a2744888d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1622bc54831) (leaf 0x13e6754e8))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da3346588d)) (.fork (leaf 0xfa1d42a835) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1121ed)) (.fork (leaf 0x1722a452889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xde13c1780f)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 52 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(conC h 3 (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 24 1 2 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 58 6 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x14c8e8)) (leaf 0x1762cc5583b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b627c4d893) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1ec3583b) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1f63cc718b3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x2b9)) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ce38c63867)) (.fork (leaf 0x15629451883) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1a224447889) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x10ea1b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1776e72a2)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d21a432849) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e639471863)) (.fork (leaf 0x1be2844f81f) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1962ac45883) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b63346588b)) (.fork (leaf 0x1ea1d439865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1c23646a8c9)) (.fork (leaf 0x16e27c4c897) (leaf 0x12b826))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12222408809)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(pinD h 51 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(start h 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 56 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x16c6d129c)) (leaf 0x17a2d45689d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1be35c6785f)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c2344678c9)) (.fork (leaf 0x18624c41803) (leaf 0xd259d338))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1de2fc578ab) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ae33c63847)) (.fork (leaf 0x1e61cc31853) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1e23a473869)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13a2644a893) (leaf 0x1298a2))) (.fork (.fork (leaf 0x109159) (leaf 0x6a054)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14c691520)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1558fa)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea39462865)) (.fork (leaf 0x1822844f899) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e636c69893)) (.fork (leaf 0x15e2444788b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1822c456891) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1dc39837) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1de39c5786f)) (.fork (leaf 0x15e2b45588b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1722844c889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1722dc54839) (leaf 0x15deb4294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 53 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x15e6b5568)) (leaf 0x1f22e45b839)) (.fork (leaf 0xda1a432825) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x620bc16829) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ee1dc39837) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1762b45588b) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x185703604)) (leaf 0x1c631461883)) (.fork (leaf 0xe21b43582d) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1822844f891) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x19e27c4888f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x103153) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1622b448831) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x14f8ee)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xf21a433865) (leaf 0x20238440861))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ba2844e895) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c234467891)) (.fork (leaf 0x112a23) (leaf 0x123896))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17e2bc5388f) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b232463889)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb4561234))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1f23a473869)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x16a2744a893) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x73066)) (.fork (leaf 0x1722d44a835) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 49 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 60 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(conC h 8 (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1656c3298)) (leaf 0x1762ac4d83b)) (.fork (leaf 0xee1bc34867) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2602c02003105c0b014010) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1de37c6784f)) (.fork (leaf 0x1f61ec3583b) (leaf 0x121812))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1f63cc59873)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x2bf)) (leaf 0x1aa33462845)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15629c51883) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1a224446889) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62dc59833) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1528f4)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xf61bc3686b) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e639c71863)) (.fork (leaf 0x1be27c4b81f) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x19a2444688b) (leaf 0x12581a))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622bc56891) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1b633c6584b)) (.fork (leaf 0xf21d432855) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1da3946686d)) (.fork (leaf 0x15229c52889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1f23646a899)) (.fork (leaf 0x16e27c4b893) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xd619431823) (leaf 0x19222424809)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 51 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 32, 8, 88] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(start h 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x161ebc296)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1ca19422825) (leaf 0xde19c17827))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1762744d88b) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1de3446784f)) (.fork (leaf 0x1021e42c839) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x18c7112ae)) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1d239c71867)) (.fork (leaf 0x1c22844e891) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x173ee02a0)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf21a433829) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1ce394718c3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e234466891)) (.fork (leaf 0x13623445883) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf21d439855) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1d239464869)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722dc59897) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 50 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 62 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 55 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1696cb29a)) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1422744d81d) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1a233c668c9)) (.fork (leaf 0x20220438841) (leaf 0x122894))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17e2bc558a7) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1e61d439853) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1a625449883) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x87)) (.fork (leaf 0x16a2cc52895) (leaf 0x149e8c288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x154878)) (leaf 0x2023045f8b1)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ea3a472865)) (.fork (leaf 0x14227c4e899) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b635c69853)) (.fork (leaf 0x15a2744680d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1622bc48831) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a23346288d)) (.fork (leaf 0x1ea1d432835) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1d22c454889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1f636c6989b)) (.fork (leaf 0x1722644b889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13a2540e815)) (.fork (leaf 0x1722dc5a839) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(inc h 52 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x14b8e6)) (leaf 0x1f22e45a899)) (.fork (leaf 0xda19422825) (leaf 0xda19416825))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1b627c4e89b) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1a233c6388f)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x17a2c4568ab) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x188f0a2ac)) (leaf 0x1c634c61883)) (.fork (leaf 0xfa1b43582d) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1822844e899) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b235462895)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16e2d459893) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x150870)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe21a433849) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x2023846c8a1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e2344668c9)) (.fork (leaf 0x15226444809) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1de2bc5382f) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d232462889)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b235c6a859)) (.fork (leaf 0x1aa2744c895) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x10615f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ea2d452895) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 50 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 61 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(pinD h 55 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14d8ea)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1ce1bc33863) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021fc3b83f) (leaf 0xce595242))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e2c45782f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1ce324638c3)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x10a139) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1c62cc51883) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x340580a012223846010) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023f460881)) (.fork (leaf 0x10d1b3) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1538f6)) (leaf 0x37c3f8600bf1742b84f03e)) (.fork (leaf 0xda1ac2582b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1da39471865)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1e635469893)) (.fork (leaf 0x15a2744888d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19a32c6288d)) (.fork (leaf 0xfa1d432835) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1622a452889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x12c828))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822e45b8b5) (leaf 0x149862)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(bitC h 27 0 4 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(bitC h 24 1 0 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x14c868)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0x390360680ca18822024) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x17627c4d893) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x19e32c4784f)) (.fork (leaf 0xfe1ec3983b) (leaf 0xca58d240))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ee3cc71873)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x2b7)) (leaf 0x1aa334648c5)) (.fork (leaf 0x1de1bc35867) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ee39c71867)) (.fork (leaf 0x14e29451883) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x16224447889) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x1762dc59893) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x176ee65ca)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf21a432849) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1e6394718a3)) (.fork (leaf 0x1be2fc5089f) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ae354698c3)) (.fork (leaf 0x15626c45883) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f23dc798d7)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b6334658c3)) (.fork (leaf 0xea1cc32835) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ae2644b893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xce19431843) (leaf 0x18620c21803)) (.fork (leaf 0x16e29c4b837) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(pinD h 51 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(start h 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 56 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x16bed029c)) (leaf 0x1822f45689d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xde19c27847))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1be35c6789f)) (.fork (leaf 0x13a26c4681d) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1a233c66851)) (.fork (leaf 0x14624c41803) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17e2bc5588f) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1e61ec39853) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1e23a4738a9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x129822))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x5702e)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x14c69128a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x15587a)) (leaf 0x202304588a1)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1da39452865)) (.fork (leaf 0x14227c4e821) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e636c698c3)) (.fork (leaf 0x11518d) (leaf 0x12689c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x112a23)) (.fork (leaf 0x1622b454831) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ba3346288d)) (.fork (leaf 0xfe1dc39867) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de39c6786f)) (.fork (leaf 0x1762bc568ab) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1b22644a889) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xd219431845) (leaf 0x4207c0e81b)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x15d6b3294)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 53 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15eeb656a)) (leaf 0x1822e45a899)) (.fork (leaf 0x1ca1a432825) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x620bc16811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13e2744d88b) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11f88e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023c4688b1)) (.fork (leaf 0x1762bc5588b) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1568fc)) (leaf 0x1c631c61883)) (.fork (leaf 0xda1ac3282d) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14227c48821) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba3646a895)) (.fork (leaf 0x15e27c4788b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x16fed829e)) (leaf 0x10e1bd)) (.fork (leaf 0xd219c32829) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x116a2b)) (.fork (leaf 0x13a2544681d) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1a233c48851)) (.fork (leaf 0x15224444809) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17e2bc5382f) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a232462889)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239c54869)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x79072)) (.fork (leaf 0x17a2d44a835) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 49 7 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 54 6 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x165ec4298)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x1ce1dc34867) (leaf 0x17e2bc1f82f))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1b627c4d81b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x104a07) (leaf 0xcd593242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2c45788f) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x19e324638c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x102139) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1662ac51883) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1a228448889) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62ec59893) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x17aeee2a4)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xda1ac3182b) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1d2394718c5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b635469853)) (.fork (leaf 0x19a2744688b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1622bc56831) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a23346588d)) (.fork (leaf 0xf21d42a835) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1722a453889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xe619431843) (leaf 0x13a2340e80d)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 51 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [23, 31, 87, 95] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 57 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1626bd296)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x120890))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f63dc798e3)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x2b3)) (leaf 0x19a31461845)) (.fork (leaf 0xde1ac3384f) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1de39c718a7)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x12223c46889) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1e62d459893) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1518f2)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d21a433849) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1ce39471863)) (.fork (leaf 0x14227c4b88f) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1a233448851)) (.fork (leaf 0x15623c45883) (leaf 0x124898))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ea3545a875)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1d439855) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x16e2bc538a3) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1f23646b899)) (.fork (leaf 0x13e2644b893) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x12620c09803)) (.fork (leaf 0x1722dc4b837) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 50 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(start h 1 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x14e86c)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x20230440841))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ba2744d895) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e2344678cd)) (.fork (leaf 0x14622c41803) (leaf 0xd159b244))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1de2bc558a7) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1e61dc39853) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1d239c728a9)) (.fork (leaf 0x15a29451825) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x16625c49883) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x4f01e)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x14585a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1816fb2a8)) (leaf 0x2023045e8a1)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x17a2d4568a5))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1822844f89d) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e635c69893)) (.fork (leaf 0x19a2b44680d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1822c4568a9) (leaf 0x142854))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ba3446688d)) (.fork (leaf 0xf21dc39837) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1422644a889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1822e45b899) (leaf 0x14a864)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 59 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1616bb296)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1ca1b432825) (leaf 0xea1941a825))) (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1762744d893) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be3446788f)) (.fork (leaf 0x10a177) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1da2b45582d) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1578fe)) (leaf 0x19a324628c3)) (.fork (leaf 0xe21bc35867) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422744c821) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ea3646a855)) (.fork (leaf 0x19e27c4780f) (leaf 0x12781e))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1762d4598a3) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x172ede2a0)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d21c434867) (leaf 0x2023c440871))) (.fork (.fork (leaf 0xea0e41a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c234466891)) (.fork (leaf 0x1922a444809) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1d234464889)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1c23646b899)) (.fork (leaf 0x1aa2d44e895) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x640a813024043084)) (.fork (leaf 0x1ea2d452835) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 50 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 55 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 58] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x168eca29a)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x1ce1dc37867) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422744d895) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021fc2f83f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622bc4782f) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x13625449883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x85)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x17e6f52a6)) (leaf 0x2023045f8bd)) (.fork (leaf 0xde1ac3184b) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ca38c62865)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19a2b44888d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822c457831) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba344668c5)) (.fork (leaf 0xea1942a835) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1d22a452889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1f637c6d89b)) (.fork (leaf 0x13225c4a889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722dc5a899) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 52 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 58 7 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x164ec2298)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ba3546685d)) (.fork (leaf 0x17627c4d88b) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1de33c6384f)) (.fork (leaf 0xf61cc3583b) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1f63cc71873)) (.fork (leaf 0x17e2c4578a7) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2bb)) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ce38c53867)) (.fork (leaf 0x16629451883) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x14224446889) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1121fb)) (.fork (leaf 0x1e62dc598a3) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1776e75cc)) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d21a432829) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e639c718c3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ae35469893)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622bc568a9) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b633c658c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e2bc53827) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1c23646a899)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1322240c809)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(inc h 51 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(start h 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(bitC h 60 1 2 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 56 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x16ced229c)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x17a2744d81d) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e2344678c9)) (.fork (leaf 0x18628c41803) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1de2bc5588f) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x19231c62889)) (.fork (leaf 0x1e61cc31833) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15a2a452825) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x16a2644a893) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x6b056)) (.fork (leaf 0x1722d452835) (leaf 0x14ce9228a)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x184f022aa)) (leaf 0x18e31461883)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ea39452865)) (.fork (leaf 0x1c22844f899) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1aa34c62895)) (.fork (leaf 0x19e2444788b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822c456831) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xee1cc33837) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15e2b45582b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1b22844c889) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f22e45b899) (leaf 0x15deb4566)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 53 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 60 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6fc169419d833a07845328a6114aa2f0426c84c4864f15bc49c8902864b193c5da4323944628b45e9431b938a0c6a190ca0b140a2f4a18fcbc316be22c455f8aa4863b0c0c4cc831b9392079a18cc6d914c21ab218bc75b18fe1d52188c4ff0a021f8a187c12102460792185cb571692132a184c3e514ba2f02181cbbd132a07244cc42ff86fa0dec0ef42fd894611f2167d095214908f611e8ee6859308f477242c5847a3b8a161c23d1dc10b0611e8ede83fb07f46fb42bd83fa37d215dc1fd1be50ae60fe8df0856f07f46f74203840637a215ac2031bcd0ac61018de4855f080c6f142a784063782103c2071b8d0a861038dc4853b081c6e1429b840e3702146c2071b7d0a260058db6850f08646af428584323572141c2191ab50a0610c8d5884ff085c6a8427d841234ea13dc2091a7108461088d2884eb084469342138426346a111c2131a3108166858223040a33f2137c22319f109b65d785d283072ec40c14169975a05a2052cbb1014902665d6809880932eb4024425f93f232844fe425b9692173c3e8425997862da445d8aa284af25bc51589f684a71d6c6308758849f1b4c3ac424d8ebe1aec38c42439782227455a8a88847f227455a88d2823304645db423d9db6000476e422f8fd61fb43f787f103ce253c4a98bd2842b0c5436e87de841f022403f420d9a6234cc04bc5d1012e2ef2103cdbb03de36f2101cddd1bbe1b7a100cdc9181a372a0ffcdf91bf606b60d68bb90dfd07f66f581f31bd9041e6d38da51af230146bd400b801636846c8400b845e041c10c8d61042e354c10a8d3f042234bc10081ff0406081c10681fd0016428c8508cbe8017002c66641fd83fa336a106c20d19c9081e1038cf28407080c68141ff83fe344a100c20f1a41041e10c8217041208441098d751aee358c6b28d5f1a9e35446a08d3b1a52346c0838205040233ec67e8cf719d6038c67441079a1634140838bb6845f086410b82091b1636346bc8d7b044a35c46af8d511a7234c45f98d32844b35ec6bc8d6317fe3592111c22319ce07ac6744223840233aa10ccd5503e2355a10bc209042a34f2104c2170432082410282011a1a343c6838cfb19fa33dc67580df19d108661098d1c842f08446954215842a084c1078d1e842b084469642139a2a000c68b42119a4607b4692420f83fe082468841ff840607fc6804203840e080c6784207841a081c671420d841a083c850909f1979083e0058cca841b07f466c420983fe081467f41ff840607fc6774203840e080c6704207840e082484f909d197508260058cc8840f07f466b420583fe080467641ff840607fc66f42038406081484e909b197108160058cc6840707f466a420183fe337410082032132425c65a42038016330a100c1fd19a107fe0ff82012136426465b4201801633120ffccd303fb2ec4667400b975a3302004c00918aa002a0fdc00918a6002a0fcc00918a2002a0fbc009189e002a0fac0091886002a003c009186e002a002c00517c6001a0f9c00517c2001a0f8c00517be001a001c00517ba001a000c00117b6000a0f7c00117b2000a0f6c00117ae000a0f5c00117aa000a0f3cbb3175e2f3a0f2cbb1175a2f320f0cbaf17662f2a0efcbad17622f220eec00b175600220ecc00b175200220ebcb83001507565be800a83a7293400541d191a2001a0e7c8cf000d073646680068397232c00341c99192001a0dcc8c7000d06d646280068363230c00341a19182001a0cfc8bf000d067644580028337222400141999106000a0cbc8810005065643f8002832721e4005419190ee002a0c7c6f5000d0636379800683171bc400341898dde001a0c2c6ed000d0606375800682ff1ba4003417d8dce001a0bbc6e5000d05d6371800682e71a7c00141718d36000a0b5c601000d05462ff8006829f17f4003414d8bf6001a0a5c5f9000d05262fb8006828f17d400341418be6001a09fc5f1000d04f62f78006827716dc00141398b6a000a09bc5b3000504ae2d88002822f16bc00141138b5a000a088c5a9000d043e2d380068217169400341098b46001a082c59f000d040e2ce80068203166c00340ff8b32001a07ec597000d03ee2ad800281ef155c00140f58aaa000a071c5530005037e2a8800281a7001c2a78004819b001c2a680048187001c2a580048183001c2a48004817f001c2a38004817b001c2a280048177000c29f80008173000c29e8000816f000c29d8000816b000c29c80008167000c29b80008163000c29a8000815f14bc00440ad8a560022055c5130011029e288800881470f4c004407d87a2002203dc3cf001101e61ac800480ef0d54002407586a60012039c34d000901c61a5800480df0cdc000406d86660002035c331000101a6195800080cf0ca4000406586420022031c31f001101860cd800480bf0664002405b832e001202bc1950009014e0c9800480a30524000404f81860012026c0bd000900e605d8004806f02dc002403581660012019c06b000900c60348004805f019c002402d80c20012015c037000100a60198000804f00c40004025805e0002011c02d000100860028029000d007e0028025000d00760028023000d006e0028021000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x11b2052c029004e00fc5dc80a5178a0dfa052c03f004e009401e8bb502e62ee41e78025004600f4020802f007e043408c8369176a284c283800303d602940128023007a0104017803f021a04641e48bb5142619241b484550a0e218400181eb001a235c1bc8901126609441e886d70da207841d68197032a0fea052c0a51789142e1bf8bc481372f0c36e809a89e73dcc7c4424ba0c213cc83140a5976a192c30888610c92115405286d70da207841d68197032a0fea052cbb907922ed43258611070e2f041ef80a5177a136432488d7120224cc12887e70fbe2efc1258b790995141e5fb8bb68a0b3f7c0fa8fe089bb41b426e4173807a010401f8359177102961e480a506c2078436b81730fcd140e19588d7120113e662084ca89d70f7c26244e78c2e2e5446b89fa83f307e483c44dd83f241da25ec6f90db20d3225ccb8f174d12d61ec83d28957072c0e788fc87972ee439087350e2909c62e183ca82e3059c0b886b507a22f04113827109de0992254c2d718560b4a24fc341093d129e5b586d51545129622a81e7113a2f04251c3d708e5127e4528bc083032ee438a81810e2510ee21d8bb889272f0c5528cb315510e6e0a6839a88df062c0c2871087370e6c0f3444f889e2ee2211cbbf08461e7c1a7445796d2115a21dc18d03121c42086c03f007a01040138029004a2edc086843b178a147c5da8a1308de08d4169446f97720dfc5da88350df60f2438a8181176a20d4236439b8736073447e446d8c2e235c326890102920caa234cbbf0b7a04dc0f388ad1379119e3c786ac88772edc0868bc5007e2ee401e8041004e009428f8359046a0b4a1e9c4ff07090f1e5ba843a830f12b40c3438183f23aac7538ebd1d763b2c7648ed91dae08f41648ef71dea3c147818f131e223c847518f1f1e663ae47978e9f1e8e3b1c7a18eb51eba3b547ac8ec5058a3dd47698ef31f120b0c7808f9f1dde3c3c7d98eff1e3a3f0c7868f2b1fa23c6c79f8fdd1e4e3d547f48f3b1ee23fd47a88f85200a3db47cd90171f023ebc8138f971f7e40cc7d58fcf207e3eec7ed90491f9a3f9c8298fd91fe63f948008ff120263ff4811900f205e407c81e902d208e40ec828904520be413c833905b07010e6e0a6839a876b2efc5e183c711762da41da83d288cb1d843b28bd288c307dc2304463a036112480e44618902110424784ae88b72c042394459925e31844964457917626d222ac8ff193a23f2229c9d717a507e683981f920e9006600c8bb688a31b745514423977e0fbc5b68422889f05d40bb8710889b1b5c1f7444b8f4e1e940f0443f96d610ee36e87dc87df25dc1f74437926e2b74480417d977e25bc1a78b6d06a21f8c0be81e683ab0f443ee81d516ce2f4a216c7a10f3e07821c0d06f20ca0e02215d03715d240e2211c7dd136a1e843cf88b303c1006600c8bc4881b1844325440982e605c43f340198032147a202c449074d0f4e1e98bbe87fb235c1bb401980320da401e8bb5012e00fc5dc80410006009c014802503d60dfc509835911ae0f3c47f864b0c92184436b86d103c20eb40cb819507f72efc51589bc87f3090416943ef92ea07821e9c6d916d222ec0f0897513690e4e480839307910f463f38c8d0fbd0f3e42183b1846a0b521bfcae115d22f041ef847484a3053c0c281e6833b1d446418752814b2ed432483c9029e061419580a4815324d449b8bd2814b079c44d88fc81332354449809911fd026e5e18b6b15f21f743d0879f065a078445a8aa281332ba4446830908e900661e783b106d200f45da8097007e2ee4020801b004e00940068bbf014a02a400c809b01322fd40ce83cf177e0ec401e8bb504a2148c5098a2b07a509465df8b6d06d2009c01281eb04a221841a787a10f3e07844ba8a2b07a1067628f823504a20b54430830d1086284c32586490c2228ac5df803f1772000c0f5819d07d6132c2628b7906fe1f7c1a883d1029e079c0f0875f0df2094a0cecbbf03d62f0c5ba88bb15f226d4551897303390f4e5df896f11ae28021e8cbbf116626d2128c2d304a20b5a1e7c51f17ee0ec40138025044e0b4a1e5cbb907921acc35d81e103ce236c44788fe87932ee43898c830e210f1e5df8bc315f222ec5b48383076b25dc4da43b1807a010401f8bb9176a025c1ac43ad82a20cac0f381c911f90eae4598924874f106c61c841c86af2ba41ab8c4908e90e161168384873707240f3439983a2079a1cbc927193a24921accbb5106a0d621c9c18506550d5e5708ae906ae2f021c8c8a116862a121c6cc79070d0c7618e8bbc870f1ad40f088d5112a23fa1c2c4db09950e0e5e1832d04b10e0683c906d210241dc845907f2126422484882ce86f325f43d086110b750dde4b78a2b14010dd63ce8b6b0fb90dae4bd81e082cf059c3628bc086d317b45df4367861a0b721b1c79d069d0d8646a835b912623fa1accbb51426185c325435787ae11e21aac1e7065622b449640579782105c20f8057088a07921a9cbb90ade1d8c38d4351936a06c44dd434f96da1f721a6c1ef0f2a1acc356434b85d208d416c4349844e0b721a1c9bd193626ea19dcbbf16d225744da43378df20c6219acb8b167e2b9c5d1433380122e3c57a8b63174d0cc64948c9912590cbe5da809305d203aa196ca5f14c20782195c9391266079a194c51f048e) (ReplayFast.packedGroup 6 0x78208fc97b11b627e208ec61112fa27e2086c7fb0fea2f4a061c32b03ce223c482409994622efa03ec96f177d008e4ed89d503cd00763ff8bd2803300bc011802500320074013407b93722efa020c32b120100fe71b8e4c807b3a1414c8e8680672f0c36d850c804f04745db401d803200fc5dc803d176a00bc01980310082000c0138029004600940f5801d0a16284c08683c900f60f440c086bb0d7a1bec5e084a9178a136c11a83df09962efc5bc823508de113c0618bb5176e0dfc18a84a30fbe04ec0f087a90f561eb42a085430baa1a645cf807d012e0d84136407d83362ed43248a3111b6280448081d30d2e07640ee8b9a80f70dfc5dc8bb5021a284c5db811f1772142c1e4814b04a22ee4285839b177e0f245da8099147a0e4c1c08bbd08aa025c05781e1070e1acc35b8bc1178a0f6423084d90682106420b8443090a09c45e8807b00fa0e7a0a5c50b176a1924125864b10c20e140a5813f081218440f043858a160cac46b89008703044c234427180c60194130425187362efc22a8a3d111e094409e81e684972efc22a824b147a09c21b9cbc507d6125c1fd4363933a2ef21abcafd08d90cde1ef8384861322ec57c839684e3223c138825084ff2f141f5849907f5066e0cb819b11fd09f64df8c6d137909465df88b3032e26f204ccbbf17862dd451e84551176026412589b70bc2179c0f381e10956227436d8aa517822bec236424b976a0e6c1d6864881332efc447819703ce17844da401d83d60ed45df80250052009c020803f007a2ed4128802f004600645db811f10c20c242f38bb9066e0d5c1e881e111660f3c28281eb076a09443688bbf16da00940148027008200fc01e8bb5005e008c00c8bb7023e218418485e717720cdc1ab836306e6402c51e8fd5178a407473880311c62381c6fc8da50512081c6b18d05040a084c108827d04fe0a1c6b88d791b0e083469b8d4d050a35b46c18d9f1b660a846ed820303fa381470c8cf704de342411182751a6a35241418d691afe366c6d7829d1bb20ad415e8e031c2a38bc7218d411a8a0a046b38d7d1b2e36ac14d8dd505620aec7008e111c5a38fc72d8d911b2636a41468dd1055e0ae46ff8e0d1c5238ec72b8e6f1d023b04057908d20d63e343af907b08563c8c0198f4b003e3c1c00e8f1500223bec252879d0f3e1e343d187d3085a3a6c1f78e5d1c8e0b5474386f70a020c047348e5110860bac74b86bf0d7a38747668e7d1cca3ac48428bc11ff2388c7498e7907ae118412584371c6e40ac7478feb08b63cdc72690431cc239d474584e500f601f47db8fc71f46284c22a8099112e0e02272cbc107ae2f4422184e50832225c5098454894b07ac1da82510da22efc5b680250052009c020803f007a2ed4017802300322edc08f88610612179c5dc833706ae28f4057875f09461f9441d8841030a1fec38b85010df2078446a84a515e62bfc5e980a914322402252c8d506ae1d4c252891514262402252c8d5125e12e405444238c2225f44ff43d197721d7c37c86af0e2d0dce19688bb15f22aba1b1cbb90876063c41a88430fca1e8c16a433796da1b44013802903d62f0c1968337085a22dc1e88aa3156e0dca19bcbc316da1b440f5800f0fca06140c7833706c50dce57e846d17810d8e1e888b703c10c265b686d117721f743ef83630f421e8c2168185031e0b5442183c906ae2f0c45b83d084a30ed400c803f177200bc00180270052008c01281eb176e047c430825115d20d5c5e2847508ee2f0c1848afd0dba2dac5558aa3036a079c5df85e1094a0d3a128c3b5177e009c0178025004600f45da8041003207ac0148003176e047c4308bc5147a094421185e103ce0cac456837311ae1162252c8b70859053e2de837882972ed40a7814b0c91113650984e687033ba47bc838086e70dcc50984a488472efc281844d084509465df809b0bce0942286cbc316d60cb4283caa719322aaa237c46f1771140e5df8b6d06a226ec4da81e7116605ac21687e28a032edc186811e89472ee4227846f0fc911ce35a86ac88db2f142398c4708ed10de5e2849709450fee2398bc487a32f0c5b4832d154d0f3e82581f720990ed60128019005e008c1bf4399985e0b521bfcbb7060e047a1abc357178909c609f81e684a32efc5e183b515f222ec5b4832d07062ab436c86d307de26fc0eac147073105ce46b89fe82e3406c80e8ac5158e079a095c11f176d043641a83ce814b079c44d899c8033029401f8027004a00f402080191772000c01481eb021a029401f8bb9008200f40138029004a09c4285410d8a160da45da8a131772115408684a910c20e4c5de88d702562ed450988d7120224d45dc8437021a12a4430836902e220ec421884105aa08dc0ea86d10656052c23687e282e30da45da810d095221845dc8a1308aa0f240b98251177a235c480837f07a205c4368839b065616f40f0897b032a0fea095c3cf07920dfc11a84df0a0e2f0c09586d70da20e6c28185bd03c2065c0ca83fa82571f9c3ef812b0a020e1c26583d91781141e36e87df16ea2efa236cb5d16ce02a21c9c4551772172c2e28361113609440f381e10ebe1be438b437f82960e4a128c4550b960942138c10d09522fdc5db42518b8a0d8444d81e10d5e079a0b9ca130b9209c2086cbb514262ee441a86fb0302))) (q (ReplayFast.packedGroup 6 0xf3c82742c9859202647ee42c98a0a3fa2162c2c501323f6a162c5051fcd0b0e16180991fad0b0e2828fe285770aec161852b1e090b0e29a8f12857714cc79042b985720aec2958f02857714d478842b98a663c7a158c2b1057214ac78042b98a6a3c3a158c5331e390abe15782b10a563bfa158c5351e190abe2998f1a847b08f4157853b1d950abe29b8ed885370b2414d853b1d910a6e29b8ed685030b14140853b1d8d0a0629b8ed484eb0b0c13a853b1d8909d629b8ed284df09bc15d82131ba60ac2137c1ff1c01088e11182b9055e0a6c6e7422383fe37fa106c2810a3a083413a822304de14e21f8c573008e2ed21f2c3f117860f9452b8bc08bc7410414490428bbf28f45df439398ca0e4a234c1ed014211a22eec2e702c609a22ebc00111be22d444645d583560822281c75f0a0501fe0f6808700fd12e60f680c7014201fa239c1ef08e5057e5e0844702bd0de60f683788013002425c424d849a2ee210ac307042912ae1748348847f001411f431983de0c62141c1cb039e0a0c25545d385aa307416c45d1899a30cc263435186a22efa1d3c3a7178112f653084bc818b07c4062443388662f0a003c00710f9172638d8bb887430e845de45c1800222322deca87178116ee5528bc28b732ab45e145b7954e2f0a2dac00511a516ce5518bc28b632aac5e1452983f614a2075c0eb176916be3258bb48b5b19245da45ab8c9a2ed22d4c99b1779169e4db8bbe8b4b26fc5df45a3932e2ef2199ca330665060e36f81828673000419c45a193322ef22cfc0030b5516760fa8a4e882f105c5e0415383de054a1cfc39f17790e8e1d18bbc874b0e945de43a987522ef21eac1f507a9166e0f986f6895f07b403f40e581ca2ed2077c0ef1769039e0738bb481d303a45da40ed81da2ed201dc1eb0075107e20f8bc0882b10545e0441b88362f0220cc4191781107620e8bc0886b10d45e1443d887a2f0a21cc439178507de0fb84ae83d307a45dc447b88f62f1223ac475178911e623c8bc488ef11dc5e2459983de1ab223ec47d1789165e5448bc08b2b2a2c5e045938e2e2ee22c7c7111771163638c8bb88b131c4c5dc458783f62e8a2c1c9bb177d16064da8bbe8af700245d3457995062f0208ac115176d0d0e1a18bbe8aef07b42dd429d97721d9456e87168507327c4814047808e15dc5dc4213853a0a0c6d781071b622edc6c88d951afe084c6b180d91ac90a0e1418d908ad7089c2b0c30705bd157e7d180231f49078e0f18bb88abb283430b825e8ab70d741af81de86772efc45d833a8ab327dc64f89fc8aaf38c43b38e3287230e445e0455587c6077a08dc11b176d154e0f588d90b16157a127c75f049d15464ef89e317a514e629c8d0885070a0c6cc452f8a5e419a2a7c52f20c908361068d348a3b14746a2454d977a228450f899484d7099c607826a8a9722844ce454982c2018413445479d0a1fcc7434545978a121c14483d708f5150e7d189cb1f49150674287f91d0d14fe47189f88a7b1dcc10f81e7000a079229dcec1042e3afa278ce931d0a30d4743449b9e9624ec7a64315976a039c5fd80e485132bec24d8bc2850b24b41988439117a2efa13dc32b09e2079a112c9c713862f4a10cc56911fd085e18a8bb684130bb416a420785da0b54101c249048e077a100c6dd0ea107f60d582d482cf0ecc4e58bbc82cb07ac2af40f382ca059c5dc40db8daa1fb43f0400b840214ec0fe82030422376c103828504f6002c1048217043236dc6dc822501e635946b18da71b4a34c469980db0c5e2ed2079cd391aa20a246b18da51a8203cc5db42899abe352c6ae8d731b0e36446ce427b84f635b414481071b050a161448107050a361c6cf800b1b7114ee0ff8e048403386c70c853b1c0e0804704453b8422375c15a82bd054307fc7014211854214ec1418d9f04220a146c4453b9b6a0a0c6cc8d90850708446c28d83044a084e1028d688423081413d8d6e840b0a0c29d853d0422084c29c82048a7b083469b453b8a3a351a29ccd050b22341a29bcecd000e3b3a29acf07000a3c22299cf1511c63c5a04ccfd501323f4a298c531178240e457190368a6340dc13690388a5f418c27090608a5b42140fd9086850f4234004908e850b09ec6b982870a3a085c6a7427b850a14b4106827a8a5b14746a5420d9a6208345da80951a6514ae5df8ef9117a3bea293c19b03c2237c4fb45258dba214c3f2451d9a820da46a145199b4a369c289c6950d1e079a1bac6dd10a60dd2288c8dd1426159c47f450d8ae2284c22a45038da61d5a280cbc1036a067c54144f19136241a273c901120e15bc0cf81e689cb1fbc3f6832a89c717243e844a593262ef2251c7151771122645d89be88df19445da4469845601fa227cbc1090e0f8420b4445883210ae222844703c9102606780d103bd0fbe1fb83f503bd0ed6241848b17a10eb65de88a11412258c5a1839687372ef44cc8c9513350e5e4ca8bbc870f13641ef84ce870b2a145e04381977e26fc0ea89b486ff0a540f2436b8126039a1b0d01b157240721a0c9ff18ea280214cc26517de09a2138c4f1068229f420c426d89122f120afc15f074d09465e2847b187a11d2125cb9512fa18a44fb41dd977a0edc2718341073d074e3c0877d17a5066e4be836a8033006428f8bc482971e6c3cc813b91b6) (q (ReplayFast.packedGroup 6 0x38c43bd8e328edb20f412d475da0362b5480e402f81d600bc073420b9c62082c719444388862efa3a8cffd201d1d3e40081e684030a8415e410184021b74080474d9cba39920c5c6d10eb2062c3f3474b8da21f940c587588e93058c131474582462eda3a1ce8510023a1a3a0c16308391cfe1b1814d072d1cf644985c08e770c0418984408e73228c34e4737977e247c57982250b491cd6118823303bd1cce4948c9712551cc62b78ae90d8d1cbe7bc8f808e5b2f0c80584630c76404c81186cc8e4f3ba424f8eea8dd31ba45df47259f8e19547e4471b9dd2228c77544438bc2160c0b587e28883110c22047198b4a051c2c042e585de0b945e846af8d5e1662080c1010eb11c2e3f5870a8e2f079c13d889b0e2b316c48247138fda1a02388c59903c11c365db830d02291c2e3f88bd28e133e6c7d746ff8222040c3ad4081810212ba37bcfaf1f7d1bd62f381e08de70c34378c1b705a51bbe24b847c8ddb2efc45685a5039a24ba374c6e90636160a1fcc30707f11bae19581e7115a24ba374cbbf18da178435446e7913a240a372cae1064d1b8e80990228dc3059c0f246cd8c8614740fc85fb0542137415e444188822f42364c7ef03cd197e37c86fd03c1139e32f8bc488b724e405e80bf08b216144948bc51602116c23e81ab17722ba427346c79202324448146c5978a126434446bf91de116235bc5cd133d1ab63f785e10fc51aae00082028d532efc18d81e7115a1692353cbb50ada2404342810f18c611ba352c2d318320b62351c56f1202044425145638ac60592350c6d10fda1f9234fc18f02fe1f9234ec8ff0212241a052cbbd063a0c6c2e680a48d370c6c0f3889b0b511a665e281ab0d2f2f1424382508d2708d4348c4df09891a3e5de88a116aa0e5a346c57115c223fa345cbb5143a15c45da85cf107a16ba344cbc5036e0fea343c8350c991a1608781090b5515365de8b550a991a0e14484a112491a0636a87e48cff20bc326c6fb1051051619587fb0c99050e0a2814317a119f657c82008cf7159c0b246798e0e1c140f04677834e077a283c507178519d6381870103c119ce2b481648ce30f741ed81de8cdf2ef42e38b550cdb2ef445083348cd7079c19588af125d19a62ca81cb0709199e5298a5503c1199644a85c08cc7224c2eb4661956a2adc0f34097812e2ed232fc475183e11f22aac3e10aa90dae5da82f306d5197626f823b0991196e5de84df01160e8232cc33d0671195e04983a08cab0f0c50f8bbc8ca731645da8047142a2824073865181262ef2327ca5914b60782326c0a90fea0caa325ca590c9322cc2e04335977a28241cb41fb942207ec41f83348c8f2ed40778bf101d119167fd90108c033fec80642c39fde3f2c16145f79f4e3ee22facf7d1f3117ce7be8f928be33d447b3427584ea3cea2f7cf271e7514de7938f408a6714dc29945ed9d163a7a2f5ce8b1d4917a62568e748bcb398473a45d99cc239ea15bc2b71c9907fe0ff8e288ae73834714453d83fe388a29dce0d1c4514d629a85f71f5114d629585f51f2914ae29585f31efd14ae16085f11ed10b06157853b1ea50abe13a85351e7909d62958275055e0b04778452b8a563ca213ac53104ea17bc75b45318a5e17b4750452f8a5a17ac746452d895a17a473b44ad895a179473144ad856e15cc72742b7854e0adc71c42a783fe0a9c712420f83da004c17f820e83ff0a340ff8e0e88cf1db410d853c879b1c1452a81ef0db21ae42334033816e02cc019414f83da17640a743bd879a0ef20b6c4ad02d9012e256804a840b08143004223840a365411185311b590a36102828d0a5a365a1e7c3cf0a5d17e62fc852e8bfb0f3c2fe46438bf217f2320d019205118fe80b90288c7b4064813463ba02e409a31ccff5200d18de7fa90048c6b3f0c16446339f423ed2317cf9f1f69189e7d08fb28c4b3e7c7d946239ee63e2a310cf471eb9187e7a48f5c8c3b3d247af461b85763cca11eceab04791866756823c8c1b3a0c74b460b9d023a5a304ce831d31181e72c8e6c8c0b396c737400b80163912301c00b1c8518066ca828c840b18041028d6a8c03359c6c04287a0fa0a1a15ed07b050d0ad683e9080854341ec8404211842238b2137c2111c55002e108800b1c5d084e1378e108423180415082bd056a084c1088dd88c0309bc70b45ff84de384a143d07f050d07e683781f88a5f417c29745fda0ba14ba2a7d05b0a9d17ee82c854e879f40d41e745f9a0660f3a29cd0310a71147681785388a0b40b428e42c99fa20b22162cfcf058902667e6850501323f62282c5051fc917de7c885f59ef617ce7b285f19e9e14ee79c85358a563c9215dcef705750ae677a82b885633bcc15845339dde0aba295c2c10a6614d4776852b1df914d629a8f0a8a6714cc78c423d9d7a08f214dcebb05350a0675c82808a6f3ad413a42c18bde0b0429b8eb30a763b0a29bc5371da117be74e85ed9d1217ae73985e99cbe179672585739c6a0ade71082a783fe382a146cdab044507fe29881ff056e0a9c6e68da9051907fe0ff8dfc8a63364c296cd671af9083667b820c859f33d41064287859e0a1c296908a850f0a1c84942cf859e14c429690888a630a1c84843cf879e4124298903e879f0f3c82945398a72411c298903c8a730f3c828451d8a3a4114298903a8a3b) (ReplayFast.packedGroup 6 0x3b45fe80e487cf0f9c1f481de8ba32de45b685d107b1257e06a80d703bd255e450868c8bc7178c31b495586c22f0a105c2a7056e00fc1058e1c929b25345df8543177900de5db811b17d604aa01ac035006e099a4a8cfab129f21f47dd80988a7f282429f404d809a013c13347a38ec61e8a3ccc79b0f3207824a6cfa307723e924a2cda71b4a04b45db4943925a15645158bbe8def3e6c37b82c4927f118c0b88bc2927b3d2c61f8f4c8bef17dc161492d92e62efa09dc8dd027524ae2f088010fc71f8c63e87e091f318442e1878b11f124a60d281a903bd21d643a8bb4924f2ee42b888430b112486131803904d1247e73885471cf23a3a42dcbb90ae2216a48ed0230a39246612b8c7106ed245e5008c7113ed244e014873486ff0a4c1bf4911976a032c197490f8ebe1b443ac490ba0d62de483449078bce1e841a748fd92da25c40f048f992e2179c2bb45419d0a3a1c2a0880317a51bc624286f089e33a542788e711cf1159616d8bfd05a501f62ef807d0ab105962c586fd0aca0592479c2230e86079a2a9c6fd0aa523b65da8a130ae216aa34ec32d0d39194604a835914121942474c0c70192077a457c44908ba2f0c0f28ac5115d20ce43d90008b0f20cc56f858691cb047c4fc88dd0895234e2e581e691a3121c5dc48cf8c5618a40f048cd8fea116219ac093012a0cd2465c3690b01232650a8a090749231e0798578918b28ac2c048c396da2cca1d4cbbd07522fc41d148c1867e07922dbcbc30b7231fc2db40978d76079a04ac095012d22fe3ce8b6b166522e602a8026915f000c0f348ab916e1702453cb451665149e12b8a2b11c2149a452ca2b0611228e0ab889f85e6098a44bc15b082d223e46d8664911b2be412c448994561222445ca1514120e82444c1e1065a22dc443c8db0b8118b630b862d043e03ba442c2170fc90d665da857106b11d16528869d96d22cca10fc6170e8a2ed20e6c9070d3a07340f3421b9c6238cc10d821f03c9220e46b8a1313f52206131805304cd0496092812717a105be0b7815289d71364275465d91020fdc32e83ee9103137c26584cd04720bfa32ec2ff0cb90f0e1e188d706810a36083828d0ff6363a42ec4db0f511f6e26f83a08fb328542ef8a008f2f193c332472d977a2d243ed46cd893e180c2e04641977a1f642d142cf8c820b3c3cb464197820b3c80a864110ba1b32392c2cf0e5918d616786cc8bf30b3c2fc45e38e4a18d2161c5e30e4a0b0a282c2cf0a09026639280988bff15d42ff45338e3614ca158c71b056114be2ba820d0a5e3a9215cc71b0571186e38d861a84df15d413742138aea084a0ffc20d0aea07fa108c575042114ae106871b0aea14ac7c942af8aea1c6c10682ae84eb08342ba871b04e917a62ba820d0bd114b62ba820d0a590b0610685750e360b047b3453d841a15d429e45318aea0834298487f841a15d42978e9e856f15d410682b6854f15d410682a6851b15d4106828c820f15d41068106895b15d410684ad1cf5181e00586068c0b002c3024643859e190a1e7c2cf079d17f616785fc8a730b3c29c451d859e147231cc5e30c7118de2f18636858b1c9416242c98e4a3f14164487d8bc63fc243dc5e31fe5127e451849f177905ee0bd815289570c1c255487997820794215833f083100c60f1803103d121de0df81c103bd11e623c8c2108f921d60768be501d521ce45a873c90e3168c64885a090df01d40f2486d9772172463c84a290d72f1425081bb07f521a674282a31d0d219e5de809309de0e7a432c5e100f5218e17485d290c32dac36e87e4827f2efc4e4813f0b052176811902506c2402c807485b907a162242bd01b100e407242ac30701960b62428c20d0aea0a9c01f855688ef11d46248476909f28ac5014847976a03a45f780ec8e9313bc3a44845859e40543ca86410bfa14740fc85fb09ba211a3c0c7df190e1f72301c8d511b20782005c5750c061e0470e8727108a002a3c0c26f00151c9e1058e068bc72f147f583e51fd915d66e480f31b950b3e2f18bc4841b08343c08bb50aea0b3a38dc71b0e4e2ef2392cfc91f8e1c945108bb4908f420c14348458426084234dc69b1779205e24b847e902b155c704480b892e10ca404cbb90086121c0b181e2900f2b5456981e6900b0efc1e08bd08fff223c45585c08ff7369c0948da4836b06d42d847f99782227448381cf0af11ce608b80e303c1016650487388077016401d41c98392067c2d247f5839a06842d2403b808600ea3edcbbd1146173c1cb47d998ca0d8a3ebc49908fd1f4e48289070aea1f2c0f147d191762aba3e7c1b7061a12a23e5cae30f951f365dc8ae10d860f223e5c26d17811f2619e87c6837324040dc88fe8f8f0d1c19c47c5839a068403d47c180f20ee40f24109821e04242d641b5836a16ca3dec2ed03560b5a3dacbc503561ece24384748f5f1d7c368875a8dcf0cac37381e680bf017c0f247ad8ebe1b44129471786561c5a3d5c32b03ce227448347158e2a241a398c9390e611ea627f84ce849b2ee43af86bb049a316c2e446f189022f42182c3050de11e8e3af81e6828f160437685a5028e079a3cbd0150c821b343cad023204a118c804900e8e93024c3a44785a01e407a111ce850ffa3a1a102c4e90a51041e102810704451e06167804704191dfe7958f3e8ef7)))) (q (q (ReplayFast.packedGroup 6 0x197c1fe8b1f16322c8c7bb8fb70b9a0a3436180f30d76105c3988716851b0c2c1c9845b0e721aa45db8d910ebe0a34570859285fb0ba413180f305fa2ef44508ae106c611544e483930e710bf609e839108b60bf45db4391978a28245df8a2b11ae0d040b982f90baa2ee432f83fd163e2c645918fb707261aa43af8bb71b220a3209ecbbf139204f42c1430b977a171c32f830b14122f141c886ed05fa2eda376cbbd0b8e197c2e680a50ebe09343dc86ed0ebe197c25e86d303c2166c2b48ab7158e164c3e5841e8ddb2f0c34184970dbe10f42cd880708922f021c8cbc5060606ac3da8bc308ea2f043e583908c0b406c80e8ac7115d16865a1874486072f143778c1b06e506161bd84bb00da01bc1d68bc10f6a0dec1d685b9177a282414b84b70966130425d8bbf12e63ddc034806b00da01bc0008bb91456235c1fe831d06822c445918b191af6168418189c90f46181407984170e621aa40c28bb68c0b28245df8a2b11ae0d040b982f907fa2c7c58c8b2317722f147db8393176e364414681ad05d21832146c87b1c8e358c7038bb90aae38741098e271c763944146853b007e399c3fd84ad1e463a6c1378e551cd639fc2788ea7053621f47fc8bc120562f145df890b0dda2f0c80584630c0a1a0c36f825305d2278a302c87b1f1a2efc2a18f631e4609bc72a86050426389c71d8e511cd6182411e861b0936187c27986250bc618ec79b845b1e861aa47ac8f6f1f0a3e6c7d789771066404c811851d079e07e410084dd0a9e141480f900f1ffa253c7d58f971f023dac7aa8f3f1e560a0475182231d1d0e4e37c86cb0726116c38b49e98f2e1e9446746ed81962f14376828918fe11f43e585930b1a038c17a81e110aa0b6410b89068ddb2ee437682f50eb3172462d858c8ddb032c16c82170dba1d6217ec0cb17722f143b1856f06a6164c17a87cb05b21bbc17e821702022f0a0c2c0cb02ea06144f4834b042e2db43f245b9863a2ed2219c0c1019a1a6a1c9c3190b7216621c8ca5107210c761bd8bbd14122f142608bbf12e60ff40b982f914362efc4b9837b177a28240b98615000228ac46b842303c20ff458f8b1916462c445e284b7097601ac036806f0cbe1b2c18e8bbf0dbe1b64341843308b60a243768688863b2efc1bd8bbd14120ff45918b1f12e605cc30a80011456235c21181e10cbe1b2c2b88b11178a12cc034806f0b3211cc0798417089e1f2c39883930639286e5dc81ab05ce18da50cc76304a5285e5048172941720b441b8bd2940b1b641c147558b0a1d8c3aa4a03972a02cc058862b0a4d1a263448bbc93e31d843b28322939700140f34343977e0c6c4d285e10685234e0658bb6901709a413282f5012a16ba36dcb9508961d12344c8d306391a0e4058bc28b732f0c36f880a867702cc05b86f90d6a1b5c4e5429786f62ef4036806f00021a0c5df84bb12e60cec25d8bc50982298414b82f9119e16e2341cbc309761b122dcc6f3176d15fe5ca88be86772efc5b68bc50d8a1a241448a2b11760cec12c85b90bce1b6c36a838103c223842bf8682852f25cc5048173945605ca148c29705222f424f4c0cb060e0d2a4f1c21705b1278635d87ed0ebe166a4efc0cb1769277610b88530695275636d8598852b0a5404683e890f73ac417a8eae842321ec10889d31c4d08461088e3e93a738c47198c251c3922be80d88af2039273e309867a9397193c38849c597821b0c45085798af232bc1c2410b8216079a4dfc33f082923265048a15119201d41d049bd91ba158a348c2ff0d211bbe1f586ee807706bc01d45bd91d2083a2cacbc10b7a324c2ca49bb977e160465185a69373080c1f3815287330e6416b49b790be28cc5b8857a936b0b9c39a82d493672dac3c687130d921f924d8c2e908120b52229c9cf08a526be5dc875f0d7a163245ec8bd177d269e0498262934b2efc18d81e7116216924d1c8950d192686742829f1d0d13b627685288c1b0b5460082da8c1318343048e851d0e39f461a8e70933f2f045a28384933b0ba432941498b5605242d7499b85d218e611a82de8c6f18dc2918bc48c6f2e5416a426d84da2f02164c2c90c710ac6164863685030a04158426f84de38fa43dc2111c8118e643d8638857721ec801409981323e9c7de42b985721c6c15d8f3492eb0ae4798487d85723cba04cc09910f90b167e082c492c303645db484396f22efa17cc0d9176d0bd617a8bb905f2210c5da48e581b22eda3cbcc8f11c9195e05c879681932ef427786568077032401d487391aa21ca1edc3db0f91192e4ba864a8cc72584331420f801a083a3e3c35d0f8d154e2b48552915f117c457487190e22ef223cc4791789207629084e1162213222e2c237035a207416945738bfe15ca1bcc5c50bce0de24cccbb502420cba08dc5231789027e5db809f0235265e10b83070f0126565dc857107922b843e58bc10aaa09424c9c0d5095d264633c8828931f0fbc26249898a3e131219cc3ef0671260645d8bc284c309840b18bb892ff185c4bec8530f3a1a1a4bcc3eb178509f613e8bbe8f8f0fb43e349779f7e0b1235cc6d70f121ae24b5c6d70d71230e5df895d16da160a35cc6b90b311d6e3b1875681ff042c07f875a8ba32dd42e88bc28d971b2c357426d8832107c079826d0b110fa611a82e904cd03b63c688c281cb) (q (ReplayFast.packedGroup 6 0x9be1378a4884230844524429b9d520a6a491ce3d148d1cde57f89230e6d1b6e4b786da84db2a5c136495b94ba2ee2324c95b0c91159e2b38bb4946b0be451a4a278482289a219c0d308651bbe3778bc4957b0c74291847a936f2bfc4db46cd817202ec3664657816a195a347c68f177919ee46e867a8b4f169c5e046cb8df21b2a0b4c0f302d128e60278a388f371e6c2f38853078d1c6e11d808704c5158e2be85628a272ed42d684330a2504c638d901c80ab0154098811890ff136c2624469811611a2041c09d010514ce43f853295732af480e478196ea214c3c04ab590a61e1c414485996de2162559ce8f0bd514be7c68f96850314bc1404ab18c2218540f042db85ce08d416d4aad927216144984aab831a16ea554c03f0bb12a9e515811689ef147428284f68f031b743c04a4b9eae292a392c8330e492a9649485609547151c747420183f20802550cda70262369254bcbc1083e302c20c4a95913624cc48246e39b4a04cc3714a9192520b522fdc2bb20250b8e17182de830b3d2c7a681850bf5041608285ae951f3cfc5424349976e0c1c1a44a8d86021cd416f4a41948200f47474a8b9d4e0a6a544ce3b148d2a1e2338e32950b3d545254a838a7600fa540c2390476077a255c0cb09551b5636a8ab70d821fb42cd4a7b84ca30241334a79807e399a2a7c03f0bc90806100850509bb153c26e4a759e5a3cfa539cf5514963e02518ca31000a23ca520ce67148129c60028518948339c448f8e791481299e751828094cb00fc7338e788107020c25746e3826a2f42298c5310a65117e31d88330dc618d222ec45d08be0792531c56d120129763af86bd0b2515ae06582e90ad526f62be89bc912f2f0426d889685830b045e04a5b89aa132a3c5c1010cc117c62f785f08f131e243c581e080c70b4c03182d490b321642bd4a5782b6054a517ca2f0f45293e36b85988837106c5e04a4d97721d7c35d85c890cb2efc4e488648b6b2b142da4a358c2e20561fc8bb6864b387440a4105820a0c92519c2370f3a0b9c16a48158a7a205244cc9590dd1192644c86488d1f173c34744f7879e153c27b45a192ba168240ac03f102a0362518ce85053e3a1a4a0c15702a521ee36a850684eb09d42f8471b957a2b0c5e945678c2a159c2d745fb9282079a2bac10103cd14d64ac8a2b13fd13de0fc84dd040113462fd84dc8587134427b84ca841722cc22c40d994620364105420d94660364518887b05861c6c10685750a6a3ee2167ca35059d211651a884490a328c406c88508e4b28d43924635946a18d22f8ca330be114be06c8a310a5d188e519862289e728cc27941ff81b207fa295ca3301b228c443d852a84eb036451882748bd3036451885e88a5b0364518852c8a7b036429e453181b228c4298487f81b228c443f42b781b228c415b410781b2041a01fca31007d12b651880d90959181e5188606801728c40058e591cdd07e651a81f889bb28d426e4a4b94663daa524ca311ca9291e5188e50948b28cc7b7468f943a1a3a364c7ed0d910b060b184db082d0abe5188a3301b20abc2f8893d0581290e01e8e7094833a4472e85e4947f2d0c0498bbc947b2f142ad84368bd717ac1404a3b82b60e4251cc07900c20792442c8a1110928de0b18390927b24f479b4a35a0d2210c8354a339ec224b47b144f19cfe13c214fc2a3053e0792518ce47046e392220dc41f181e106a398cf97201e3eac3984a2f8e3e1ca40da4a299066404a33bc8df11c207822f6c1af0ced16de2f6853282cb18544708164839f17cc2fb41a18342073c2db4a27860e06ac17680cb0a3e0b7a2d3c3df09b61d020d8c1b103a216da153c0d9176e36443fd82a680f72efc03d8ca90b4d28960f088fd0b81251e4a380d99ac6359406c8bb6833f067c0e585b6944325645df4a1f90fa3d0a252cbbd143a173c25244cd89b20f7c2758c310999221e4b68886943725cc27547419782121c3a049e390423a6a4ddc78f0f2207824c5c4090ba9261e0b08264928f041c6c8490b978a0f7c28f8698910b2ef45048362900f07b40f047b9846e26223c1cbc109de121c0b184b30aaa10723adc2e7046a07f202bcbc103ca0cfc02b474d976a048c022467b8c2a19ea39cc2811d1e3a8a398c94f1ff90d2617383488ddb056420b4397977a173c1cb428190f60a02299c87b0a650a6e43d829a8c3321ec30c423d90f608f2157c87b055d09d643d8274858321ec1604415978213bc0b18415188a105a363cbc109b20f6420f4397977a2d241cb46a9846a0ba430644d789ae14a2022cbb5008a191a0a5c8dd029517363e584870372171e2b88bb88b7332b44ff44bb976a28742b885ae8967058c17387350116098a223cbc102c2111c20e445b9d2613c42a3874c87cb0b5c1cc888484f70cac13d856f0d8d0e4e0a6898b130e07321c8c4ef04c50c761f28bc4861716143ad42fd977e2dd42f389ba8317062c636874a852f214c3cc81e10dae1f9a146ce310f0638ca0c2cf4b128e3d3208bc8e10b162492037cbc30b6632bc2dd406d9412235c1a0406b977e25cc1bd8f77177a01a4035806d00de000425d84c1096612dc5e28297141216e40c280951456235c1fe8173063a0d045888b2316322c7c17c81171af617545dc865f05fa2efc5de8a0902e6045c5e28a2b11ae0d0417c85d51772) (ReplayFast.packedGroup 6 0x1f92439cb2b17790a7e400829e8dc325a4439403b86be00ea00fc6e11f45006e00f801b04351c965e08ff90e492d9602380e68a8b2be42a28bc280bf107402f81e896c72f141fd8c1b08f92d862a18f790be52a0e0f9855e864b0c945414b5f8f46094a0abc0f302ae0f225aec2f5106a0b62227cbc109de2f0419e844e89db122c276422b811608ac13149bf867e2a5a22ec45d137e07921cbc3d703ca10ac19f83968dc33e944a686e096b31e8c2c9405f8062017a5abcbb90d66216a220cbc107ae11041d3466997821b0c5a286688673257c37942458672077a044c089048915765ca855c96a32efc5158b69117625bc38c4b4da046404c41989770a5e3ec223ac1ad08e92a0e70e8bb91c0e155c54149a78ab60dca095c12b02322efc1b485df16da25bc2c0483f85d2137c11a89a690733e947d18839107e27625a5c23509be22024ecc9d113b22f4a526c83d14992cde59b8b6d098522ae44a88aa84472bbc11185b6841b14ac2fb820d1693150c7bc434597860d140f243198f4a0c6235ac6b515ad092e33b824a968f2a8c53348cb977e28ac13e46bf919604aa2e0c8d714560ff445986bf0b810eae51583aa96833eb44a74b3988562f0a453c793114d260624c89808c5b0064316448989122efa56ac0f315a92cbe31586290bad267e361899e8baf0cb40f0819b0bad15764b1855c90eb023c43a488992de222255fc55b165d020604e80808ddb2f0424386ed178125265a2864f16651d165a2896f0e891c4636c8710889f2f040b1844e840b0f04102427b91ae09ea117cb39129208ba22dce651cfe116a027cbc315f22afa01cc04f00720e8a551c9470bfe389c5448e67095a2a8c01f479197721bec12645778f2215da589c4df17322e542654b0d89b60f6426249cf8a5a273a098c1312035227e043889e92cb2edc6c887fb0a79218e5e083d708561d023fbc7f7028917c679185f089772ee437d8465097519be5de89650cdd199645a86649013003417f808b095d086e10d8bb90aad098641884ef01220bd441a8260891b08cc431425d97720bcc4044205891a081212ac25d04aa18322dcc5b91105141e5868b130a0d290e5df8a130c2e24b40b94a418a3e1a4a42ac2e9044e21522f5c25f14020a0646f88ce807f251c2ff8e27151214ec01f8a411cba14b41408a430bd52cfe43b856a967b15bc43649c5938a2f0259cc70b129608ba21ecae115d50d162158345087916b65da8a1d0ae216b244fc163113d23a647481de80db256403648e9950223a40414b3796f22efa2bfc9630afd2cc62798624965f00ec0ef418f831e1f9c34f4b2d905e1b0c2c64b2b92b22d344e388849653238c504834094171d8c2c945cb82ea164a2e4cb49014912ee50585c882172ed425d857111da172c0c084a30372042a0e9c9c703a5255e50e8956938b2d545e08ae113892c9e50e857108a9074e4e1831b0ade074a10cc8dd043103860708880964b256435b47859786402c2318784960f1f2c23e4a45814a0c6c52241bb83762c1a52dc3eb14b50fc6815851c83a7074c251404987e2012203fc23b00fd2c76315862915ad2c5e0bf818f0fbd0e7611c823b0ab50e561ce839509892c3e504813b13fd266e28f80cb133506ce5e081610532018420e4179836608e40bc8a5696171b3c3574b09894221ac58383fa95732ae480d4b078366077a4cdc1b7061a266a439ca5f10e52c16747829a853f1ff44e5829e959f21f45674b038bc20caa580c40913350a261448bc4854f2ed46bd82a695fb08dc1f244a59946129257dcf590c452bd62db85470a652bbe29985e90a8e16da576c8a105812b965dc848717720b9c5724aeb914223fa484c8a1121129ae53588fe95d32f0c36e8101036b1f740da87e48f7b032c3de45f19e6e126c2f841b5828206d2572c16303d12b8e26d823509891a262c5838288431084344477186361dc411245b1842e12a22bdca2d16e6217c2bd4421913619020dac5b1036a1a7c0f34397890e058c2778420850f28741cb41f983f20a1a3b9c8d307c91d4e3b9875295b3214c3c3891e920b238c23a40fd81fa2412371c6e31b4d273e2a385ea8e7f162c4e741cd8e7e07341b142c59f560b12111c2230a3127a64ba8f42897328245ca89e8848b091425c44d785f6135a48fc6d10fda247a35bc9c90d6d1cce19586eb0b0a1cca388c6790e211f9e63687e69283069c4a04ad78cce223c0f0457f968615fa288c7cb0a212b56173826285b706ac3ad8c0105b5192610182ed05bd092e5158a030496193c32481e0857b1ac42cc42a185420af255fcbc30dba2afa037c8b100dd247e3f38c6d0d411dae48f8a668ed31da43b58bd290cb325c4324ad398961312568c1070a752b3e7a18acd9eb2291a564cf8d0be52b0e26f809304cd050e6d381431b49296e27a8a5a93d316844f488db116e195a2a6cf2314b903a607780e90c8e02542a6457f94a215fa036ca2b00d92afe5e18b75117601ba520ce5d1cca17645204a879f3a3eba10ece31043a38ca52ec53709362a12299ce5d0a5a16dc5218532948b319c2d449b9950e38c230cc017002626e2259c015001a12ca2dec013002a16f219dc0bb0f3e0cea15cc619057108f611e82b88c37186430d42b5847a186a0fcc1f905690a860fc82a08c4729143114a49948a3e1a523ca451f09))) (q (q (ReplayFast.packedGroup 6 0x27ec65489f88e3b1b0c38e472b93b23e92375c16300610d6e50e835a8d2f0a2423d468195c21b0c42d42cb85a20b2c4728bc5176e032c5da8bbf142601b45158173177a113450d416f812a159a0aac15502dd057e4a2877b14e2086a048ca3709de058c048803102bd16262b885888cfb210c5b684ca8ce71ff434046419242017a0bdc15b02f518d65dc882f0f9918ce0f086030c31184e0d683fa8c1f197c527457d8d8621722a2cc850b1d13b61e084ec8a53056c00b8a8109b6248216dc51f05b505063f281410fb9146e5e281ab0a8913f607981630791134e2b4843c895f2ee42b887cc893302c409d867289271d8c2be8756888317844e489c0871f2f142ad83fa86e72f0c5ba88bb0b750d3e27e851b0482132a177c2ef0a510b5e0f088b31449085636b88530d921f9a102c55f0006007a0c5c21710a60b5a0acc7cb051211ea04ecbbf063622b44ac88ca8043185c0108bb5144e2eda010c62b0c52185c010809d177e207c4118bb502b207844598895110d05d6356832a82b3293c4b580f3107d02063e58250808b210c5b682fa804308545e183eb0a3e011447281ab17821f5c24384d902be008430b8bb505da08140ba881706ba0d7c5db82030e920b7c1df831306021cec22086c702b20e3c0408abe82eb2f0428f8bbf069e207c40c8823035615140c58498813b027430b8bb4813b02745138bb6813b2edc176821517860fac28f88e50356027430b803b0c5218ac0ba864f06e609441ae84830916080c16f82fb06260c0427a8493076a0efc197417587d6147c0d586971781027628f8bbf069e207c40c8823035612bc10a8bc307d6147c0d5809d051211ec11a848b09060bb410a8bc30a3e2efc47281ab05be0c4c28f84df02ea184c3078a430c9e22120bac09307d6147c47286290c5628ac327869314b625cc09283c302e912be5e085450316126610a8bc307d62f0426c8045090e057c0f881ab0a3e15145df8a2b11ae1cca249c12509a613d4315864f09950276176821517860fac28f8bbf069e207c40c8823145618a431588d70c9e08d40c58733017a0bec421809d12562b0a10ac493177e0d3c40f8819104618a43158bb7144e0f1c2f08215095e208c40c881f069e2efc2498bb7144e235c4858498895f12bc5e045a391fa0fca257cb750dba2be43c587d089330f1c2f08498842b0f1c2f0851f0cce08545e0890b11c612665158af903161cca249c6171769114e19d81e0843f024c5a540458c2e23945da82ed043e01121cfc20309d502763a586ad0dd50216042809d095d057e0af886a86cf080c44240f795c203da1a7c617176e266c5da4215863a199c3da8bc083e7126423d82890b65070e5048aea82cf0cfc0b3839e831b168c320809501cd05d65da82e901d505ae49482088257180c39e40fb9f023e7431985e30c762d3431a40f7933e2f0207acaf912de28ac5e28969176e280c4b188e111762da405880b301ee03d407b896f14562f144b18bb5176e280c47088bb16d22e3c5c58b9701f606ac0db8bb90b1624c433e8503126e05aa07dc0cb01f6032c3e740fb8b1619f410b84a881eb149c50080f51422281c5048931124a2ef407d8937117628ac0d581b7177219f428189b702d503ee0c6857b0dba2ed40ba8bb51176032c186805d025604840918a2b12de1d1c49b88bb16d21cac4268bd301f60cac0a281f31582166c557849301e60c74528887909de2f020c6ca2b117624c4499893712de28045048bbd14222ed40658b690cfa26dc36e884d0eae03ec19587a303e606345dc8aaf09260bb43a68875063a29440108bc109b221aa0bac0cb16d20ba41b382370fca0d3c2f0814482d7213419580fb8bc2114c4e040f792de28ac5e28bb71406258c5da88e111762da407d80f70386095c0b98931172e23bc47a816b117624944c5416b978205d406585e1138205ac10a82e905ad05d652881750655262e2a98bb907be1a624b4cbc512de258c5da8a0309562eda4b1ca130c2a05ca461c94f15923eb20bacbc1156e2abc0ba859691570c74528869917811c0e2c583088ce71c0c33944ab90aa30842554865977e17844e48b6d12ba2194461488595a6132243ac9f7122e280417c8a150e9121ae5e081e5085626fa42ecbb90cea162231cc2e70c7121665e2835f10d512665e2849907d611ea428c49f15d919c63388a568faf2f04243815e8e932ed4187887503c917761798748897f068c3eb4325928e0c9206cc85101b22ee225cc7fb176d12c626d82350bb90cd618e83df07d612fc2588bc117862d0c4508963066a0fdc25f83f50a3e262c1ef8bc107d62f0c25c8bbe866b2ee44e28ae1070a0cd407982e904c509be1378e310422084c7048e07184638ca284cbc316ee1422024c0491771074e0e98bb88217042c5dc445d88ba2f02404c9cf007d1c46059871088432ef450e84208fef29145de44b992c612e2170c2e115191f4e38a87d28f7308b442e42b7856e2a8a39fc2b7168d1a8e3518bb88e0f2c245e241d983b21fda382ca4d1771129e2538bc2847708ec404466594a619921f9ca531155063e3c687b882ff05fc0c7417987e605e230cc7070e7d135e1e084d6850f0a1c5de44f995ee2162261c88517790c66007861885f713e4261408986fa0222063c705063102060638080840b0bec10247e78fce) (ReplayFast.packedGroup 6 0x8563c7821488af269c5e242b7856e2022225cb9512fd0d3637d884b105a20a2063ca61018d08a637c834c82ab0f8c0df815482f708a40bd441d96a6161a04ec0d3013903de07b8bc085ef0bdc27643f3911a2f0a059c0b309310ee61ec87b881cb03945da42bd94aa0af21d8c00f0a510e6646c861887232edc6c887fb09590dc637d87a30e390bc646d896d07e50a6646b884e8503115c5df4271977220bc2be423d8c1208f2127c2ed073108f6462823c8477041c2ff41f39ce2151c44341ef8a8a2ee20eec95d177d06f617383b0834714b457a41679ff2189c2f186f70e49058650986170e7904f63ac8bb882332ed432a80ea8033006430b8bb481c32be418540c9802608ea063c6d9111902be54b85c704d901fe24385ed08fd018609e85a880bb01ac3e3402d91d623ec1a04019977e273c063805d172a25bc5158489165e17ac50a8061177e031c4b789cf091201745978b95145617ac07081c916a22f1400c861d005901864c1849f019100b64c18bbd09b2127c1ef89b6803313040638bbf12de273c244805d165e2e5451585eb13062ef426c8a15093e187c1b48bb70c52280c1968617178a0f7c45d807f11ca024c433816703ba0ebc1dc801902c20a6445f806104e100660f2830f005e211c1788019005a2c7444b8027023202bc37840e181c225bc5df40e1818e2f14243805d07be2efc45d851f00fe2e54314862b1456233c1408b2f176e0cb4000849f0bda1a5c07082370f2617744498bbc81c3038434e8a7d0dda2afc49788ef07f90626369814680bb2f1406383df177e22ec03f89cf11ca02cc05b80bb0f4a29845ca896f1456038434e8189177e25bc30f83690f4a02cc05b8b950d3a12245158a6103de0f7c45d851f11ae0ddc4c2805d0ab6068c0f78b95177e25bc51584890c3e0da446b87a5016602dc34e898500ba156c5308b510e022c2c19841a39772121c0d18697028e1b3c0f9418995f219e438886d9111a03cc53f87d1089206241c0841d0616234202ecbbf0f4a02cc05b869d07be22ec28f81bd15f2051c3838bb700ba2ef4035865906e21c320a3c78b028d06f653087a507be147c367824f037a193413f8258849f1b3c53083df0a3e2c2c2cc8bb90312121c25f8506818f2e54063424b95f21d5412781e6818f2f045df88bb049625bc58e8a0301761b6c53b80c684972f045df83910b421e9c3d2824a872316ec5df896f0c5618a45e08a5111760e4435a8b1d0cea112c4ea45bb97722ef45e08a51177e239435f80b3017607bc30b896f0db62d4451588d709c228fc1e1836b0086011c17f888b0b7624e4195849f0cc21ac235fcbc1177e22ec4b78b1c8473024c26f8238823304642ef86be847308e445140e189c213644708bbc81bb0c3c06e80e080ff2efc5158bbf00fe2ef44ae8b95139e07b431588d7068212244ef89830d3a1e9459749df891226141a0407f977e28ac03f49a19342081203fcbbf11762efc4b7800d00260bfc4e788e50b020da403f489f802a0034540889e86430c84191834088ab1f2c24385c708a92726378847a9117240c480849f1115225e4678b2f0002127c44b81de80bf272402f49cf96d22efa4e4c077082d270617f8692937f21dc2b249b797721e8c37d882f049a079c2b783530f5f128c07987cb082d16463fe87af0da216443ef8369004d267e2b784a2924b207c3cb478b8f1624924bdc8d70e6519965da857102910e4646b897b0cc90be6049839085a70be430b82d293230784359860e9317137c4b9c51f07d6133a4b5c51f167d17be5428a4b127a17ba3e0cae10dcd19ae33580030f8125a607984188a8b15142c9466b80462efa198c32b06622be42c2866a92c71d5463e830a926f0bd441782d888d3035423449358542148c0fc434d8dae0d323a5c3eb0e950576243815c873306ac1cc49339c3a155c47a48c588b62a2a428c2e71521131e4ac8973177a137c24ac4c9189a131a247cbc3140a175a171c30105c509a6247849517a105761ef885080a72ee40ae805304d10c9619285e4914f22dc512472b9506007a08bc8bb15f2045a32dc72b1f45187e5df88bb1189187652888a68a772ef41be865a83b3136c1ec84ca823f187430f893d1e8504765098617172a047c08e899080df2f0c5ba806f0e9905164a3853a803b24dc49a81d9003a0512441c6171456220a498c32b14c61eaa494c8fd0e8d23d67138a888c9b0a24309436390a619320c6cbbd06c6283c0c648e196d2257459945798af22f02110c2210ece2ee2454cbbd12b20d8a448c8a911222892463ca0d0a69221e73e8e9290f32a8451848758bc2160a435c6d113c120665df82f9103224b45db874713bd20665e18bc50a3e0fac349881890bb3cdc24d8a8e90b709043a54819977a2efc40bc2f912b2285a3f4c2d1177d165e2cb8bc08faf235c3d545bb89c228fc1d0459781e6231c658859683d325642dd8bbc80b72f0c45881b1034208fa029c05300b607a22ddc96f12e61a4a168c2d100da2ef2168c8e50b762ed41688747942605ca168c74705a225bc4b986928b77032c5db45898b122ee22bacbc3051212842dd88b10cf215d23c5c103125d1d360f386c90bc21fa2226ca2b08991d2e27f82fa857b1b3c15e45a383c204ec2d147499f460ebc7d246b18d62165a3a3cbc507ea0fdc4af8bb68e7b)) (q (ReplayFast.packedGroup 6 0x131e82b84d0812302445e0448b914e07821b8c82f06e111fe4e1850282bf041c0af41af835e2f12228c451178111262248bbc84e302c41384435886a2f0a05dc96f098d02de05b80bb0c1d003e007847e85df145c17743dd8a2a122a071c0e31785036628380d8818f031c5e1417b87ba05ea04ec0c10139141e2698506840314747fe83cf0f0a08023bbc235161907fe0ff8a888e1b13cc31346978abe1ddc34b44d79e46135a383c1290b3905d65ba870d02e91a0e3c387068af72bfc2bd45bf86ba23a22c0ca1312610b3e2f3858082cf3fe45e090571f063e747d7897710660b3c7fe894f0b7e3eaa07dc49b1e6e287c57d900b1782118c7fc90571e56217434180fb0a863e340b344e98ae2284c48042ef890a13a41e082ee8f17127c20c477b8f9609ea3bcc2a70c2e0d8a3b8cf231e6e126c567427b941209ea26bcf2b10b910765c6841c8917122c26b428d9af62bba081c77b051a040a341c5bb0d06176234acda70d2a3692167c8450a420b3a2edcf3713d2176a3b4cbc109b6111a13ac49b04e91d6674387fd1d091c9605e80bf0309034e06680d30309176e24d8acc825704ac0f041039396086a07ec10301f916fe7c68f968a6f3c8c2a685370bb11076508841c8aef176c2df857688bf25dc82b845e8c3b2dd42f3861c8e3b20ac42487eb000d1c4e5ca819b13f11c462f78f80868f389c1a3470d96ea1c4a383c70b0fcd05de0bb8aaa89430a24250892e89c71b2427147018a8e2c12271c4e303cd1bde54285d88313185c0c44339977a257419c4189972a06221edc35d07b51a5e34b855e8dd73e8c1db8fa48bcb3cac2f2415f94f2057c28346c794f22aa234bc7790cb517962d485e48c971aec09e40fb9ef203ea0c0c181008114165e283df0f65137626e902b0a0917b650a8a008baf2354325418992de06222e4cbb903be17b412e441b978210ac20d45c1925a05cc5df4587807a1ce2052c9590149149e51583c289ab13ec27a8bd0894f2ee457089af0f462cf40f34477888e015a224c0930fb50ce62e48bbc853307cc72e845a84db3cac2c341ef97721e8c0f3856f03dd092e24f826c835f121c0d7847683972ee44178790832f092443b40418cca01020c4ca13053105e67968536817302e45b580b50176237c0cd8a5f116a2be425381468173062405d80b9016a066c45a8ad71782147c0008179032e08d419c8bb6832f02ec05c8019172a149c5df4189976e08d426a86dd14be2be445a8b6b155e072c0cb849f03120fac28f80010dc222545de8bc109b211243638a9708322efc3e580f302b6257c125851f00020c1c34b88770b822e54254424b849621dc0648a2b06d20a02125c95f17721bac10b85d70dba2dac37d879d0282092a2ebc9b10bad1bae5dc84a916020b7c37d89271769051e0a38bbe8baf18345da82f50ae20f2226ac0b5017202ec2eb4451890e0b020c4c8b514be02d405d819b11be2be45df8b6907e628ac0c4443596d61142119cbc3086a312c21c40d589ea13544b9408381aa08cc04142dd85ba308416c464b912a192a367cafb0d06171a362c4d312663822358c55715a2153a149c293130d17ae70e85ea8bcb2b342f28683927a3cfa32acbb905ce1baa309c1ab05ce0b7a276c2f5105e0b521adc13b06b6078220dcbc107ae106a269c4ed1512248c4e98144828f28ac0a344938b6e086c2a7447d95521ce42be83ed807a181a1a3ca890e4e041a071c3ed068e1a0a06fc27b0e2e12fc4b140b38166195454e8a99177e179c55386668167195423e8bbf01662ef406f88e3178a28242698bb90d9e2564071831d03560202071c1c301c6285a23ec6670bce2efa06fc655177e1ac40598bbd153e1b3c18e86c515322f1424b861316c62ee4249847d0f96037c32a85e1013a079a358c5e70ccd02ce11a8a510d9e0c7417d84310caa2efc2f3866703d61a445e289411772005c52a813b0d6219545288bbf0bce199c367831d05f610c40f58691178a25045dc856915c217840598a6d113a07bc3d140b38caa179c3338bb914a6295446780b30ad22b8409d891512051bb6089813a8d9f147c5e246bf82760582281c9c70ed21dc2138cbb915c209c206fcbb912b6037c28146b5903620843ee46b194a208d45e2851f063a1ac452082fb13820df421881bf1282054c5db80f30c1a1aa417a899517691ac65708bc50a3e2ef40e189570ad22ed433381ed10ee1aa45db469d85fe08b234bc37d045919c65968bb88aa315443d146598a3e216a32acbc50a3e1952116c4ff045a262a32aca9b177e187c18e81e8895f20f4257464d8ad21f32311c1450a9d09c62b482708c3b2efc4b8861e8c3328ac4bd459b8ffa166a303ce710a9d17fe2b88a131201041e0838a891246274c56845eb8476389c49189331c122b42252cbbd11422d54252868e847b181c11e4575892e15d2048c091177107fe11d81fe8bcb3d6c52345d99eb629222e3cf5b0c4516ee7ac8a48823f25d408f45a992ea3d122d0c87d023d161e43e8f4485373a4414d457d9d22299a137c26f1cd115ce1378e6a801709bc0054211842239a22a2c2111cd514b6108800a81b303642ec452981b21792283c0d91ccd13b64a385728983251c2ff4107820e15ca25fc7cb051211f2256c89103c112663c4899085af19dc16b412b817604aa23fc0130ce1) (ReplayFast.packedGroup 6 0x9d60d582e702c61954490839684c338746bc8e07028a2ee42ab8e5d0a9e2ed41f380c1044636420deca2b0bae284c46b8423037909667d18fa5075e0edc13441fd89aa262a0f5cf3704e9066e5e2819a837b05942294041976a2ee40b2857115c2235c50983c90d7a0e34308804083372edc16d88d700362ed45098bb902ca0cec4d1819b03c218440b98bbe834b29bc535414f8676053a018c46312a9006e5da8bbd1782006c11b81eb00622f1452184eb1732220c5df403183d62ef45da8031178a2f040de851f034900c65e281eb17722f047bc8e5d1af21b1473285571d363874703814508fa135c7c08bb51e461304108845b1516176c11e864309e62ef40de851f177e3e340188fb71f2e39c45db860b0a9e25dc81580fb0f2202441f385f083d7006c5918bb50f421e7c3018919177d078e17381fc835f2f0c57c8434803706bc00d8bbd176a2f140dec23512c22f0427783df13122efc4968746835f2ed400d896111ae284c2dc8a2b177d00965e084ef1772121c0b1844f03560b9c259865503c600942aa87830e6a105c2a48921118105fe3af85cb0ead053e0a781e0823b2be436e838280672db457c88bb0dba0cb4557401b978a147c5e08bc500360f7c5de8bb5006200cc3ad8a43148100ce5e08bc500360f7c5de8bb50066290c52040339ef235e42608e5d04221b1422d8e1d1c0e05147328bb90aae2aa4738854f05361dc400d849b1e6e3c8c2fe861b0c4213cc5da8e9b08fa3e3426b8bb71f6e3e046c88f970c1625dc81587910be20f9c060822280631334521837b06fa21dc40a401b978a2ed400d8031006604742268bbe80672f145de8031089e2f0400d8bb5006611345df411d98420d22019c4ef044e12cc4284031978a2ed4018852311ae24645df4031803600c45df822717862be45da8bb90ae222ec5db830716ba235c50981651456229422c8423091e0e0c47883ca80632ed40198030812316145158308806711345df4031978a2ed4018852311ae24645df403180362f145de8bb7060e12a40e081bf0d3900765e186dd15f2007200dcbc5177a2ed400d8033172a00c2019cbb50036112c5dc403185ce2f040b18487004206ac1cc84ef12fa00c404882cd00a6248422e886311ae284c019871281232f040b182e7090e06ac010897d00622b94429851b01222f0c36e8b6b10c205040bf880f013606d418e8905023905fe36e885310520404129829f04c2119a04dc5850ea502465e0816303560b9c24381e3089e0f5c04889130f6900763cd838280372f145de8bb5037a006c00e8bbe80372efc74d8bc5037a40ac04d817f035a2edc7bc8e5d1af21b147328bb90aae3874703814508fa135c7c08e710a9e148c260821108b62a2c3b8849b1e6e3c8c2fe861b0c4213cc0d786dd01c236440d485f10bea182c7db801a835f3de472e86c51cca2ee42ab8e1d1c0e051423e84d71f0239c429184c10422116c545877109363cdc79185fd0c3618842798fb7076505fe5e18af90dba096458f409b97722f140de85230952085c04d8bc5037a148c25482171ef2126c79b8f230982397410885fd0d8a116c30d862109e63a6c54587711c3a381c0a28bb90aae399423e84d71f0240ac5b681af15f21b744838141033a162c19687d102fe18620d7ce710a463edc1d9409b97862be436e89070d12067200ec1ab0a46113c4da81eb05ce062c5e0851b01362db40d58523089e26d4173818b1782058c24383d7082a06bc482849f0052078c5098b8b171e14343e9870f003a1eb458187e281372f0c04d86dd0bce0e0a2f9c5e70fc5006e5e084631ef239744bb849b1ff22f047c686090be6178c5a0862f1ffa0aec3ca84f7203e19142fb855f0e561d64550801a87cf06a46c843b39782118c7c6900b1ff22f0472e86091f2e178c305863b12ee28a481184f70f0a3ff44a883b30eb226820dec8d7176a24645df41a99cba16dc43c81a2834b08d427781bd096606a40d283e70d211b1626086c4888b059424c40d9976e36443fd80d88713157c0018fa3129a0e2422242cf977e2db4167463d977220e432d863d0efa267a103c3f507ee081a3d2c9590d2d1c9e4bb8a290a3b189c4a885e31ffa18fc80790250a39081e20482068d2f2dd434b40fb978603ec5df45398e4e134a119c6df046513468118f9709a225441508ffd0a711a5e45d8a2b0881073e3848f8112ee3e5c0e745bb893616ea2fdc49b15f514a628189510bf5073e4a8849280373c8c7c68bbf1e6e14a410685b7003617c439581ce8c1f2f144cd8bb685cb3e8c7d283af076e0b922fdc5fb0c1d124e7fc869687673de45de895116823e8c7d2894d0be60ecc24985f08a731e1429c424b8496240a3c8cff90c1217cc2f18b410d2d1c9e39388f4879f3fe45e08f970c1625dc1e78a291ffa18fc4a885031f4a0a844ed84c70c0a247228ec5030a391e3e1ae87c883ff041c39381fe8a7314e426346979ffa0f3a22fc6250e12178c22f460fa0461476150851d098d0f3e7fc8bc10c1e1e5428e84c705420f3c31f862f08c64022325cffd0c1d190e79b849b0c4118f65dc855f0d2e192a04ccfab01311806300902085770aec80a462f906618f2307c8332029182e7ce8fb08c133e6c317452d8a5a182a005c00b0c1517f629686088a2b002c3044503a0ae190a268d0570bf9))))) (q (q (q (ReplayFast.packedGroup 6 0x2ee401284b3089e066c5db409f97821a645dc4055813e01540f2403d978a2f0409583df1eee2ef47fc801b1cba1b1473284c10422116c2fe8e1d176e36440968557007a12d47388e7905360ae479185a109e62efc7c685430c4a40ac34c8e0703523edc2f1813500362f140958bc107be00f43bb8fb71cba12d47388699035240ac26d8235177e19f45de854312ce3e347bb84c104221b1422d85fd1b222edc14d82b91e461684279812d176a15c450e8e651cf2118c7fc86fb106a185c1ac88ed012a0674471853f1652042c5c68b9314462b742a08ab3039e288c4108b93171a214c36e80ff0d6a14944d4810d032604cc21041cf8bca0c920cec235092e0f7c26d8b07086e13f41598262826b3a6c0b3857d1e5a15342f281ce8267075c191403d825a155c6c88bb7178a04ac7bb8bbd1ff239743628e650982084422d85fd1c3a40245df8f8d0a863c8c30d803d1ce239e414d85a109e604cc74d82db1c0e06a40b3857d1e5a15342f28f810e123e5c1628a2920563edc28e41339eee35e42608e5d04221b1422d85fd1e46186c01e8d91176e39c414d85a109e6399473c8bc30dba2ef45da8a0d178204ac5e283df177e150c7c69009025a155c7fc801b1c3a1bec41a861710a623b433280ff20561a6449f8e0703523edc22f83090bc900f66bc84c11cba0844362845b0bfa3c8c30d8bbd02562f145e08bbf0a860f7c26d823509963e348048bc3025a155c6c88bb71eee3fe400d8e651c3a2ed401e82c3060e0d3c14782790962381c0a28aa9072e1684279819d046a2edc1ef84db176a20d43f4861706b200dc4768095026604d413386f1056609420cece9b0e723edc79585e50e1225dc514902b08be147480d901d1f2e2b1c5628f810a3214cc2a6412d978a2ee45db82db177a2ed430b8bbf12b21d1a03bcbc107be2ee422885a700ee121c0b184db046a06ac173864082572ef40ee8bc10256118c1c185571eee2f147fc8e5d0d8a3994260821108b638745da8bb71b222efc2a18a0d08962db41bc8e9b05b608f45458e07028a11f408f84f31e463cac2f286271f6e178c815819d176a2f145de838303ba006c5e0812b177e2edc22582db16da0ee4183817b00d6257c1fc81ad10ee028408a83d7092e2c1c096419d9ce2059c2a68f81150e25dc3178f8d1f2e25447fe82bb204613dc3c283fd102e28ac0b286e1033a2c7c5918223068504561b7836d022905fe2b88a1d11ae28ac0b2890106b624341e884410ef504b62b88a1d10ca2c9c44d87a3094620ec420873712c6079c0bf891b122a240204fcbb7025a027a095c383178604ac5de8bbf12ba2ed40b28a17075f1844196412b977a2efc4ae8383176a285c308895d1786031c0b288bb0255068e2b886fd034506865e188b1034216d21c1cbc11772006c4854325a016117a130d00917863e8c4a685430e5e0f3a0d4ce1d0705066e11383ae82cf39746bc81450a9e06a45da401b8036147c5e2401b976e006c0b38325176a2f1416d81891771059e2608e5d04221b141928e9b047a116c54586430336006c79b8e651c3a2f047fc8f230936287c57d8bbf0a862edc7db881712b22f1481583df05b63e345dc8e070c4a155c0a285e308fa135c07d85bb033a1a5c49f845f20120f4c0b38e7104c217c2192c01b00da2efa17ec47f11510a6e72e8d790d8a399473c84c10422116c5da8b0505360bf419243af85ce2a921ccc617118d066e00d8bb50aba066a1cbcb0507da0a6a1c1cbb91c0e155c31142458c2e2e54343419b83362f120cec5850dba03840ce81ad0b61067657c86dd0339066e5db82db17722ed400d8189033505ee0df817a83372f140cd8bc315f2006c5da86dd177e2f0c07a8382835f091445e81ae87070de41c142fd8d2a21e20cdcbb703360b6a100c65f0f59066e8158bc108c6066c7bb8e5d0d8a39945dc85571d363874703814508fa135c7c088d70982084422d8a8b0bb62ed40b2801b141a3fe411e864309e62efc7c688650a8628ac1bc86091f2e1c2416282b10c5e0bf48058a2920463fe45e08fb706ee2544291820085fb235c36e832d0cc60cc432f81e1085a1aba111c6cb03c1066e0cd8bc48353088c06081a883471be41ad419b976e2efc0cd8bc316d22be400d895d176a28ac2448117131a123c3088a1683372ed400d82db177206245e084631f1a2efc2a18f371af2130472e82110d8a116c74d8a8b1cca155c70e8e07028a11f44f4823d0c8617ec3128ff909ae16ec38482b11f6e25dc3178a1d1b22257450b902b0ae2235c54a8a2b07d6147c26f886503361e8c8058a29204613dc3c28ffd12a23e5c7c185f104c2068c7388da7128a2a8451a863108ee06b417e438d86f60df443b42fd8f96128a0cdcbbf11761c0c17e819a86932f041eb84ef028a14f470389451542121c23b419b90ca2efc5b6895d0dc202444d2832d0cbe10b458581e0831322845708b2680372f145db819b06922ef40c4801b1042209440d88130a3e08d426f8bb51486290424a8885063a0fd41fb88431786257c57c8ae9060e184c0204349976a066c4418bbe8313066c5da8189177d0c2615b887915650b367ff82ba84eb0ed4134847a80a706ac17384ef090e014c13a419b978a006c0cd804f177d066e5de801b0336147c11a84df110a0dec1be8877176e183416d82f50081) (q (ReplayFast.packedGroup 6 0x3c1788bb50f3619e400d80a116ea2ed4509800f1026208433982bd14f605bc2d140a182c21afc0a582bc80372f0c00782f10f3619e436e801b16ea2ed430b8a130142058435f814b14aa16640a0805b15aa079c04a856d01fe11ba050cbc305e21e6c33c86dd16ea06ac5da86171426204c4108141014219840f38575113a016c55e85110ccd02865da856d01fe16aa045c2e705a21582041c03d178a0b6c5db403d978a147c01e405390d2020a01ecbb5007a0284007808b177a014c26f8a431109014e5df8bc3177200f40078ae105e2014a045cbb503122ee2029cbb906b22ed430b8a13106a235c3a38053026e19d201ec00f17722ed401e8189177901064bb8627059218ec294403d976a284c26f8bc50142003c5dc8ae10ae22edc01e811506f60df443b8a3507f2044c06b83f70cba0104081815680830474405403d978a2edc7c68bbf1e46130472e803d0422381c269845b0c363a6c54585a11cca042c70e81451772155c23e8f2b0b521b3c6c88fb709be40ac050800f15c22ed42b88e7102ce14dc02082f5020606b40e081bf12b60bfc442898f09d62f0c804808b1fee0d845a5820508bd0106020800e823b09dc0a9411589be131423483f507ee21dc089c95f07f1042e5da8a13001e2ee45708571036e0c3408182d30cca235c2ff81b90d0a079c35e83c882070bd441a860c81432ed40078bb9037a2efa04dcb231255014e5da8bb90ae20602007c0a111ae2ed40078161177d003e5db800f0136014c5e2409b813608d40078bb7061a2f045da8bbd178a027e28f809e8143026c5db88d7001e2f045da80a102060e645df41039782003c04d8bb701422f14029c053102e2efa050cbbd0a4208d41868bb5178a027e50981b709d60b4c2e0409b976a284c04d83fd177d026e0078bc5036e2edc1868bb502362e5465684a912c21d1c5df40559ff218242f1900900a9020e3a1810280ff28c429840559f020152029c51f0f9d00f610885fc804b1e8c086400f801e147c5e2400f80362f045e2803d004a003c0bd83b90d3a0df40e08456801f006c5e2803d004a014c5da8571178213bc509800f0eee08d41be837b03b221dc5e083d7086e094451e88e30f96056c52b88ff084a1e2a029cbc107ae125c2778bb900a612cc227807f0462156a007cd91176e39c414d8d790982397410886c508b617f415c8e650aae387401e8bc5004a0d245da844b1d3611f408f801b05b62efc703896f02ce3cb42d486cf001e027c11a8bb7038206fc17f8bc107ae1e3c43b808b13260da4041898b20163a6c7388d9105b6381c0b384ef177e19f47c684631ff239746bc902b1e46153429b8609014211ac7db84770bc6000c550863b01360abc4798a2b06a102865e0902b09f613d48058e9b1b222edc16d8e071f1a2efc1eb8463092e3fe423c8b07090a120437180a11e4639c472e8d79176a0abc3ac874311ae0cac27440a19f063e5c30582b10c763edc04d409f807a2f140128f8d1b222edc738829b1af2130472e82110d8a116c2fe82b91cca155c70e8349176a112c74d847d023e0b6c70381671e5a16a43678bc1003614dc30482350c1a0bac17a854d001e402c5df896f07ae13bc33e85711426118c7fc902b086e09447db88e30f96178c47f84fd0c76127c20c809f0c220b4c39d87490e1225dc514902309ee1e147fe89511f2e3e040bf8f78813f25bc5da8a1302e5026e8058ff917823e0c7cb860b12ee28a481184f70f0a3ff44a88b611681003e5df896f17820f5c27782350cfa112c2b88a13001e06fc0e082ff0f1e21dc045899306d2187a007cbc107ae13bc21b860d04a2238c1af82f50f9623fc27e849f0832109c2148973001e0bfa012cbc315f2026c5e2802500ee2ed45098bc30dba00f45e083df0d260dec1be8877177e07a45ba8235003609442e0861d11ae28ac45d845506e6232c30f82d3155a06640ea82170401026e5e186dd177e2dd445d85b280ab3e5c1308a870e4d00960128bb501422efa012c05517861b745b58bc1007a13bc5e2801b1772009425981ab05ce22ac5198ae50316027c1f1855b06ae026c0da40a1978618740b2811c80f706c40cf81a080ab2ed45df896f00aa25843a34055978a2f041ef8bc5007a042c5db830700aa1bec0d684a880ab2ed400d8bc5007a042c2b88bc314262edc183822716ba184c5df896f16d22f04277812b00362f145db830700f621dc050811500362edc1838bc500f621dc0508037176a00f40858571044e2d743098bc3178213bc0898055178a01ec43b8bbf07e62ed45e2803d02162efc0f68bc316d21b64390813b0cf6122c0cf8b510f4504ae25482d304a21e5c33287cb048a04ac25141138116089c5e084ef027a128c08680f3160e0cfc1158265093a12441bf82eb025e0a4203dcbc1007a0cf45da801b178a042c1138bb7060e184c5ae8bbf12de2f0c5b484ef025a2f0401e833d00022ed400d8bc502162edc183822716ba184c5e18bbf16d213bc0d68a130ae2043402a81330db21c8433d81e10c2219942d787a3022601ea099c3f3177d04b625482d30df6284c2b887970cca0434122812b80aa28ba03dc8b1036201ea02acbb50ae2284c5df896f16d22edc530812b0cca16ac2d787a3012a001414980550bbe0d4437689fe825718541d7410d8f5e04f2085cbc109de) (ReplayFast.packedGroup 6 0x4ce2798608825f2bec312412d94f213c208fc5ef0bb104762f78f82822b2d945da40c38d32030a088c27517890436436810c821f1e1c08f410b989a081a084c391176e36443fd8506801f06cc00741058c3a2efa05ac0b504e1040e11e8642819306fc43b895f019103ee59a8b5b1665035e3c4812a808301040f040c783fe1b12003c235000d030e5e28487035611ec144861881632f0c80584630c7628a47c684d0813f284c1fe4085909a05d2041c8d70b010156447849880831b5c2394025977a2d0c2a5401b92a22d2406b4007823a1484003801b172a2f145df8bb500da2ef452184ea803704740038c75172a2ed45098bc100362efc2528521004a170426f84c4804b006c5da8bc1000e04745e28c7514260094360831d07d62f0c55b85950b8220744218082804b001c08e852100362ed45ca8c75178a00945df8041148613aa020cbb5142620c45de85cf0d1625640828bb902ba1fda012cbc1177e00945da801b023a001c63a8bc3079a0104058892880832f0c1e682f10c6500965da80071486006c003811d172a14845e08bb5177e129426f8884800f001c08e804116322c7c5908b110a42006c5da8bc500aa2ee441e8571010a0f7c5098b8b171e042c5db83070186258451a8329035a0704081809f09b20bfc5df87a91786031c01240c3976a284c0b98bbe804b04ec5df8bb90ae227bc30a81e1004a222204fcbb50206284c5dc8bbd050e04bc2e7889b0eca1d842a88870810b006c5da80551782044a02ac007023a14845e281ab00822c845da8bbf142628d40b94007823a010458c8b1f16462c84588852100362ed45e280070fda2efc02a86a1042e027c3524055977220f42b886bb04b601545de8bb7010a0f7c5dc86bb0ae220f412a81130da20f2443583f30f961012042c1ad0e0901565dc8bc10b2a2b8421d400791ae04740208b19163e2c8c00d8bb502222ee45df800711f228ac09584450656082a003cbbf003604445da8bb9107a2f1407d83df176e04740208b19163e2c8c5908a1311f2001c0d681bf0382040c095822900aa000c3b186a306a604bc3e580f309b20bfc20b83a7093e0cf407e887712be19ec04288891671015647c8b1f0185001e020811d171e2e2c00d8bbf176a23e45098111177215c441e8bc501f60f7c58c8b1f16462c84588852104a21f2c2e685ff11fe08bc24f805509b204b430a89ef05a6085c35687e510c212641e487a3022a079c36f8bc3032a03cc4a98109021e10dc2d28319012a001c1af89d905fe0e8a061ca130ae2030c222412d829204b2097cbb5177215c441e83df0e5a136c086412d8d4e079a088cbb705b62f1207dc8d7178204740208b1f16462c4400d8bb501f62edc16d8bc481f72ee441e857115c21b0c334858f09c604442ff409f92c21d1a04bc3eb02b101565da883d177a173c2d6876d10e204240a88096808304742908bb5178a01045098055013e13ac1be837b10ee28d42e0409f978a01545da8a1300823a6c7918d79098204bc70384d30a8a17f415a8bb90ae2006c41e811d0a422ef47bb812d0b9e28843458ff92056258451a8bb71b220c140d68fb7060e38741268557028a2efc7c68a790a8610cc28984f10a322a2c39f85a10bca13cc31387090bc625dc24989511f2e3e0426b8037051e0cda02ac01b176a04bc5e0811280833a6c7918d79098204bc70384d30a8a17f415a8bb5177215c400d883d178a04742908e7103e62a2c2d0813507be284c0858d91026613ac26c82fb1f6e2efc7c6837d06f621dc8158041003604745e2812f0a4204d41ef8133177e136433e902b09d60df41bd8877125a3edc5db8bb514262ee42b8883d02163a6c79184c11c0e134c2a285fd056a07cc54585a10b9e0e5434585ad0ace25844f789f50de604fc4ab8e1d0aae04540a28a790f9605643b58251083e1ccc07d8ac710d501067bc84f300822f1409a8133176e2ed4186809e808338740898557028a057c3b58f2b0bca04dc3e583c901e61aec359813b0b9a23fc28c849f15de10642a68f8100aa02847cb8463084e0e2402041379e461794279902b04a211ec26b80fb085e0152020d00b008104ce5e2812f026a36445db801b176a284c5dc8571107a042c1ef8e9b1e4635e42608e0709a615142fe82b503e62a2c2d08e71023a14845de8f770266173c34584f31ff2159c815896113e61bcc7db8e1d177e3e342ab8115028a150c219862514f21f2c2f1876b1e5617943848977092625447cb8f8109ae29741288aef035a093428c4135825e006c5da8bc1022504ce5da8189177904be5e282db176d04b65de8a210d1d04765da811d1426235c1bb8bbe825717843f787e2823b2ed408e8883177d047e5ba86dd10a61d3208ecbb5023a2efc46b8a2b122e25644968bbd09b22f141ef8988823b006c5da8bc102262edc16d8bc4822b2ee42b8835b03462d5a012c8b70ffe127c38c8024822712bc5dc410b976a170c20641038d022ee200dc01b0a3e2f12018c0311fed035e2fa88c2814314bc305408b8ffa1d3a041cbc3156e21ea01ecbc310a61b7457c81b48037020c00d8bbd00da2efa00dc01b01062ed45098617007a137c5218884807b2e5412f896f177d006e5df803d178a06ac041801b01162eda00dc0a103560b4431c821709be006c1868bb6814301b45de401b9786))) (q (ReplayFast.packedGroup 6 0x7040df891f05fe1dec38b84470dde000c2df8056810b3cdc04281730936235c29a877f1786402c2f186f7018a118c31d87091af625dc5778a290be2012c08e81371f2e24d44a88160818b23e40b28ab111260b5a054c5e701b5006e5e28bbd1782148c00d80a911ae03145ca84cd07be0904496885b05f62efc5e1884311762edc57c8147144e072a062c01b09562eda057c3d70e921bac12c89c88153006c5de8bc105de148c05484cd09b20f7c120892d06f60df442d834f05f60b0c43b8bc31086094424080af0fd22edc1838125006e0da430f40af97820f7c1208bbd099a0dec1be887705f60a2c2b240a9972a006c2558bb6804f1b745b68a2b01ea2be445d810501c20cb40ba401b804e235c0548523177e28ac0628bbf17820f7c5de8523003608d4022401b9782009c5df8a2b1f1a235c05483df177a13642918fb7003602bc4098c7515b2214c3c388250d5a030c30c832b1772318422c855306aa22b4459856f0ec60d4c4db84a30d660cf40af8158815f206405740c597862dd445d8bb708b2139406281ce815f2f041ef8bbd046a0ba443f808f871a0b5200dc8bb08b213940628bb701961b740478ff91e6e126c791860f1c3a151c738800b1b2205442f582990c3618847bc8e9b15161dc409985e3176e2f042318bbd036e1ce43bf8a7302b63e5c4bb862f027e24d4263804b0c96006c2f880af0d5103163c38524811f0bb40d58afd0411009e5df8bc107be2ef426c8523004e17440228b7506f60df41238bc3032e115a013cf230c1e38742a38e71001602a45e0890b1c0e084c5dc855711ea151414c861b1f6e3e345df85231ef22ef47fc808f1e46183c70e85471ce2002c0548bc11216381c1098bb90aae23d42a282990c363edc7c68bbf07be2ef426c82ef0a463de47fc846300c610dc12888e306be0d743e5848106ce080c17f82fb02aa13d427d8143004e204c56c8b8d17262edc102812501ca402c6c881b70e02168459881570e1217940da8ab2811f2f0c80486dd176e36443fd81b70e0216840e78ad910a61bec5c6878717261e040a0852506d21fcc3f587f1045e040459881d50e12055c55c860502e204c4191808f024203fc503859d13a203120eac21311ea151414c87010a8e39c47bc8bbd1e46179411a8ab3036a13aa0e8cbc1203640745628401136d04062af865b15e204020e7cbc107be2ef40e4c6a9046a07040df8690836b17a45218d7a81cb1e1c37d88530fd2109c1e3852506d208bc01b824b0bfe0ab40238646804f2ef45e083df00c610dc1af835d04060bec128848109f6118c791860f1c3a151c738800b1216381c1098bb90aae23d42a282990c363de47fc8fb71d362a2c2d081b50e7217940998bb70c1a0b94384815720161b740134063838206fc17f83db073d009e065890b17720f7c26c82ef086e09441af835d0f9612041b3820306fa0bfc2b2806305f613b4189899709aa13d4218812506d20f141df8319004e03cc1b283c9132a0f54023838b01c902a62918bc1172a1e341ef8b19177e04ac0548bc10c1e2e2c5c781c90a462e540428bc308c6402c7c68bbf09363c8c70e85471ce2002c74d82b51e6e188426083df177a13643c68f791ff23edc5dc8e070aae24cc0a28bb70a8a0a6453280cb15161ce43b8877f026629cc0ad85e31f2e25dc31d8a29009604dc49a84dd203e1d444a887490dd6073a0e4cb1917820f7c5de84d9163e3c8c3078e1d0a8e39c40058b951d360ad43c68b8f171632b42918f791ff23edc4858bb91c0e155c114821311ea151414c8a8b0b4200cc5e1900b08c62efc7c6812b03a206b45db87fb019636440db87390bca04cc2f1863b039202847cb89771452012c09b893509ba407c3a889510e921bac0e741d18a462e543548bb6839f0d2c10b83010626247c3788447040907262a38e71036e1ce45df8bb90aae381c7918e1d02de2bbc6bd8571107a23e4515816505ae127c0e487a3021900ce3078bc112162ee45db8bbd09b21aa40d681c1037e0bfc5df86dd14560414244828101ea22ec01980e103a2126436681d513660ea455d884d13b102be0e081bf05fe06b43078e1d1c0e032c3fd86dd1772155c5e083df09b23a6c7388aef1af620f411a834b12e6265c2138369015e0cf406440a985da06ac06187ed0da21dca042cbbf1456235c5b6878d0256045c08288bb066200cc22c8ac1010a02a20dec6dd177e04140d8c1b107e506de2f58e1d1772381c2ab8ad114c906d610988f514ca2b4417487350c1a363a0d9c105036303d419641a981962eda0d1c65f0b25068650483fc832b2cc42f28194833f04d40ab419d85ce06ac30641739e6e27a40b9419b90be0cca018d01f006218020ccc31d14a21a4a0cac70902ad05863a88160806300c47fc419382a614520c0c5730a29054e0a9857282a305442b9417f8d8e161c303857c82b71c24050854302b505ee51684f882eb0e0455741179456045a0b9c49b025d057679b8a7502b901ee03d81e682df05e4388416787fe10442624161a03e13720afc80710ed057624d86f682b73de4539415792ee0b2431d813f02ae24d209acf8d026901063cc804082af28a402584c682a7130429c86c482a317ac11d8346829740941f8404ba0460fc2024c04b009105267ff900e827f40ac2814137a05617e209ac5c70c11) (q (ReplayFast.packedGroup 6 0x79c03788b1047e2bc44e68682810704b45df82d1176e08d416f82fb05c6011418984f5022204ac09383bf0c3205640418910825b013c5df410581062442059cbc500aa2ee400d811b020a02cc40c875a820b006c0278bbe814b3a6c08240579ce2387470381130519015608d8bc5014a01545db805682532b84327865f0ad2256a02bca2700ad01560528bc500362b8408d87ed0da201545ca878d05d22efc5b6891f0fc2085c5db85e70f7a032c1f282d9035a07044ad85690c9e126435540558c1e02943af801b0daa402c4358e1d0eb239c4005875d178a2b842ab811b1e463edc5df8ad91d36206415a80a91c0e084c4998153028a0a6453287010e72015408d8bc5014a2efc56c875f00361b545e183eb178a07245db4055977a3ddc3378b55141222844ac85431152086433680550da21fb44d689ab162e1f8410b87b10251015602a8a691fee3e3407241298b8a26ba054c2350ba9029608d80a9014a2e5442a8bb6818b125c1c740a58152006c08d8fb7014a02f406684b90252029406680bd01522f1400d811b177e04e45de82410e962f0c08780c482533fdc5df8139177a3de47c68bc504821d2c5e183612012157c30785571e4638740878e9b02520fd41fb8409049e381c08982131af624cc0a98193028a0ad40968a8b01ca1cfc6c7808912d504a65e2824105f60a2c2b281c1037e2702074c8fd0aee168a052c0a9014a006a060c56f141502961208bc502362efc07480c1014a046c5e28241177e1d2c02740a5977a2d5450480a481d32b840f387a30ade0dc40aa80cb176d02a6054878d01d22efc5b6812a81d3006c05480e90ec615bc5ca8bc502362edc065823502a903a600d8ae1176e032c46b81310dcd02a600d8ae1177e05d45df8bc50036046c054815f17860fac5db8235008a04ac3c381c881532f1400d8ae102362edc06580a9018215bc3b18371046a0552054cf230c1e38742a38e711b2205442f58299176e032c0548ff7177e2f1400d8ae10d86046c7db81e710ae157c44e80e90036079c5df80a915c21b0c12180b3009d03a65e1900b07d63e340748ae10d862d545048959063614043fc89ed04f903a67bc8141171a2e4c11a8045031e27944f689eb14461fe434681b90e2a2d3c023894b08ca0c8c174871d025203a20c7c1e7113a157c42b8ae10aae1f5c7c68f231c3a002c30d8d910bd62edc06587fb178a3edc50a8c9f13ce284c3fa8d7b120625940238a65160a039455985e906d6381a0bacbbd027209ea0b0c92d0a4d038e123824917862f1422b80e3032d057e2f080cd017a1b741788b75021e2edc4cb812b01961ef411b8789126e19320aacae10d8617543e68593035a13b20a1c249048e0b1c1c741419c3a002c30d900b178a3a6c40c8a8b01ca041639c82350baa06da054cbbf178a006c57086c302360f7c054811b177e2f141ef84d9020a2edc0a08821025608d433e4141978a0f7c0e441058236006c5df8bc507be2b8436180c3176e032c0828813104a18d41a9813281532ef43378b55015104e65aa8a0911422c92099c8d7026326743d54105978a0f7c0e4410189b22f1424b806308da238c1af835d068224b41b340ff879a1e6c05a85a281eb07245db40e1976e2dd436e80bd019a04ac2f0810f046e063c4cb838d0ac902a650488a112b21fdc35b80a90ade1d8c06181a280af072c065830704820fe449b81ad0499006e5e2801b177e01b402b84ab176d036e51588d714121e9445d8af9155a1c5a062c24107be133417d837d06f60a2c4df40a99412236c44981cc80af015c5e240858272036a02bc0570a46006c5df81a900da1d6a02bc60f1c3a151c738801b1ff22f045dc8e0700ae3ddc0428b951d3602a45e1900b08c62efc5db8d910ff606dc39c8f8d11ae282429a8fb71e46151c738800b0426155c47a85450532186c5ca8e9b151616842a185e50e1a178c31d8d910e1225dc514804b163e04dc11480c5126a35ec26e8aef203e05e43888730815302143c680571772006c5048b6b097a2efc46b86e115f228ac45d80f5155a07840548338810b015c7bb8f230c1e38742a38e710016381c1098bb90aae23d42a282990c36006c7fc8bc11f6e2efc2a180ff00362efc2a1895900ae3ddc791860f1c3a151c738800b1c0e084c5dc855711ea151414c861b14123fe45e08fb7176e36443fd81b7160a168404285e50e1a178c070900908c6235c57c87a500da28ac45d8aad1d361c5c4358a930cc6040447c8444820335ec57781790e222a1c4bb862f027e24d4263804b0c9625447c68f9681ff2f0c805846300da3a6c54580ff0e723e3407240ff836e3642072c5a1032903867918e1d0a8e39c40058e0704262ee42ab88f50a8a0a6430d8d91036e2c142d085431eee28244ac80850bca1c347fc8fb711ae2be43d28a2b11762ab40b881571f1a1c22042cb750a8e1ce474d89e310262b64412852502561efc3e183530d35015e00d8bbf1782015c1ef8523176e01b40e440579e46183c70e85471ce2002c70382131772155c47a85450532186c291801b14123fe45e08fb7172a32b45c58b8f1d362a2c2d08b1f163208a45df8f8d176e150c3fd8d91036e1ce41368085177e1e34095833500ae2ee41148bbf11ae122408280f5131a122a02bcbc317822ee406584d91412235c1a586a9042e) (ReplayFast.packedGroup 6 0xff41e1832b0ca62664017842b08ee1f2c125400b978a002c28f8855176d002e5df80370016006c5db80cb00ae2ee425e80630a3e002c01b8bbf00361e343a28bb701962da402b8bb903f625bc0d081b3033600ca031cb690f1a04ac08b80b911ae28ac12b81e1010a0cc2005cbc5001612ac5db400b80162edc06580578a3e02a2005ce9b0c1e387470382131772155c47a857305322a2c79185471ce236440db873904da2edc06587fb00160ad42d08bc300ae118c00d8bbf006e25bc26c83eb20163edc28f80631ff2235c51581a1013e17b47bc8d7b0bca2bbc0bc816f026a02842f189770c7628a4025813703f2137480f87511f1a0ba4049834b065e26647cb802f06260c04093895108ee1bac3784063977200dc3c68bbf16da04ac4b7801b168a0cec57080ed14b229bc534886b11ae28ac19583271206079c2b488ad059e078202bcbb705b6183c5df801b178239c401b8bb70196151c28f8d91014a3c8c74d8e1d02a217ac14c8a8b04da002c15a85a11fee3edc02b8179023e04d42f18063035a1aa2031cbb915c21b0c3c68b6d0256402c04088570c763e347db896f168a03b4031817902b625dc5148bb915c21b0c0fd878d16da04ac0408857009604dc0d081f91ef213740b7901f1f2e1d444a8857b016502060608bb880c72ee452c878d16da04ac39280d3030a1b242f98128806f2f1401b82410a3e018c275837b06fa21dc2b58bb680c700dc0408091177e023c00d8bc100c6289c5db406385e20f34467841d177202d437d882f15c223f44dd80e90ce2018c2ac867f094e27c438f831e812300dc5e180811789018e5dc80b50ce220bc4dd8729105100de0478bbf00362b6403187810bc202bc01b8bc50a3e030a01bc60f00362efc0478063015e13647918e1d0a8e39c40058d9102a217ac14c861b176e1fec56c87810bc20da436e88530f0e0b445dc8e0701fe06dc2ab8bc50cfe3fe4582851f07be185c6bd8f8d0bd22acc01b88d70c1e006c047806317722f1428f86fb177e02bc3c085e10dba05ec4298ad91456094c19887650202281c5088682806f402406680d7115e0744048812104a20afc01b40cd9e461bec5e28fb700da2be41858f790abe0392057cb750f0e149436e817b0f36214c56c8bc105e210741e686790276168c4678ab50e7a158c3dd87b7140e043c341889d15b615e2031c08f10a61e1c5df8ad900362f1428f80e109b2018c01080c30d5a250c2e84063978603847c68bbf0c1e023c3c38853178a0fac24d82ef08c6147c8058e1d0a8e39c400582d100363c8c7db8bb91c0e155c417867f042623d43bc86170ae60a645db8d9114ca35ec30d87fb0bd22c1455985a104da018c5dc808f00361bec3c388530cfe18a43158bbf15b20b4431a8ae10ade19c4066813280c73fe4071877f1e6e08d40368063086e0bec7bc835f06ba0b8427d80af01c9038e5e286f702b6067a070c01b011e2f0c5e280e307d62f1401080e081c72f04805860f1c3a151c738800b011e214c3c38bbf15b2006c7918bb91c0e044c05a86350aae1bec33f8ae1042635ec2b788f50c5219c40a98299176e3644084861b0ff62c142f48ab3019a3e34791855f1fee2f045e28fb710ae03940368f78819b2f0c5e283eb0a3e214c3c380cd0bc21fbc35682150fce0a5c18880450dbe1c8c39080e302760eaa070c9431481023e5e28bb70196023c1ef808281af147c80d901d02e22b1c07040579772155c5db8d910ff6015a059cbb90abe18f4565886a811f2efc5e08bc5011e0204027408f976e032c5e2851f01523a6c3078e1d011e36440a885eb05322a2c7918e710a8e2edc065851f014a09b400582b50b421fec5e08ff71f6e2ee470381130aae27146bd8aef1ef205e408f816f026a028405983eb01e9031651588d71412025e4ac8a00811f20645e18bc507d6020e28f82e9148208d4047408187d6196202ac87705a9006e5e2801b00aa2ee45138bb680df03145e2403b89be08d4442401b80aa2ee400d806f177e2ef450488a116aa22a44e1895902722f140d5811b0076046c040403b81ae1f2c56d8adf012e2f140d582ed023609441f583f507ee2f0c20486dd16ea062c0418bb70fca00ec3858b930215025e30c8097009d030e5e283df0185035e5de88a114122d5446b81cc81672f145e1900906c2055a041c11b046e20842ea406f80aa2ee45e2806f172a0b6c5db406f80aa2ee408d806f177e02065e28ad90152032c5db406f978a01545dc83dd0356006c08d806f01060fac04088d7177e28ac0598c75171a206c410882517260b445db86b9046a0bec02282e309f613d409581110c320cac0fa8c6115e61164385835511660c444de86f48167006c040811b00aa2f145dc8bbf016620643ad40b39456235c178811716ea035c1984081978a020c1f5805517720f740d582ed0036046c181825101020d7c1ae848304060bec5df884309f613d405988210fd204ac3248bb7060204944028104816718345db40838036013c5df406f978a01545dc83dd03560bb400d811b063a02cc41080830166208418e8bc500aa2ee41ee81ab0036046c12880810fd2120c037849702860bec5df884309f613d40958bb705c60494402810480df02cc5c988251042206c5c68c7500362f0c36e8a55177e2dd43cd87e70256199c09d822f0ac6)))) (q (q (ReplayFast.packedGroup 6 0x10f42b780c3000e035c065834b042e0ba430681ad0f5a02f2061cbb71336001a05ec05f177d02ee16e8565037e102205ccbb9106a1622013cbbf0f5a009a055cbb90aae387470380ab1d36185c5db8d911af61fec15b40ab9772381c0198d908153048c45c409b96ea25e459b4061977e0c6c03081e680eb2edc6c887fb018d013627084df0cda053426140018002013411a8557000e002c413881b10422ee4174809b03da033c043807514f62efc05485571772001c5e280ab144e2eda055cbbf0002013411a80070016026c0438557177201d453d8bc51042046c04240a993720a5401a82a30fce083c36b8bbd145602a2042c92b010a19f203ac007000201342ab800b178a01dc5c98b8d1c6638c43b784e109be2ef450488a100ea2efa04dc557000e002c5e28077020101d617e8bbc809b155c5dc8bc505b62eda000c001018a2efa000c00700022ef4005804d0aae2ee41738e331c621dbc1108775046a20fc03a81c507820efc50a8bc5177e002c11a85dd17820b9c561809b05e2147c0cc84df046a1d6c31c8021015a1cf405d84c911ba24944fe86db01f62cec1914001977a155c5e280ab06fa0002055c09300162ee41738bc1089e13bc06084b30b91026e0658bb6809b0134003800b177a155c5dc823506fa17745e08000809b2ef4003809300162f0c2ab8bb905ce08747198e31044208d426f8bc5018607f41df804c80eb2ef426f8093009b11241d28075009a086a042cb7512f101565de84ef01260be4135840b01560e8a01bc0cf007900c64cd87630e4a02f405f8af917860fac6308af30ff6002c11a8bc11ff2146c26d80e90ef60214471827b141201b449c856f15ce1c5474d859f093e00c402a810c80633e3436b900b1cba38741378e07042624cc22d8a8b0206155c5158f370a8625647db827d0b06364445987d500c600cc01b8e870b6e05cc4f48d7b02ba29d42f181eb0e123c8c08e8977041a14ac7cb803080ab06441124049835a1bec16a40258f5a286402f4015800e046c00a804917820092024c3e10f6900f60038025804a00045de806d177d00960008101178a2edc4cd82e9046a032c28f82d5069607040d6821707de1eb401e8101178a2edc4cd80cb0a3e0d2c10b82e9046a0b540d687ad00022ef446b8ae114120eb41c98024807b2ef417488d715c222840e186e5008e2efc02781e900be0c6c071400182022f145db800b13360ba411a80cb0a3e137c049883f043e2b0c02a8001001620fc080805503b6011c079803d172a235c57083c91022095c5df400185aa0d2c25581bf038206b443b821706260c0417f83ef138200043d684cf014e0bfc0d681db008e03cc46b8ae10b26020444587670f8224ec0f8810510020a94154816d009205a4091802f0826103c2038119100a07dc0d2846108e206ba01ecbc5176e002c080883f00aa076c02380f30a3e026c005883f020201540ed804701e62f145db851f002225ac01e409b802e00f637d84df046a2b8404083c9101a20444098943007901565e2809b00aa285428f80b9020e0fac0278bbe807b1a4c01d84c9063a210c01e41078d2605845df40b9972a0ff45df409b80aa28540808ae111ae002c41f80f3046a0ba45618bc5176e266c065851f0baa0b541a584ab038206b410b83ef0f5a02040e487ab01722efc04d8376820b05940a7405582022b8404982e9046a2edc0658bc50a3e039c0c4850d093e11241bd8a4300a904065e28bb9176e002c16d8101004208e417481ab046a032c28f88d7020a010c1f786910c6e095c5df410597720b6c01082e90126147c5df804f07d607a43a38527062904065e28bb7177a2ee416d806d177d025e515809681ff0bfc46440f7874a00bc026886e804b077401240f58cc21e8c0f386d30b3503c610b881b0695021623a8084813f1eb4432809e81db1b443fe87e480132ee437d856f01020a7425d84bf06460022075c6c700a503a64218b7516da07645e140e3977a210c33e81d909c22f04450818c81c31bec03b8bc4815b019405380ad17a1037e003800b05d2087a06bcb6d177d02de07980b68067041c70e85570065034e5098118819b049c1df80f08187145c17b40c1846228ea00dcae11272006a029ce5d160a014c1cb40b996da2efa05ac52d0bfa151c72e8210811b023409080ea81672f045dc844f0b9102be26d889e8153256458740639c3a018a052c62b0aa5014602882fe814304dc26e80998542046c0fc4085810a11e2018c0990061027e50488d701bd02465b68a2b12de22b404782cf0ced023e45688cc810b0a244b14031978a0b340a4863f029604dc49a803109b9005e04483ef0482147c4b580170d21018e5dc8e070d61017e515889880af17843ef40379562231a00dc56f1211002e5df800b177a006c062403395a205fa016cbc1090e058c02f874080172efc01b800b12de006c016801914561562016c02d177e00dc005896f00362f140108a2b0ab100b65e28037176e00cc0168bc309fe0224120851f070e01ac4b5402d806e2ee4005882f0df61e4c5df896f00362f043618ae1016a18d42c6805703f625bc5ad8b1b13e200b407b4057929218a4515855880672f0c04982e9177e00dc00581cb0f262db442986ad00362ee441783630c5618a44b7894917820f6426c844b0df62edc16888d71456) (q (ReplayFast.packedGroup 6 0x18e0018ae28077000c01d405f8006290202ec2350006262202cc00b107d015672e80ea8067381c019403980720262005c00b000d00e600184c6802f000c00b40358006059a017c003027d00b600180b0804b000c40c40238006296a00ec0030d210066001865c801f000c2654009977e210c43a4003978a2edc001899b000d000e5df80070006032c5db400380462f0400484db000e0ba411a800b07be00d428f89dd05aa0d2c00181ed120e21dc36e86d100d62f0c267802501aa13ec5de8bb7043e024c1778ac3067a0c041d1801d0892028c37840038012147c011800706962f0426d82e9046a002c1ef800309021214007806b099e00640128bc30dba06c200cc4db177a024c561833d074602b40518448801f008c5e080030902002411a851f000e0ba416a846b037e0704005807700920d2c4ee84db07be21dc04383e900ca2edc189809f09b61c6c2058bbd0a760bfc02a8804800700640d080190046001c004800b17820f7c26d8235001e2edc28f82e905aa06fc0e0807700920d2c01a89dd12de035c5de82ef15860bfc26780030f3e04ec016833d083e0ea4224801d00f203743ec8590805b002428f8235000e0ba416a8bbd06962edc0498019019203e406983fc8007008c5e083df0012136c28f8235000e0ba416a81bf03822ef417f84cf00162b0c177800f176e0d2c01a89dd01ae03b400e833d0046002401a8007001608d428f8bc107be136c4ee82e9177a2b0c06b892b05aa06fc0e082ff019223a41b4843f178611dc0018a2b02f900760538bbd06262f0426d8007083e00e41d4844900f219ac05183bb0e760ef428785088033008c003800b176e01dc58f8b2300322c8c58f82350a3e008c00382e9001601dc024803513ba035c0128bc315f22ba200ccbbd003220fc05b813a80332c8c58f8023000e00240058bc107be136c11a800f0a3e0ba416a81bf03820d2c01a89dd12de01dc06b8bbd05de2b0c17f80ed1256006424f833f067a0324474836903ca1f8c001808b02fa1f144f2871480332f0426d8007083e0ea42248a390146000c39d807a8013008c5e083df000e00d43ce8853177e0b2c00582e901c201dc5ca844b003200240de8bc28033280c02c801c8013008c5e0890b006a001c00580e100ee035c3ce8bbf12de2edc5ca82e9059608d442983df0a3e00945de883f01262b0c51d80f3005a0dd400c852506d201f4414834d0ab2200c2de80a9106e288c2ad8009053d00b60118bc1000e002c03b844b05d22e54165803510a6147c0118007177e25bc3ce80d71456110c5db805d005a1eb45e084db1786125c1ef80c511ae0ff4583832b177a285432886531116037c046802f096e0d1202ec0231782001c00584db177e238c1af839d06ee2edc504865102322ef44408a3b01fe0c3a02cc8d70f5a2efc0038bc101ae25bc5158bb70886023c5008b5f03ce285436f80030eaa1614046828908560cac14240279782136c1ef83b1004d00b60118bc107be001c28f81ad0df62ee40058505015e136c174845104ba00b403383b103bd009e5dc81a70059008e0038023177208d428f802700462ee45df8bb712de0b9c11a81ab0a3e032c0ce8637004228ac2ac4027977a00945e1857f033a2eda011cbbf000e147c01188d313b9008e02c800712de01c4011844b012d008e28f8031046a001c1748059177a137c038804905aa008c0e081bf163e0bfc02f83fc804701645de8031000e20fc079823509be024c1748881004e2f0c1f483eb12de00d406b851f03c60b541a581c1037e019417f80d500be2b840408bb700462b84018883f01e608d426f809305d222041f480d7093e104c1c28597162a1a7c49581e7000a0a0c1878062804711241d4803907820efc134802315c20cec048889d00ba08640ef81ed027612b2011c08b054a0aa4155816d030e0ef40b481830e7610e446b88bd00e6195c1dd802312b603b42b4842c814303cc1748093022a0cbc18a830f03b600145ac4097806208d45de84df01260ba4440803d14560f0c1be80f70a7501c60658bb680c7011c2b8864680bf2ef40498881142a0e8450980f6804f001c4b7851f046a0ba45db80cb13ba01240134059804a06f45e1402d800e2ee4179802c806b2efc4b78a2b176e00d45e1800709562e5400c8558806b001c0128bbd045a0df40358bb70a3e2cfa018c00b000d009646b8bbf176e001c065800b05d2030c11a81dd0a3e02f403b804900da0d2c25582171ce2035c0128f231b22030c2f58e1d02a2001c0058e5d08b601b474d8a8b017a01dc11a8bb70a3e0674703803304da2f04174860d09b63e342558e7100c6060430d85a101960d2c10b804908c63fe42a18a091f6e0fac24b803100061c943b1812f0bc6016439280bf0a863c8c7db823510d200d449085b701e605e408f80810e122c1c4bb835d0c5e03247bb8a731f2e2544325804b0142407c3a880db2015016621580590f961da420d81e5093e01c438a80fd0dfe0c5c11940318062001c0368bb70a3e12ac065834b042e282402f8b23012d00c605e8bc1000e0ba45db851f046a01b430681bf01960d2c10b80c3001601dc02483eb04d6021c2ad809e804b068451587ad10ca00945c786e900621cca02cc08100b225a202fc0d701da017a054c0a9176d02f60368235176e147c0ce8bb91412) (ReplayFast.packedGroup 5 0x2efa004cbbf12e218a45158558800725ac0088016800300c40008bb917822f141ef8451000e02bc03480270b92019c00a8073018a2efa000c0011eee2ef403480311782001c7fc8e5d1f6e3c8c004801f1d3608d45e283df0a3e2efc7c6800f0a86381c01482131ce2084405a82b5005624cc0018bc5177e147c11a8001177a01a400380c501b6205c57c806b0092243a001c45b1786402c5458463000500ae2e981a88053007c5e2800709562eda00fc001177a01b45df400f800e2f040188063035100265e28d91176e001c0188e5d001200045de806d177d002674d82db133600ca000c001001201b45df4009978a2f04003809300ca136c1ef805d00ee0dec2044001800e024c5e08bc507be00240008bbe801301dc28f823500ca034400e400197822f141ef84db00ba001c5db8bc506f60df44b58069000e00c40498bc1046a002451d82ff0c5a3e3400086171af6130403a85451cba116c2ee8e07054e03640298f231ff23edc30b8d7b0982001c03a85450bfa00c472e845b057216847bc806901262f0426d8881003e2cc42f1826301e617741358bb7178a0f7c28f899b1046204440f867d01560d4c2f2829f0e1214944bb802c800300245db8bc10c2e001c018809306fa01a41bd8f2314760bfc31685dd1c0e136c13180f30ff636446bd8bc51ef23974000896b1336208c4088e711c3a02ac1a9807f02dd00265e08bc507be136c02e894310262f045e283df000e00c4049806909b608d413185dd147622040798f230012003c5e080070062024c03482351476136c13180f30bba2f141ef892d06f60df417f8bbf037600ac3e588d71486250c2e08a2b0a4e046c5898859108600a45df827f07f60a244c084a1028e23dc0bb858e801f2f045e284db07be0172004c6fb06a604f43af87650ec200fc496837d05fe2efc0e082050012046c4a14009801e210c4a18b8d172600bc46b85c11456281c03c8bd303ce275c004403f9782136c5e283df00b900be7c68e07042600c472e82110bfa24cc22d861b0df6155c70e80f317822f141ef8f79000e3fe47db855b04a201bc2858403201202e480d8d7b028a01542d08b310bc618ec017804b145225dc38485e5007d00ae17f8bc107be2efc4968007012601a452189430a4e046c2738029805600a4073406985d2001a019c0331771018e174823505aa018c057816b038e01a41604073977a01cc5e2406585d2019201fcbb71b221fec01f403981960282005c2e90016087a017c039005d000e5e2800301c901860308bbc80831bec0204079811e2efa03bc003010501ce059800680e3000c4e0406b823603c2032c00b0181))) (q (q (ReplayFast.packedGroup 4 0x204c00382e9177e0b4411a8b93171a046c5e2800100620014513856b177207045708017135e2ef443989590015001600188251026001c1748bbf05a208d45c98b8d000200c40048bb915c226bc00280010006204c4128bb915c226bc410800705d208d408d8bc5177e00c4496895903d2026c5de831d07d60164561805b01e624ac0f74005801e00240008003102620945dc8ae1135e208400382e9177e0b4411a811b178a00c426f809300b22b0c07980b90792011c08a864701ba001404281ee801f2ef4439800b9412074c261839b09c2025413180f3027a02e41e487650ec227c42328047064203bc47387068013002c5df8003000e206c41083c706d200240368bbc80172efc1688bc50356000c08d8639062608d4171800705d200c45e183eb0046002c04983dd047201c408880430199002e5df806d1779002611a80010b7a00f2001cbc5177e000c0048bbd0042002c5df8009177a2f1428f8001125a00ec027400b94561562004c06d177d000e5df8009000628ac2ac40039772000c0048bb700022b840038bbf00da235c515804f177a17b45e283eb0c2e214c37d8bbf046a147c02c800b103e00e4022844280132ee40528bbf12b22ef44b6892d177200240008bc500820c7402f4003976e2f14003800f0112000a007cbbd00da) (ReplayFast.packedGroup 2 0x7417f80f3001200d4005831d048500460018235178a147c0ce8bb6801f00045de88a11412256446b8a2b013a006c0f38061009a19f2005cbbf16ea1b740008bb915c2020407a808b00ad002611a8bc3004a00ec02882d4800b00c4174823515862f1400c82730aca02ec0df83f50039000e5db8003104a)) (q (ReplayFast.packedGroup 1 0x2ee400382e9046a2efc28f803d006e0034009848d00920b7410b8005009e1eb41f5800e800b00040088bb915c2000c00382e9046a00c402c8ac3000a) (ReplayFast.packedGroup 0 0x2f1400180110002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800a000008080004000000000080000044010000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800a000008080004000000000080000044010000820000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800a000008080004000000000080000044010000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 76, 86, 90, 115, 158, 175, 183, 205, 207, 219, 234] 0x4000800a000008080004000000000080000044010000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
