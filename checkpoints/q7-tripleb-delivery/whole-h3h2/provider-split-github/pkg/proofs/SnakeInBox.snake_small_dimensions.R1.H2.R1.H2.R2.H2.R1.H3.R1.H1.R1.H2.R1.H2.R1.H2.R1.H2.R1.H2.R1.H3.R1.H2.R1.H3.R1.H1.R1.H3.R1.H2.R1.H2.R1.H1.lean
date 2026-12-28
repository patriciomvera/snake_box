import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x19631461883)) (.fork (leaf 0xc217c2b84f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x5)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xde1ac3384f) (leaf 0x139842))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xb7d68236)) (leaf 0x1ce2dc538a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e636c69853)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xa213c2684b)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1021e43a859) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x124818)) (leaf 0x3d85f0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da3746684d)) (.fork (leaf 0xe619c31823) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16e27c4b893) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xc7d8830e)) (leaf 0x16e2d459833)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1d21e434865) (leaf 0x1358ba))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1ea3945a8a5)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14622c41803) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe2dbe24e)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1021842c851) (leaf 0x12d82a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x610a212422843084)) (.fork (leaf 0x1a626c49883) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc0d7a2f2)) (leaf 0x1da2f45682d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae31c4b857)) (.fork (leaf 0xe21a433865) (leaf 0x10de14266))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2844f81f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1f61ec3583b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xdd5b324a)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd219422825) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xda19416825)) (.fork (leaf 0x1b627c4e89b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1e23b4668ad)) (.fork (leaf 0xf21dc39867) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x122814)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xe21b43584d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ea3cc728e3)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xe75c738c)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0x1be17c2b84f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x5a034)) (.fork (leaf 0x16224447889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x2023846f8a1)) (.fork (leaf 0xde19c2782f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xbcd722e2)) (leaf 0x3a05c0b015229852028)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1ce19c23827) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd219c32863)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e634c59873)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x12589a)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ca1d432863) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1422644a889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e23a4738a9)) (.fork (leaf 0xf21d439855) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcbd9031e)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1f63cc5d8b3)) (leaf 0x14227c48821))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15226444809) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x128820)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 3 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d234464889)) (.fork (leaf 0xd619431823) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x18620c21803)) (.fork (leaf 0x1aa2d44e895) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1d239c71867)) (.fork (leaf 0x1e61dc39833) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4581300)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c23646a859)) (.fork (leaf 0xf21a433829) (leaf 0x110619430))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1be27c4b81f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1021f42e83d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xdfdb836e)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1e635469893)) (.fork (leaf 0x1ca1b432825) (leaf 0x105e04262))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1b62744d81b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x2023c4778e9)) (.fork (leaf 0xee1cc2b837) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x123816)) (leaf 0x3d05e0b816a2c852034)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1ba3546689d)) (.fork (leaf 0xda1ac2682d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11a804)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xeadce252)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1c634c61883)) (.fork (leaf 0xbe16c2b81f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x4e01c)) (.fork (leaf 0x11518f) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x116a2b)) (.fork (leaf 0xde1ac2782f) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb9d6c236)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba35462895)) (.fork (leaf 0xd219c23827) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xb215c2a853)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f63cc71873)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1418d2))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xd8daa248)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1a432863) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16e27c4b817) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13e84c))) (.fork (.fork (leaf 0xae15429813) (leaf 0xc9d8c240)) (leaf 0x1762d459833)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1be36c6589b)) (.fork (leaf 0xf61b43584b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17a2ec5a8b3)) (leaf 0x1822844f89d))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x18628c41803) (leaf 0x148689510))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xe3dc024e)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(filled h 13 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 11 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d232463889)) (.fork (leaf 0xce19431843) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1aa2744a893) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da39471865)) (.fork (leaf 0x1e61d439833) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc2d7e23c)) (leaf 0x3b0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23646b859)) (.fork (leaf 0x1d21a433865) (leaf 0x134838))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1021f43d85d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xdedb624c)) (leaf 0x1f62fc5d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xea1b432825) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xee19c1b827)) (.fork (leaf 0x1762744d88b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1da3345686d)) (.fork (leaf 0xfe1dc39867) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd1d9c244)) (leaf 0x3d05e0b816a2904a034)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ba36c6685d)) (.fork (leaf 0xda1ac3282d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb1d5c2b6)) (leaf 0x1c62cc51883))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x19a2b44688b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1298a2)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 9 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 0 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ca334648c5)) (.fork (leaf 0x10aa13) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x73066)) (.fork (leaf 0x1a224446889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021c436831) (leaf 0x125e44274))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x11d88a)) (leaf 0x15a2ac5288d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x2023c440871)) (.fork (leaf 0x1be2844f897) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0xf61cc2d83b) (leaf 0x142854))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xdc5b124a)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1c234466851)) (.fork (leaf 0xda1a432825) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b22844c889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1d239c54869)) (.fork (leaf 0x1ea1d439865) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xcdd94242)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x13623445883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe65c5388)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da344668cb)) (.fork (leaf 0xe61ac33863) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x19222424809)) (.fork (leaf 0x10e195) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee39c71867)) (.fork (leaf 0x1e61ec39853) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc214427811) (leaf 0xc658523e)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f637c6e8db)) (.fork (leaf 0xe21a432829) (leaf 0x11161b434))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x2022043c871) (leaf 0x145683504))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe0dba372)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e635c698c3)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x107607262))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xea1942a845)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1f63d479873)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd55a3246)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xe21bc3584f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb5d64234)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x2023e478881)) (.fork (leaf 0x10f18d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xecdd2254)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 5 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 17 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c631461883)) (.fork (leaf 0xc217c2781f) (leaf 0x12b826))) (.fork (.fork (leaf 0x103133) (leaf 0x7)) (.fork (leaf 0x11018f) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xfe1bc3584f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xb8d6a236)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1a433827) (leaf 0x10960b414))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xde1ac2784b)) (.fork (leaf 0x1422744d895) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13be704de))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xd7da8248)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe61ac31823) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xba1540e815)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x120810)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1d21a432829) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x17a2ec568ab)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14624c41803) (leaf 0x1448d8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe35bf24e)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 2 4 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ae31c61847)) (.fork (leaf 0xd619c32863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x640a813024043084)) (.fork (leaf 0x16a2644a893) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11e80c)) (leaf 0x3b05e0ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b235c6a899)) (.fork (leaf 0xd219c32849) (leaf 0x10e615266))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1da3345688d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x104a07) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12681c)) (leaf 0x1f62fc5d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae35469893)) (.fork (leaf 0x1ca1a432825) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762744d893) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1da394668ad)) (.fork (leaf 0xf21dc33857) (leaf 0x13766727e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xd0d9a244)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1b435865) (leaf 0x13783e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb0d5a2b2)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x110a1f)) (.fork (leaf 0x15a2744688b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe7dc838e)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 0 2 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1be17c2b81f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x5d03a)) (.fork (leaf 0x14224446889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023846e8a1)) (.fork (leaf 0x108a0f) (leaf 0x125643274))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xbdd742e6)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee35c69857)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xea1cc32863)) (.fork (leaf 0x14227c4d897) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf61cc3585b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xdbdb024a)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a233464851)) (.fork (leaf 0xea1b434865) (leaf 0x130830))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b22644a889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1f23a473869)) (.fork (leaf 0xfa1d439855) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x121892)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x13683c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ba36c668cb)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1922a444809) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xe5dc4250)) (leaf 0x17a2ec4e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1b6334658c3)) (.fork (leaf 0xe619431843) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1322240c809)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1d239c53867)) (.fork (leaf 0x1e61ec39863) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11f80e)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23646a859)) (.fork (leaf 0x1d21a433829) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1be27c4781f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3545a875)) (.fork (leaf 0x1021fc3d877) (leaf 0x144e82502))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xe05b9370)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ca19422825) (leaf 0x106605262))) (.fork (.fork (leaf 0x10813d) (leaf 0x20230440841)) (.fork (leaf 0x1b627c4d893) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0xfe1dc2b837) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd45a1246)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fa3746689d)) (.fork (leaf 0xda1942682d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb4d62234)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023fc60881)) (.fork (leaf 0x19a2b44680d) (leaf 0x1478de))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12a824)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 10 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 1 3 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 17 0 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19a324628c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x5602c)) (.fork (leaf 0x12223c46889) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x2023846f8dd)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12363f272))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0xbbd702de)) (leaf 0x1722a452889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xee19c23827) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xee1cc2b853)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e638c69873)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xd9dac248)) (leaf 0x3d85f0b816e2c853096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xd219431825) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x13e25c0f817)) (.fork (leaf 0x10d197) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1d239c728a9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xcad8e240)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f636c6989b)) (.fork (leaf 0xf61bc3584b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x17e2ec5b8b3)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15224444809) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe45c124e)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 11 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b232462889)) (.fork (leaf 0xe61ac32863) (leaf 0x12e82c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x12620c09803)) (.fork (leaf 0x16a2744c895) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1ea39462865)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13c848))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc357f2fc)) (leaf 0x2f0580ad1542904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23646b859)) (.fork (leaf 0xe21a433829) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1be2fc4f897) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1021f43a85d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xdf5b736c)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b635469853)) (.fork (leaf 0xda19422825) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x114a27)) (.fork (leaf 0xee1cc33857) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd259d338)) (leaf 0x3d05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1c23746689d)) (.fork (leaf 0xfa1b43584d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xb2d5e2ba)) (leaf 0x16a2a4528a3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023fc778df)) (.fork (leaf 0x19a2744888d) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xe9dcc252)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 9 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1aa33462845)) (.fork (leaf 0x1021842e851) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x79072)) (.fork (leaf 0x1a228448889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021c434831) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbfd782ee)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x10d613266))) (.fork (.fork (leaf 0x10210418821) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2844f88f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf61ac2d83b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xdcdb224a)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e234466851)) (.fork (leaf 0xea1a432825) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1422741081d)) (.fork (leaf 0x13e2744d893) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1e23b4728cd)) (.fork (leaf 0xfa1d432855) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xced96242)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11762744c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3cc6b8d3)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x13623c45883) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe6dc638a)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 8 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19a32c6284d)) (.fork (leaf 0xd619c31823) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x13a2340e80d)) (.fork (leaf 0x16e27c4c897) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de39c53867)) (.fork (leaf 0x1e61cc31833) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xe214427811) (leaf 0xc758723e)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21a432849) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x20220438841) (leaf 0x145e84506))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x12789e)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e636c698c3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x132834))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xde19c27847)) (.fork (leaf 0x1b627c4d81b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd5da4346)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21bc2782f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xb6d66234)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023c470881)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x10815d) (leaf 0xeddd4254)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 1 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a631461883)) (.fork (leaf 0xc217c2b81f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x85)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xde1ac3382f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xb8569236)) (leaf 0x1ce2dc53827)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea35469855)) (.fork (leaf 0xde1a433847) (leaf 0x10960b264))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xda1ac2684b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1021e434859) (leaf 0x13be70280))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x124898)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba3344684d)) (.fork (leaf 0xe61ac31843) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xde13c1780f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xc8589310)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1be36c698cb)) (.fork (leaf 0x1d21a432849) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee39c5b8a7)) (leaf 0x3785f0a013e2684b08e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x18622c41803) (leaf 0x144858))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2402803004003004)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x128649276))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2904602c)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xf21a433865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1be2844f81f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xdd5b3364)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ca1a432845) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x15a29416825)) (.fork (leaf 0x13e2744d81b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xf21dc39857) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x122894)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b43582d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3cc738e3)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x10ea1b)) (.fork (leaf 0x13a2444688b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xe7dc8250)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1aa334628c3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x12c828))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x5b036)) (.fork (leaf 0x1a224447889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x2023846e8d9)) (.fork (leaf 0xfe1bc2782f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbd5732e4)) (leaf 0x1762b4558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be3646b857)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x133836))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xda1ac32863)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1ec3583b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xdb5af24a)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e2344668c9)) (.fork (leaf 0xca18c22825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1722644a889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1d439865) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x121812)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x115623444))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ba354668c5)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x19226444809) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1288a0)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1c61ac32863) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x12222408809)) (.fork (leaf 0x16a2744a815) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xf61cc31833) (leaf 0x12c651278))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc4d82302)) (leaf 0x1822c456831)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235464859)) (.fork (leaf 0x1d21a433849) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xca15422843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xe05b924c)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ca1d432825) (leaf 0x105e04406))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1722dc1c837)) (.fork (leaf 0x17627c4d893) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023c4768d1)) (.fork (leaf 0xfe1dc33857) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x123896)) (leaf 0x2f05c0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1b43282d) (leaf 0x138840))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb4561234)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19a2744680d) (leaf 0x14785e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xeb5cf252)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 5 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 16 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xbe16c2781f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x4f01e)) (.fork (leaf 0x11718f) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1181df)) (.fork (leaf 0x1de1bc3584f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xba56d236)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1aa3144a855)) (.fork (leaf 0x1ce1dc37867) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xea1cc2a853)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f63cc59873)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xd95ab248)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219431845) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xbe15c0f817)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d239c728c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xca58d240)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f637c6d89b)) (.fork (leaf 0xf61bc35863) (leaf 0x114621440))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1c22844f89d))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x13224444809) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xe3dc037e)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(bitC h 46 1 5 (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 2 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 11 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1a232462889)) (.fork (leaf 0xce19431823) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11620c05803)) (.fork (leaf 0x1aa2d44a893) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ca38c62865)) (.fork (leaf 0xf61dc39833) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc357f23c)) (leaf 0x3b05e0b015a2a85202c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c64859)) (.fork (leaf 0xe21a433849) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ea3545a895)) (.fork (leaf 0x1be27c4b88f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1021f43d83d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xdf5b724c)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b635469893)) (.fork (leaf 0x1ca1d436865) (leaf 0x131832))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1622b41882d)) (.fork (leaf 0x1b62744d88b) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0xfe1dc39857) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd1d9c336)) (leaf 0x3d05e0b51642904a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1da1b435865) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb255d2b8)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15a2744888d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xe95cb252)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 9 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 0 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1021842f859) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x7506a)) (.fork (leaf 0x16228448889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021c434851) (leaf 0x126645274))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xbf57723a)) (leaf 0x1da2b4558a5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ee37c6b897)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023e440879)) (.fork (leaf 0x14227c4b81f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1f61ec3983b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xdc5b1360)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e234466891)) (.fork (leaf 0x1ca1b434865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xf616c1d81b)) (.fork (leaf 0x1b22e44c889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1e23a4728a9)) (.fork (leaf 0xf21d432855) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xce595242)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be36c6b8d3)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x15623445883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe6dc6250)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a23346588d)) (.fork (leaf 0xd619c31843) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e2644b893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ce38c53867)) (.fork (leaf 0x1e61ec39833) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc6d8623e)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1be3746d89b)) (.fork (leaf 0x1d21c434865) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x2022043c841) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12781e)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e635c69893)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xbe15c27847)) (.fork (leaf 0x17627c4d81b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ee1dc33837) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd5da4246)) (leaf 0x1ee2fc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21bc3582f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xb6565234)) (leaf 0x16a2b452825))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023e470881)) (.fork (leaf 0x13e2444788b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x2b83703e0600ba1682601c) (leaf 0xed5d3254)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 1 6 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 38, 62, 14, 110] (by decide)),(inc h 17 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a632c61883)) (.fork (leaf 0xbe16c2b84f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x87)) (.fork (leaf 0x11318f) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1141df)) (.fork (leaf 0xfe1bc3582f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xb956b236)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b235462895)) (.fork (leaf 0x1ce1dc34867) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3cc59873)) (.fork (leaf 0xfa1ec3986b) (leaf 0x141852))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xd85a9248)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xda1a432863) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x13a2540e815)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x120890)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f637c6d8cb)) (.fork (leaf 0xf61bc3686b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1722dc5a8b3)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x18624c41803) (leaf 0x148689288))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe35bf37c)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 2 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 11 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1a232463889)) (.fork (leaf 0xe619c32863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2744a893) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1d239471865)) (.fork (leaf 0xea1cc29833) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11e88c)) (leaf 0x3b05e0b015a2a84602c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c6a859)) (.fork (leaf 0xd219c32829) (leaf 0x10e615428))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e27c4d81f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x10a17b) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12689c)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b6354698c3)) (.fork (leaf 0xea1b432845) (leaf 0x103e00260))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0xde19c17827)) (.fork (leaf 0x1b62744d893) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0xf21dc2b837) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd159b244)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ba36c6689d)) (.fork (leaf 0xda1ac3284d) (leaf 0x1378be))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb155b2b4)) (leaf 0x1c62ac51883))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2023f46e8bd)) (.fork (leaf 0x19a2744688b) (leaf 0x14685c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x129822)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 0 3 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1aa334648c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x6a054)) (.fork (leaf 0x16224446889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023846c8d1)) (.fork (leaf 0x1021c436851) (leaf 0x125643484))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x11d80a)) (leaf 0x1622b45588d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf61cc35863)) (.fork (leaf 0x14227c4b88f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xf61cc3583b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xdbdb035e)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1c234466891)) (.fork (leaf 0xda1a432845) (leaf 0x1308b0))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722844c889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1d239c64869)) (.fork (leaf 0xea1cc32855) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xcd593242)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1368bc))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ba36c6a8d3)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3ec798db)) (.fork (leaf 0x11e23445883) (leaf 0x14585a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe65c5250)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b63346588b)) (.fork (leaf 0xe619431823) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x15222414809)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1de39c718a7)) (.fork (leaf 0xf61cc29833) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11f88e)) (leaf 0x1e22c456831)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b23544c859)) (.fork (leaf 0xe21a432849) (leaf 0x11161b268))) (.fork (.fork (leaf 0xca15424845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x145683286))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xe0dba24c)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1b635c69893)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xba15426845)) (.fork (leaf 0x1b627c4d88b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee3d479873)) (.fork (leaf 0xee19c2b837) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd4da2246)) (leaf 0x17e2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ba3344e85d)) (.fork (leaf 0xe21bc35867) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xb5563234)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023f470881)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12a8a4)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 1 4 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1aa324628c3)) (.fork (leaf 0xbe15c2781f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x5702e)) (.fork (leaf 0x14224447889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x2023846f8d1)) (.fork (leaf 0xfe1bc3382f) (leaf 0x13a844))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xbc5712e0)) (leaf 0x1722c454889)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ce1dc33827) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x20238440861)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e638c59873)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x12581a)) (leaf 0x1822e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ca1a432863) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xee15c1b817)) (.fork (leaf 0x117197) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1d239c72869)) (.fork (leaf 0xf21d439865) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe615429843) (leaf 0xcb58f240)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf61ac3184b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1ee3cc5b8b3)) (leaf 0x14227c4c821))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x19224444809) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe45c1380)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b234464889)) (.fork (leaf 0xd619431843) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x14620c11803)) (.fork (leaf 0x1aa2d44c895) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1e61dc39853) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc3d802fe)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235c4c859)) (.fork (leaf 0xf21a433849) (leaf 0x110619268))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e27c4b81f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1021f43685d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xdfdb824c)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ca1b432845) (leaf 0x105603262))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762744d81b) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1161ef)) (.fork (leaf 0xee1cc33837) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xd2d9e33a)) (leaf 0x3d05e0b816a2c84a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfa1b43582d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb355f2bc)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x2023fc778bf)) (.fork (leaf 0x19a2b44888d) (leaf 0x15069928c))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xea5cd252)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 9 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1021842e821) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x2102202402803004)) (.fork (leaf 0x1a22c448889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021c428831) (leaf 0x13b846))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc05792f0)) (leaf 0x1da2b45582d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1be35c4b857)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc4087f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1f61ec3585b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xdcdb2362)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233448851)) (.fork (leaf 0x1ca1d434865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x14227c1081f)) (.fork (leaf 0x17627c4e89b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ea1d432855) (leaf 0x13666527e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xcf597242)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1c23746d89d)) (.fork (leaf 0xe21b435865) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f63cc6d8d3)) (leaf 0x15629451883))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x15623c45883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe75c7250)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 8 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x19a32c4684d)) (.fork (leaf 0xe619c31843) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee39c53867)) (.fork (leaf 0x1e61cc29833) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xc758730c)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba36c6985b)) (.fork (leaf 0xf21a432829) (leaf 0x13583a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da394568a5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x12622c41803) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe25bd24e)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e636c69893)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1328b4))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xee19c2b847)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1021e43b875) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xd65a5348)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1bc35867) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11b806)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x20238460881)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x148860))) (.fork (.fork (leaf 0x10915d) (leaf 0xee5d5254)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 10 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 17 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a22231c42509ad117e17682e70519021e0438635142d115e23c8481015a129414b4455941e05d4281831285df0bcc1774451853e1d2c37786ea889f05d4249444993522652223c15d087b0ebc1d5829688770eb42b3839e884f070c507442193a6268c4b389e8883f266c56f8996883b248c492829488371a34504441791f223f451444058d222822177c2ef05190fce0918125052d0d661ad8359051908ce50b888d0466223a1a7c351069e0a321f7c329065e0a5a1f6ceaf1d7d0cd619a8d0c87cf0cd468543d1866a34221e7c3351a0d0b4e1698c1e878f0b4c60e43bd85a6306a1ddc2d318310ed61698c1682f305e460843a782f2303a1c6c17918190e2e0bc8c0a870f05e460442db85b62fca1c2c2db17e10e0e16d8bee87030b6c5f6437f85b62faa1bec00b17c50c2e1858b8a86df0c2c5c4436d86162e1a1b5c30b17090b7616e8b6885c70b8c5ac436985c62d5a174c2e916950b661748b4885ab2cec16a82d916590d9e16a8b2886cb281c3014363940e17fa1b0c09906bf103c08a435d85d6136a1abc501059a0c6a1aac819129620ca19ec29d0c5621ac31143399a3e0b3c69043359a020004681433397ea1bec5fb43198f1e1e443c987950532215c42d8a28862706fc507417b940a05dc0bd4311853a21a44408a170607020c03e42bf868a0eac15f83a285c32d845b182df8c66284216dcbe7053e2fa20bccc05180e05de507817702f2284c3818a1885af2fd45318bf685a7304c1518c1485a32f4c5e88ba514ba2e9a005cb9100160c1c1858bcd05a22dec5c58b9d00160c2c16e8bcd05a22f3c5d98bb5174a2e9c5cc8b8906222de2168cbbd16e229345b9400b86260c641858b8d060e2dfc1818b6f05c62d7c17082d305ae0b6c16f82d100163af475d8aee8017002c57e42d185a22c2a16fc2df16290b6e16d8b2285af0b5c59942d385a62d0a170c2e116a10c665d08b9086270c2c18382dd176e2ee45d28ba717222e745c58b7d06232da45b08a4716c50b5616a8b1705362c6216ac2d516350c2e5c082a117050c1e16e830316d90b76183830b05ba0b6416a8b3d167e2cdc5958b2d164e2c6c0c68b1886170ba45a6430785c62d6a181c30305d20b845a7430385c62d72174cb4500062d1a171cb53053a2d52170c2d305ba2d02169c2d705a62cc216bc2db05ae2c8216dc2df05b62c4a16fc2df05c23aec75c8aec85c3002c57d42df85a22c2216ec2d305b22cba169c2d705a62c7a16bc2db05ae2c4216dc2db05ba3ae475b8aea85bb002c57c42db85a22c1a16cc2d305aa2c72169c2d705a62c3a16bc2d705b23adc75a8ae885b3002c57b42d785a22c1216ac2d3161a0b5416b8eb31d622b9216bc00b15e50b561688b0085a70b4c16a8eb51d662b9a16ac00b15e90b4e58182d1940a2bfa005ca0115e100260048a9f00150aae0048a9d00150aa60048a9b00150a9e0048a9900150a960048a8f0015001e0048a75001500160028a39000d0a8e0028a37000d0a860028a35000d000e0028a33000d00060008a3100050a7e0008a2f00050a760008a2d00050a6e0008a2b00050a665038a0314490a5e5028a0114450a565018a0714410a365008a05143d0a2600589ff00110a1600589fd00110a0e00589fb001109de00589f7001109d600589f5001109ce4f8800a84df27bc005426d93d6002a132c973001509864b8800a84bf245c005424d9222002a122c90f001508f6486800a847720bc0034233905a001a118c82b000d08b640380028457201400142299006000a10cc8010005084e3fd800a841f1fe4005420d8e1a001a105c70b000d081e3838006840b1c1400342038dd2000a0f8c6e7000507be371800283d31b7c00141e78cb6001a0f2c659000d077e32b80068383194400341bd8c3a001a0ddc61b000d06e630c8006836f185c00341b58c2a001a0cec613000d065630780068327183400341918bbe000a0c7c5db000506362eb80028317001c2ea80048313001c2e98004830f001c2e88004830b001c2e680048307001c2e580048303000c2e4800082fb000c2e2800082e7000c2e1800082cb000c2e0800082c7000c2df800082c316d400441518b6200220a7c5af001105362d68008829716ac00441498b5200220a3c51f0011051628e8008827f107c0044133883a0022089c2e30009043e1708004821b0b7c002410b85ba0012083c2db0009041616c800481eb0b5c00240e185aa001206dc2d300090356168800481930aac00040c585460002060c29d001102f614d800881630a6400440af852a0022056c18d000902ae0c480048153061c00240a7830a0012052c1830009028e0a780008143052c000409f8162001204ec0af000901ee055800480f3029c0024077814a001203ac0a3000901ce050800480e3027c002406f80f60002035c079000101a603a800080cf01bc000406580d60012031c06900090186033800480bf0194002405d80c6001202dc0610009016602f8004808f0174002404380b60012016c059000900ae0168000805300ac0004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x6b60d68a0c835f06bc50644d989b2286a269c4d31435135e26b8a1a89ab135450d468d853e1baa112c2251425089e1138a128d0f1c8c50646858e562832341c72514191a0615589e88cff1f0c50a45f58ed6284212cc259142916de14e8622895f1f1450a44ab8f7e28521c1c7bb1429002600485b686db12ac2578a26807f00fc2fa8a0c85d30e0c1b68bdb17a62f4433f836d17b60b445e88bd317ba1b345de8bc117560ba45c8467f941204aa1b6c36d0cfe1a041b68b9105d22eb45c9836b0c0a0b841b482d90c3e0d9c5928a3d164d1a061b68ba717562e44174467f974a2eac5c882e88ab3370c2ac8dc48cfb28543e985988cf70e8421e83ad075207740f08a26835306a4506467985ea0be414640d1943215dc50c81750bad033606880cd051919de50487cd0c62106a33aca0f02de0c4a28eca090be21472339c8cf15aa235232aca1b09b2135c4f08a870ca919c6218828c8cdf00242c985b6895b019402c84ac8cdb0c6c18f82c100c60a5a335ca1b09b22a1c26b461f8c3e2ce2154c2a91d0519a61548e8086db0db45e342e185c22d92302c60516e9199e5098099051e088a198cd71066235ca332cca90f2e32aa20ac293082a1adc08b466391ce160c46888370529086646882190b85198617d82f711a1197e00282968cbb339c1498ce48cb732dc65c8ca9195632745398c948cb322c451446578f02284a32ac2fb119d194e166849c8ca30284189464d942226643bd876e838f071c50746498526283c2888055062518e60b88a0e8c6f268c4d08a288c6b26a44d68a17057211e2319c50909b918862f4884685270a4c50745e1840207fc14643cb8796229c50b4497892e28622ebc5110bad0df614d85e08683128c25843078de61daa16eca130dfe1e443c242db90d6219c14a42d78232292c08f42d3875a0ea451341799ae20d046b9400b85ae1884169817905c6300c16d800b17220b745cc837d05a22eba005c37d05a20c1c5d98bcb00162f92310cc2118550b5e61f8c3d0c4230b416b8c2e8c430b8c5ff83a7078e0e166108c2885c70e14310836d17960b8c1838bb48c432f841b68bc5177a2f7c5e98a5f17a10db61718bb117220ba616a8b9485c70b5416e8b9a85ab0db4310863305c60ba430f82d48c670b845b346218c0a2dda30fca0f166e015c59a461d99e6001c67a461b9a5a001469746199a760bec69e46179be610446fa46159ca613ac72a436f9d3e0aac750430b9d4e0024754430785ba2e7c1858605060e2dea16ec36f0c2a0b8416e46158c0a2de2170cb6114222d8c17080871411088e1118a128c2728444d386f90ed5184650781d10c1f0124213460d89b611d44c9460596e2026c5b9460397a22f4c36e86d7053118062f286888bff20dc47385e7108d070e4cd899d10fa136a0dfca0f037e02940e145fb85420a5a2fcc2c705ea0ab22fbc771142112ee71b84bb1c71177e04882968bbb370c6e283b1116a285a2edc99315b2266a1aeca1b0a020d722ecc39b01c20e822ebc2cd0925175650684f10355174e3938a0c8ba3014418d45cf8d8e0a622e6c68f1411172e274842f08f1172625284a7052d171e05f80c30519111622284430519171642a885f05310bee17d8a1a8b87223450b45c18aae10b42a645bf9c6e253c71c45bd916622dc14c44eb89d6286a2ddc15d096116e617d84d68b6b286c26c8a8509a516c650c82c5094a16be24e8a67092d16b608f8299000a0fca2d5c7330e6e28a22d4ca0f0a4e1424282831b037e036c2d2c0a5052d11d643f84748b33285438987590f79162e4e189c7143211545094589906a0a522c1c87d0b051616742857d1d0d08b61168583906a23422c0c87f11a10aa673e8e7f055215fe4d58a168af728543f387530f8115a650c850109ad15863e987bc8ab322bc45582988a2b29940e2402793be09243e04025941e009c012851500be149c50d455598b631c228ac02700be009428a4553943610e428085428aa3224450b454b943610e42a4c5030a8514565078a7b0a2a286a116c229045a211a270c9b909c1095612a8a14898313045134547941e072453384268a8b1bc437544d19436134454984d48a33286c28085188a87134450d42a79cce0a9c73443b19b860ec46e245419c6e38e44ab8959053114fe52481188a6f36546d545319bfe0a9470045219d121482297c287023114ae3c58a128a5328544ed87c08a4f142418f4207840e3a4a290c2071d2114362868a168a3f26fc4db8a288a3b28243e9868a8a371e443c54519884a1342105ca0d0e4e082c3924205840a283228ac509064105fe28a817e8a2f276c46a450f8a0a286a286c37714f20de2282ca0f0a12109a27bc2a709ed13e671b84a91c7113de26f84a109ee1482154ce7d0abe39fa103ce8d05523a3a102c205040e1c8a279c501143113be3ad8759052913b620e8992897321ec25c44e38f7e2b443e244e1938228a226dc7570eaa0a52266c689141112fe2cb848d142912e643c82948393072450744b594261e2c567878283bf077c10682988967079414c44b188fa29e423f44ad82ea140c0e5448d94121f4c233446392d2118a12bc2571429094e1298a14891721fc3ab8622890f126453f849a8907284c3a989c50f0111d643e829488e30aa42c2425b942a0a1c12d446984b62852233ca0911ce)) (q (ReplayFast.packedGroup 6 0x157c50b47b5942e18bc3da47ef837a06e435c47b18f62284a3f6c7cb0fcb1f0c3e34225844a299411346ff8dfe1b7a3cfc5570f3d06c650681ab14c206c23edca17056e0eac1bd438387062b1435a437d8bce0df23e2c40901760f922a5c54b141d1f0e38a871305291f062f4837c8f7f05c434c47bd942e18ac4d987b48f7328243e686c50c5a239c20d45458e2615123daca1710361dba28dca130dfe146a0f3ca170c5e1b6c0f386a48f67139c26947b18c7a1e4c3d7c52b15861b523d6c55f0aae26623d3c5710afa264a0ebc1d703ba10f23d2c1f302a51e8e16f8a088f430a4c13f86b48a2b283c28a84268f3f157c4ca4671885e19c23ceca19138a284a3cbca170f0a1e04042850c85630ac4156478b82ba06ba3c4c2b305591e1e3f187c90d691e160e681d108791e0e13182710d6911060b78698887f110421f828c8f0307340e882968eff034c20483e48efb10dc3bdc5570a9916be2d78a1887f30fe44798a1685ff0bf417f828c8ee7247c49082948ee3373c6e883b11b6e36646d1476f942e23842e1435d89ce286c212835c88432864251856509390aae47282ab0fb61082081ca090206291407e476d89ce0bac26b476b810a03fa3b4cd9f1b711d9e6bb8d8c8e1f35346b0438b9a9a359a1b4c3690715193e6578cc48c4732bc66546098c12326230fcc83193118766418c9e88bf117c638437f86fe313230dcc33189918661bf8c468c2b30cc623460b8c16187c658460b8c12187464d46098c12186c642460988be1864639445f876a185462e43b586fe0ed46244303853a004c1a7830286ff0aa41bf8c34805f003c006829b00a2117c017446388c6286a05fc411120901f614e80bf010607d403e460790f6189c14e874d0c86188a302c7f70c9d10663fb860a87ff242430443ed92da181a1c3c41907fd0b5616a870e85c30b545e082e10c0a2f62154c2d5070e0fb45e142a7854e0aa2334c2a70cd1185e30b86688ecb38d472247619c6639123adce351c851d667198e428eaf385471247559c2a388a39bcde3079d1cce6e08dd48e5b36fc6ea472b9b82374a394cdbf1ba51c9e6ca8dac8e4b35b46c147239ade3612390c3391ab10cd666883348e3f334c19a471d994e32ea38dcca519751c666538cbc8e2f31ec648400b801631a2388c00b18cd1c3e5e0838685ab1c3c16a8b968e1f2e4c5d6430b9d2e0c2a1e3ce9506150e9e74b8e9a870b3a5474d42e385c631421b3c2e3189d002e171800b18a50ba61b38c3685c71c3c1c283c7074e0ba41718c008e1f0d9c61d470d86ce30e2185ce990615081e7458206855339ec15446699cf20aa232ece770cd1196673a8668854f394415346179c9e0a9a1f3ce4b07cd0f4672483d0879f37c41e743bd9bde0ef2298cded0a62185c6fc45318a62381219ccd1d06710eee68d83ba871b34641c6438b9a2a0e2a19acce306690e06670838086d7337c1b5436999b60da230fcc970c3b320430dcc6f0c33316430acc45076b0dfc618438797ae0b821bfc6050c2a0ed41c38bf917aa0dfa30acc21184518165df83ed97262ea216ccb2705b10dbe59282d886170fb4185836f1d490c2e1858eac87db0fb4302836f1d4518161858eaa854f0a9c73286151cb50a9e1538e6e87cf0f9c73186151cb10f9e1538e6c87a30f4473086151cad0f461538e6a879f0f3c30b8dfc879f14c470443bd877a185c6fd43bd8a62381a19cc3bd079e0ce469543cf8c3634e21dec6191a8d0eee1dd83bd067234a21dec61b1a6d0eee30c8d44871b0e341dd83391a4d0eee30d8d34871b18646a1438b87160e3419c8d24871b186c699438b8c32350219ac33507161974678438b8c3a33fa1c0c3e70702197467743818c3a33f21b5c3d106d61974676436b8c3a33ea1b4c3cf06d2197467543698c3a33e21b3c367077a0ba45fe838c86cf308461342e185c20eec1c5838117f50b866108c2485b30dac30282e106d20b641b3861e8c8f39742858e5e8b5b191c04d863f0b59009e149802682a70a7c0b781528bbb370c6e285dd0cb1194e50c856d0ca517e600085f88e170a7c215815902a5024e14e80b5012601f2384ca1513b61eea31ac9a70c69151614f85448e0f0a7404b807c8b77129c2dd4705853a020c1a4807c8e070a7c0b881528dfb0a7431146f1938628644e389c9089e284a245c29d09151bae14987f286ab00141aa46e9874229fc1d1433d8e8a0cf2373c061008e047a372c07b00e20e7a371c3a514960e7a345ca090d162aa420246e1820a043c23e453f8a7e0472271c4e3142902ce15080b28927124c50c46df8f12284a36ec78514251b6e3b78a108db31db450846d78ee6284236ac78714251b4e3c18a128da3001c3ff46cf8e5a28321b9c373142d1b0e000880a8d83250c50c46bf9282286235ec945143116ce15585b281ff03fc50446bb8d12282235cc68b14111ad63e08a148d4f1ef450a42ad80020ab2325c09b140e192a352c88f142d1a6614f815286e30dc450b437586ea285a1bbc377142d0dee1bd8a1688470a94211437986f2285a34ac2a30e211a4614e807c81f303e450441038206282207dc0fb141103f607e8a0882030404504468f853600ba0e2c1c5141d0b9600282e4892b125450c449d893a286224dc49b1431126624c8a18836306c450641ab83562832036c00300d9) (q (ReplayFast.packedGroup 6 0xb4a4d6c9ab03ae283a4d5c293038d26263a38a1092672854149828f12660e0a4b6ca1109d228344b9843d142a1d1c26f896c930f28544c884750e2a1a9a070c9a7142a1d1c4b987cb053e0e0c35380e1141e1c5448c879d08ea267a4baca150f961d1c504848d11ce189c35385830f8525ce0b38a0e8f3b02840a981710f3903865078293143218e449e81c70926011c07082968c27184c5084971851e0c4a4b6c2d312d328541c18293141e0774307448d941217c4246415582aa10f24aec9191386267a4a8c6b5052607224a7ca0d0d6a283c14981d1035a02840e3494d8132045a4a5c5290526109a309c7470c251d060aa869902ce283a11dc11900e604520dcc84f037208ec14c41f98e8207e450948f5938a264a45dc0fb00f203f2063c343018e101c45d45cf8d8a173a0e1c9c5038523b60938129144d044e0898296911b025c382484b8b42165c4ca44ed938a13b2407c2a9117902c650b837115120dca057c0b1015e109a199c8ed11ea28a2174c3331886283c5068c2f03aa0ba46258c5e8eaf0ccc446436f86de212a39bc36f101d0fe61fc873687a30dbc1e8453187f214c2386c3330e190da64068368871b20341c643bb901a0eea390c80d0e410d9e199836686ff0ccc17442d985b20ccc1bf42e386660b8a304c33305b2182230cc2d906661862305c2d90666182c66243b586660b641da42a986660b6415442d186660b64168471780161c5a30bc36f0c2d0a9e1b782a68cd30dbc33443e786de0f9a323c6470ead1d563238754877b0fe41de43cf87f237941e749498c8e38424a3c6471c250aee40e82bb142d251651384a309be11fa4a1c2970b920adc23d486f835201740d74813942a096452d8468899b285c14a886f1026170a020ca0d09ea06a401e804109991e6e32d8c7d190d1e663cd879905312506207811b02320254028828c927f283413181a88203040451d80fe90df21bc4388294927b140c0b88312927728343678abf0ba524e650b8343087a143249bca1b0a12150a457c8e3115d021e0438a10926b1d4c4e3899292671d4c5094931942e0fac286492f97a61b345e846d9942e366c1d886d8925b285413f8258925728342f289298fb21a0a22fc2d90666310c22f432d942a098c234432b86560cb45134921906e245e47088d0922b286c27884d6922705d40e349118e7e1d1c50981f904fe11a2487c3311aca35246a8490d86de38c444b87650cd20f9c482c2070cb2148448448878da62b1c32b42d58fce1d4416a47418e82284231ec7930c7a1b72388c7cb1421002e1998711110e310442189050015221e1b3800a9087075461646479436382c2198e0c86672fd45fb864706662842323c15f14190dbe3238a1a85b30b644438a090be60dba406c80d1086285a1fccde91bce0fe447b8a0892133a74185490585d20b8a481c6410b6d215650a80b9050e215247cc07300e203fa479c50109b923be50c82cd11ab140424948cd931a261435f45d78bae2862465c3f107ee289a3c5c1cd0f15232647483eb11a1231e44287db052d231620888ff0749230616283ab0dc522f65e9812b17a122ee1f583e49173031c46848419082285a45bc051116b00c434742df85be18c41bc48b1938e15e41d2480194121b1c2f688010d972a9c35c46c98d921b2c514480190022822457c6310b85011616f86310a19009601280450d1d22b6426884f0be613ac0d446fd8c821bf2454c2b3115108c64248231108d22ae2f9868e841b17d410686da8fdf28443ec87ee91530b2415648a78b92121a2a7c08b00fd15362b1854f0a99229650d84e909a5228e50989c50dfd20f641e884e91430cdc14b489b89be289a44cca1504fe094a44bce3f1c8213e47138e2c83c731540f18c56912b28640b684a7090d22460bb86de8c5f310c30a44718ab611c2170ca110f2618bc17046d99b4636dc6e542e194221b6455e86da85ab190432b42d185aa0b44170488f810a1e02446cc4306ce283c6318c6503aa312c61682e8910f0dbc01f82d88e6331543988c56910b285c04283af0a19075662a81d518ad220e6e183c11b89220650682970f0200dc0d844979432125c53e849a90f3283437a87310d09219e04c811490cb026c32b485f98fe321a325c2cf0749181632586051215095e14382568b7b370c2de8dc490b7284437a87d70bed215e0f981f50519201e40384e91419201e2f78969100d215650a826304ad09ae508879104d5212e50c8e2909f21d647178e3f101d210e68782bb1a210fe66f383f91bd12036687881d1a21128e251880c9063206c497478f8f1e20c2420c817109e08ec2a8483d954a213237fca130f221bfa135ca1104d6098c2fb86f5141920e6346829490670a1c08a48318f2a28a2417cda7105b36ec6e7407f80fe1a42415cdcf1bbd20a650d82f70ff5209e50a828704a506de34181b70d09207e0bb86569033387c408ce2f1c7d0f2e1e58296901f185c1f382070cb20e1429083c6901b1284513480b8f260a62404cc8719391a1e39a8686900f2124569884a900b18ac2db47ef8dea17d20deca090bda21243f781bd154e1732401c6270b6d06e642381b9109d20062f686c70b991ffe50d84e90b691ff627486328ff71fc450d47f98be2259442347f7941223c42f887f3941218c43ec86ba8fe314242a1455f936a) (ReplayFast.packedGroup 6 0x5dc4a789bf0d6a27a450782930c72021c0b388e710de21d443489870dc613bc1ba8a0d0d7e0354285897493d3282414f86a711ce119c437818f08e9263e284876c92eb184414b494f8f9a2842444c417074121be50a88d105f6145c20886b5141e0a4c43785a900a921be28b88d1082227a23a0ca190a06124a24dca190a06126a279c7d50e8102ae2ca8597142a278429285350a7602ac43785390a7614d429285970b2a28544f080e1015613cc4118a0d09d21a645068a0f0c72059c50c891908fe11e408582970f0200dc0d6486f8e821f560ac8a1112ea28323a0ca151412263c4c689eb131219cc17d88890faa1f4c50684e908fe11e44378741129d27b62748a0c93d71a6448c86391431277e3df8a0e9357285c15b89c892ff10743b98a190b9211fa411c98f131a03842ca85970a4a14d4296853b0a72284450a89e1104628544f089bd12fe021c50a862b0ce60e0c50b89c906ee283c15b88e90d3223440b382fb13be0a5a4bfc41d14321efc507482392fe16dc339809b0822283c1d08153104525fe50a89e1137a107450c87bf141d2096507869902ee054c5098a1505aa19cc1c18411052625fc04d85b7010e1af446882fb13be20924bfc41100aa25de08a8a51022d208e3228a128d7b23a4470837689e7263c4c6897b142a283c27988e911c20ddc043815a89e723442c185090b720e2423689c882b728440ac815b141a1f2c2fa41ed89de07b441184f289df0b3c37140ab815628242ca86bd01c2165c50a89e10a6a14b429d853909de25dc4ba8a1092ef056450644ef8d3226ac4df8a190d3205dc14f8475142a1b0416786e3104613bc14a8a0f02a6284c32288031421222620885290526278a1cfc3a114f60e7a055c6bd01c216542cb8a1513c2149429a852d0a7202ac4bf897713d6284450a8747053e11d40ab8159141a1f2c37d8383052622242fa8a17010e0adc1bb829711d227a446849eb81561af414f84750b2e28544f085350a7628544d58a191362284c0a98a0e93d30bec4ec49e5835e21bc2d24977853e1af423a80e10b2e28544f085250a6a14ec29c89c912ee14e429280e113921af42ca8597142a278450a88e10b0613bc1c4497792ee28424e4ca1706f629141ba4889941e28543a386fb0f960a7c23a80a10bea18ac14a883511a22224361864b0bad25fe14f85950d7a11d42cb8a1513c21044339497793921a62055c5950d7a03842cb8a1513c2149429a852d0a7614e44bf80ab135228424a7c10b052d02ae14f8475142e19cc20880ab0ce6104441a858311d20dec15d86c3141e192c50c86390a0626ac230849a81570a544a78a4511d20dd446882fb142228544d382b70fa20e0c1498a0f0a1227640558296929f285c50a837706f6021c50885b7134e026c1d082b70c8a1f4450983830526283c0b782228c97208c32547d1941a13a40ac84b10d3202a414b8037035a1e0450746bd81c20a7c2ca8597142a278429285350a7614e40b189e512fe25f44bb86bd13ca26a450846bd942e20dc33188d1141223a41bd8a11134e26f45068159056e13a434c84b102ee279c05486bd052e142c01b886f0fa2253a2b0ca150f8615824f2c0e10b2e28544f085350a5a14ec29c8a110e8e26f4506815913c926f60b98163137a28524f2c69902ee279443a898513ce1b0416786e293cf05c450749e58d32267c3ce8a0e93a3015429349cb91d22342263c099074103862cb8a1501c21d1c50840e19396131c2ca80e1142e21a414f8597142a278429285350ce624844708411052a234417d89d10706277c50a89d107060a4c4128a0e93c7283c4ec882493bf0a4c20889d9941e0134284831f00ca14124e8ca0d1422170e50b88e110d226a42e149cb898e038450b8597142a27841c4ca1507120564508862b137a28323e8c7d114211e8e3e686310d75021e04387a2903b285c4708a0d10d20a7c4d48921052a170e3de862b0b8613a440e8478928b28342788944939328544da89bf8f3a283a4dec7cb0f861a9a4dac7471352267a4d8c753138a267a4d5c6390d31251601e81a88c1f059c50744c7906a16540708a1710d2165c50a89e111c223421c7c17109250e260ad8159141a28443e58747135217d20aac003053103860708509141d051641186c281c3131c2ca8597142a27842c3858f0a4a14d4296853b0a72055450680ab087a135c17d829f01c228543e9898713110386504812509ae05545068145015610f44d5869901c228420a2c0ab071e10f417d829f142a25cc4c388cf135610441c4809b142a1a6423f81770132284c3a9896907520eb41698945028a28642418a0f0526183a1c4c389073526ae50a80a114221d1c1c182931356011c3284389853e28544b9898707120bec46789b10092283a4d8ca15082a0e0c3a38a1092e71f2c508438f887a0eac17d8a1510ea0e3c4c48a09119e0fcc025841507061d1c50841ed904607b20f5ca0f038a28fc0e340ab92e61a640558a0f038a071c51f41559422055450a87470f9a1d0421e89b082ab05540f589b5141200dc05081ad142a1d1c4d68382936b056434c415582aa10f44b98698936314a44d6c2930c21262647388d0904b01542d441ed904a124a0f5c1eb03da0b4a4b6c02d05ad131e2cb8a1513c2161c2c784c709d228344b689b1131226b41c149b189be)))) (q (q (ReplayFast.packedGroup 6 0x17c4494402b943610743b984331c2e03ec14f8203005621d44348981142e366c1a5806681fb28245d3880e80cf285407e8d870762286c50c8a0f0a0622547438daf0eae31b463b871709d213642cb8e710b4219ac6eb84d7198213e47148e471aba1db406886791a92284c6498067142231f43328c8b0e36328419a8cb70e42333439283810a6e0eec3948d5507f235a43aa8d7f0eb2364c30b8da7040e36ec4848dcf0a42377c32c83bd07ce251c40c40fd99ae099c66a40679ae235cc0bc830d066e0a5c21e808b0dd100ae07d8203053e285407e802b1436107450c8a0f0a06285421984e909b2168433584d705f625ca015c41d1432286c507850308661dcc27484d90486282411f802b0b42165c26b81a71412286c50c8a0f0a0613a433582fb02ba28440d188d112c623a417a867900ce01bc4428880834f06cc5088a1b1432140c33582fb11a2258c4748679135a01bc44241a39432129448b898681fb107450c8a1b0866283c50a850309d213642d0866b09ae0bec07e841d1432286c2198a150056098c12d40fd941225ca015ca1b0a0613a426b82f5005503ee50d8a15083a2864507850308661dcc27484d90b2616842c685970cd6135c17d829508ea000411583410056171c46888e912e6282407e8773143610cc20e8a19141e140c274866b09ae0bec26c85a112e6282446888e90056164c2c6859703f2090c11f8067036603ec2bf841111fe258c50b82cd112a10f4258829711f222ec1ce81a30f7d03f6131832d04f222e40d38199142222ec27b80fc9173286c50c8a0f0a0613a433584d705f613642d089731412098c468802b0b2616340d9891f0b9212c44708a1689ef283c50c8503135a018c0a184f7144e0b3421047bf890a071a0d9c03703a206ca2bfca1b083a286421987730042129448b897f096215fc4cc40fb9412098c17d88d911d2247c2e480670962238450b406782b2069c0cc80fb0a8e019c014828c8b8f286c20e8a19141e140c50a843309d219ac23a84d90b42135c17d88cf141e28541438a1b083a286428186110ee610cc2748475052a000401584d90b42165c4ba89ad142100ae50d850309d2136426b802b0496032c3df43419436285450c8a0f0a0613a426c85a10cd6135c17d88cf137e286c50a8a190a0613a426c85930b42163433584d705f6171c4a78963142a098c20882fb142e0d040ac88c90cf20d244424341810a13a44a281af0682074c0e78a27027a0f141f881010846239c19d88ac8b8f285427482630f16168450c8881094a245c2e38a1504c61684493825b11c222e22e3ca17122212c40ac85c6937f28244b947bf8f7e0a324d6ca190b92225414b89170b6215dc509873f130f26644d4855f142e0adc2404975941e2854143841100aa08ea457c9a9115d25ce47388d092c72384468494f8b8e092c3dfc1590f7d249e2d0859703f226644d48a10923f282413188e9117623840188a1714120214080813d02760274251850d096205641a4828c922f28642bc85b09223220415b84a50902284448887ac90ef21cc43b8294919b21dc32285b68c7318e4324436d824e04a41b683f29137139444d465b9972196c6498c9c91132384434892110df160c14a4825868e15c42e0482384b2294c129481d90ea23fc3394321864229ec18f47d1858e0d143c4479d94121f643254799819e1a3a37dc869122d1b8e14685c70d1d192e50488e70be21ae229ac86909e7238c46844c1819613ba25dce371c7212ec26040f999521e64655405f80be018c07c415f82be1bec50644ef812a1a4223fc0b5016e0a320aac4a90986286414b895702a90e266e78e3f1bbe38bc1de81ed928e387a0a9c2cd0dc5042e04c839e81c3104444440ab89e603842cb8a1513c2149429c81ed0156028450a886f02ae0e240ac89ab141a283c14b83830526013434040ab83da14e429a85250b2a165c50a89e101c213cc43780ab0a7611fc27980e10b2e28544f085250a6a14b429d85390216284450a886f053e11d44de8a0d0d32279c43489c902ee21d44c284ef0dc6233406a850b02a60e7a23fc64b08fe28544b98a150d4e1f0c50788250f3a1a6223fca0d09d211fc26187d1103a2842361c2c107491a0628483128c970a7c50a8869142e26ac3e88973130d183e3e789630d01170e04d839e82a705dc04d80990c1e195c4d682968217165c08585350a76054c4d38a1082a728544f0815314321efc5074153942a26c45098153141d042e0f685390a5a14d429285950b2e28544f080e109e621bc29d898d0ce6104432582fb123e1b0c29c853b0a5a14d429285970b2a28544f080e109e621bc0f6898d0ce6104432582fb053e20dc14a891f10462834274847908fe042c50887d10b85247e50a80a1123e2464477491f82ae0e244d58a170fa20a5c4ec82930705192e2ca8597142a27844c6897b0a721494070886f11a2238435e808702b6285c29c85350a4a038427980ab0a76249c4d5864a8d8724644ef8a1883db14e429685350a4a16542cb8a1513c20384279886f0a7621f441a85830ce6238435e8a171392021c15d81ed12f6247c4d5815b0c97208c3e841ed88221b0c0f6864b0c722862437c747142113ce07085950b2e28544f085250a6a14b429d853909e61d1c50847d594ee0dda279c7d5142a2824279829f0d32) (q (ReplayFast.packedGroup 6 0x2e4452486088c332e4430c460b9722292430542d197220b422aaca490aa9002e524800b18f23242103c585040d14862c2852094cb25fc6c84a63949231da52fca4918e929764bf8d9294b708cc0ef480b8f22202a01ac035005d296604681168d33056434c4a5782be17d20b4c1690d3124162c28669120929560038a2694a70d1c4c74a51887a285a527c5650ae62422311c62306d5245e4d3891686f30d2c43483788087010c030854680c7027403181a2949b10340044a4b903628d232dc869124d16162c2865b14323a144e78e868b0b1614509465b9d0a15e474342479946196a0ecc293048e1ad20ebc1d703b20b4a3cfc55704061e7c57189988db7106c551840483bf17d40ef86da888305642204a4998d607e4636479b94263254650879a948f07b4717403987ea00e2327c64f06d101f604b834900f9291650a828111b2094a01cc039061129061d18a4f074928fe240867101020dd251eca150502034c12943b597222ef445e83b48e93103c02a850905d60c6a154c2fb0ff503f65c882a901f907e60fc87491429272e04c89ca94730ef46b4492f8e861d1414a42a985520b444978bbc946f286c21685970ffd28d650b88e10aa1135627884d4871f286421f82cd071d28ce5068031035128c601f803d1099122e04d80990916284a517c297056e115a081ca09024a040a516c3af011e1ba2515c36b19663322512c3450519288e1a38a0a943f287c1cd4a218b76282a50fca89073926764ce8992943b1b642984a0b887a23041d0808f052d22be4578a169303056423c437386e601ec1bd436b93020daa1b4c98106d10e064c083808e3f260438f433593020cd2502c9c70e7e264a4cecacb1339280e50b8297087a0ad41bc4a0191ce236a447c0870b6e1d34508485d942218c442e486d942a09fc129449386f60ddc15a888e8153286416686530152124a081ca09006e040a1a5c34b10da285a4ffca1b084a27f627484d68437087c10d831293f705d424f49f9874a01dc1cd49f789d613a411889f58be228324f9c475053e1f424f8c8d315be235a4f7c2f713d71424268444990d211224f4c0551065279e4ed88751325277e3e687c690bf32dc32d866510bd256602a82d68b7b220c2de80030b9110ce2198a1a925b28544968a531131228662a873518ad055671b8e3912b205520bccd711ae605e445046cf852a20dc46b46858d9e2a94342415f82be2842111c0050531029e5098281044e029c11148d59432235428080a909392766280849e815b02b424049cb8502088a46ac8d5143126c64ed89b0937f276c40e49bb8e961d3414a49b59ae217146b949ad8a22015418d468d8e021a32227ca190a22113a4c7c1e11325261e101855713351e5650989bb0f2a1b724c0ccd704e23352171c2e31886312a4bfcd891b0e0d2c4368a1682ab38dc0aa8e38928f28444d385f490731dcc41c41bb83760a62291c2030a46266a2b7c3eb1395113e50c856f089d0c0e23f83028e931d24508490983a6073c51344959432175c28882cd1522125242eca1113521f643a5890889e70b6c27944fd868e13f42798a1683c30d2c4348a1683b307640f0843c905321d447f88ce901b104447f843d0dd1095650a825514ae096238eca1b0b3a20a238cc71d0e3232a46558ca1192a29cc64947df86960d0c339475591c221a446d41c18d72070435d46479ae221746b943cf879e191a1c6c3cf0ea90dae1b5838c86cf0d9c63142e385c63192323c9470c8d0eee4a38e2086730eec40683391ab51f761dd8d56877b0eec6aa40d99bc20ef206bc0d701b109c63ee8a110fbe09c450447dd941a1f7450845a993b216a23e8c679051a19c43e841e783ce2842488c86912211bb63768a1092eb263c50d4933850e24ca3c5c78b141918f631e8a12916f02dc45b47878f0e28523c4c7450c5616da3b6c76d143510a63a38a10859710a416587888f67286c17887b28607003418148b5809e22d20aac4c502a9208e2178345056617e231dc8231429189639e86250c7616da16ac2d514250e0e1c18a1492e71d0c37787130d190d761ae8a1a8c371c3430d476b8ed62822425c84b1435258e4cc894f8b42286a443c887142525264e1899c9253047452b8116924f26a44cc491f938e266248bc747132924464ed89b492131bbc2fa48f99bbe0ef23bec0530d1d036606c828c8de71bcc34646ed8dda1e4436b477b88f612040af84eb0d0510d63bd877d086a0a321f2c40b07c9236606580cf0519046e08d8a3f02390fe61fc8754916b02dc45a433f86760cfc513405780ae283a08fc11b1482047a45dcdcb0a6325246ed853091731f4c255483b91c21982415cc550b56315a297c0550a5d0e5e1cb8dae844b089450948199412106c55085cc901f1f9c3e347bf848610523abcbd317a204ba255c4ab159a1a9a38bcdbb10560ef22e3c4f90a82286219fcd71067e35ca2cdc19d05310cee6b9833b1ae1162619d833f144d15fe1c88dae8abf103c02a811c89fb21b41a38a1689ef289c27e81d3084d0d0641d8d72866f262413cc8370b11099e50a86b505261f9c5078055022d090e02a8a0e847f1a04507422b8b36278450a42038abe28420d9c73d0c8a200a0d3c6270e7a2332080c1011411050e251813d028617220d1c10d052d03ee5098c930cca32746594067941a) (ReplayFast.packedGroup 6 0x16a219ec8e111a20e0c339833d04f1299e5048a6709192b9e3e986a68d1f0a4c57340b7816e1a3a566c16b159920be3f3882e960f165c3fd4b0592322862581c71d0af52bee047811686530ca457d4b018a6e1ca2314c62910310026148800887a307b46e58e2f0a6238fc70d83d095ff05ac14b41cb8f02072a57ec8b705192bee160832495f30a3c33a4af785f6238446b41bb846206ea57ac74713b61122579c74715ab26a45634135947604d2569c577059a27ea432c40f00aa2b4c1f98ad50abe0a4c432458b938e162c1478a12923f1d4c48f4af18b3a13720edc1db052d249e3a389268c4320dc3104aef91660452576c28f08a92bae402838301361052574c8ff0ce52b9e0bb83128c5f18bc572c843153902a650c856d01511fbe02a828f0fdd108e094842292bf257c5144ad99c8e0f9a24dc16d09352b360ed81c88833106405f46d38da61b745668a128ff309e43fc43938ad6289a1c8c39307220c6a526c56b14992b5e3e5892f0d4d18be30d862f139d2b3e0118ace94b306fc52c43db91c209e41ed4ad595a629621c7ca190ada0e3a569c0d5020a0c9a24bc49714312b4606a81050639125e0b684a7092d1fbe20787ee959f041c2ef495392a638da197c04d065e0c82564c7470f961a9a563c99915c62652561c2510d4d2b063e686a6870332cc1c04abf85a203f45de893d174d2af603186e895030ef454043b783da35a41db45ed941217b436386b8826b04d414b47af8f5e284a55dc2710d712ae62f686b8956f276c32d450b8a16286a1daca09174e0ed200dc01b156b006400e88809567283c2848a1a8c13284430486650c9d0cfe3ab8a54800f2164003833e956310b43ff43bf8196094a0d7cdc5077e06ba557c179054226d2185c0950dd1081e103830a955b14245074aa79b96036212ec0b904b90f9605d83e492171f746b443b79afe0eda2fdc5fb1369024e0fe80928a572ac429544198832242a1e3c571098d047605a811c870b0e141e340fb81f60daa3d1ca0911e2179c3d140e394221d0c3e680e284bb098c12e4a9b85a21852540cd6914fb35fc52f49df8e72277a537cd490e1d299e314833694cb24644d8411d812a0472530cdbd1b9d1c3e1c58a611aba1c3a1e8ce2d07a1297604689768e3f0eec71784f91c7e1d9453e4493942e0fd4249438f8026003c1c743038026005418143398e3e0ce219ac33506711c8638f8720874f0cd43904207840e0e9a1c2c20707091c9e52e872694c729746d44a5f94ba369a1b3c36714c50b8e1718a628703333c1c049cf98c2297a2bec5791432273c2be8a12947f28fc50b4a4994de28220f3c23303cd1dee23d877a899b2b2c2664a35954e28523c4c789142d1eee3dd8a1489fb13f45044a07949228224fbc4e713ed27be4f78a1a939710cc2d084d8927b28d450a490390d6240a21bc43713951bf631386fc805f02dc017474f8db62822243c48714311c0649e8a0e8a8b1d3c48e87010a890b2e1a282ca8bfb015c50385fc86c7015c1b145dd806e04940e8804900d90da62ee8368857b299c71c42ad857a0ab252cc3f30231295654d8e3692a7254c71c4a3b825e2962417c7390f8d188e65986228f471e8c504473b94261c0439d86dc8e6f064414a460b8eb21cda2eecc7d0c150f4671d83e707a10ede52e882f11f106be1db8a550bb906b60d78a3b03590ba61748a5e94c335f45324a358fce2a9a459c2930cfd205e1f9811a86df07b41b7465d9aa22aba290cbd3026a2f421e8c2a707a2081c32e83a70a420c2a1adc40f06b51e2640b88b3146911ee2408a6108f500d6067803484bb0a1c12e41398c821e2209bc13702711bfe3d886ff05311ab655682dc8bf70a8c0bc44ef810613ba262ce371c72150426284c30bf50cf6356833c8cbf02641478976846b0934139869f017d03e66548cab01f208e411a865e8b7f38bc2c287651c36385c2df8a808f771f9c3dd436580ae0d920dac1b50d75027e6178a0d141e310c0ea809e955f3594552495184e22542555c909036105060a08142955333341c04aa78e721f3435a41a380ca068a54ecc5f14bd0d6e1ad8a9c920718ac4814aa59af629922aac28f06c1027e30a855480eb01d404f839e87b710441ed88d6954723844684aa1807e00f442349038e7a240a54fc32905c92a7604a839a953729dc71c46958f221a52408c3f911f2204254cc555191108960488224952b155430f4a9186862a3e21e85de90b335c46b9864710b228a2546cd7b14ca368a301c0050c05177e1d283a10582177a1b5ccc906d52a2e045829695070e944fc8112950338fc53ec3e7120929ee4dd8448827304e451348118eb207b439bc8110e6d29de26184c5052d29d62f6884894af023c08d49cb83f611021acc359051900be019802e8fdf02644bb4331866235223b3c70f0ecd079e50887d90fde079c14c468b9396284a27ec5eb0d8e1a2a1a9c48108fa080c52b430786a613f20dac1b50835038e31889b3060d037e07180df035129ce2e7841a94df20642e685f3035113363a5874d09990ede6e183b71b89299e4a98955145129262f386ba92ff023c3c046fd8e7a1bf21acc3590bf1196632c8520921b23fc46b45858b0a243222fca491722117a1b7c58506dd1cde2c287368ecf25fc3b3472792fe1c9a29bc97f0a6d0b665c882d88c13))) (q (ReplayFast.packedGroup 6 0x2634296853b045628444de87cb08ea12bc37789730bee05dc3bb8666820f21a450b82b71605035623f828d009e0b5a008c011142102a64c482fb163101d60da84b280cb01942d2405f8d6a0a4c2d44017810a0402008ca0f002e017c0088869142e01d2008c05f0022005c54b8b190b2a2bdc50b8074813b1e142494075881e089202fc22b0b2a004443a86728023142400b86c3002214e429d8a970456104402f88751626015456880750456017c27488ff00aa21d420880170a7214942c3858f152e02ac0ac8b191076198450b88e9010a0ddc03b83c5079a25dc484893301e101d623f807480ff19e457e407b82d6072a03ac05510ea142458c883b0cc219e450b88e900fe020c181878102020424213405f8822005c36185390a5a14ec2cb8a15152e08ac02f898d00f6035403a82710f9613a400d878b16320a5c41d866111d2221203dc983131a25ec00b86c30576165c50a8747002214b42ca8a970456089450b876f0c5601ec490841c80f71fbc2848a190bae0e3c05482cd02ee11fc1ad867910c9017e20880170d86165c50a85390a4a14b429d822b013a01ec03a82710f962c5c4708a170a5a14e436180d50822005c29285870b1e017c042888080f7104450a807504e21f2c58b8a150f9609c455a807a80bf238450b88e711d2142435e81d7087a00dc026805f0356132418f409d8a12005c00885390a5a165c50a85870b1e2a5c3f78a1306da005c3f78a130a12004429c853b0b2e285454b801f015202ac4e28911142e041c04e436d844a285c43489a9136228642eb838f0ca60b340a9817708fe0db41cd8a830f12250404d800310160a4c25a4225802214e4296853b163a0d6405586790139041e1ac867880f7035420882bb142a1d1c03d82bb159e177c5478297142e0f0443489a90aa101ee14b8a130f76284c3f387cf120210443a389f900f60b3450c89c51222285c21e87d50742026c42886d503de1d7418c89b11186089423a40d5820e03544624225831e213203ac509142a1d1c35a857b0f7e0a4c5098acf0cf60a5c03a82248cf7073459440178d860aec0088595152e08ac5048a0f115e2c4c43a88e716320bec17c88d30822165c50a87470f9a14a41498a0f0a1214e429685870b1e015400b894b037e19ea592c50905d62452589c8e70cc22c92457ca1710d222ba361c6c3164e1b0c50788e90a721494470837301562c4a593c8e714111b0e5078b2710d2285c29688750a72103c58e80ab0b2e142402a8b131412252c3c087850d852c4e50b80110a72149429d89c9013a0be45894b2982d6071a593c22b0cc22a5c58c8a0e964b2c64507407f811201fa591c4e913012c864d38773133d005e0478095002d251e0438946962714ec1ac83af002d13be50c81cd03a21e041628b1286b30254181409d88fe22d4277828c802f02ac1464011952e027400b8011002a0d6258cc50913f925764d3895c813b02741598a1692bb21d44ae494b942a1d1c3e6894a8f9328543e487e10d69214650987e7110d1efe2bd8a13018b283c2848852813b02740628597152e1efc2848a0e8f7f285458c8a0e8bf3142458c409d8a7202722bcca0f0a12015457c44438f7e1ad218cc57910a20c6204ec4430bf101ee03d8071074101ce04e807307411f5650b87d506e918be3868a0f1886312c3174b1f990e1e6c651885e963b007c00c808f087a0e82494cb1d1252027403c8374963b01c403b83749637282431888e308352c6605d89fd14192c5e274878a962b165c4b14b13950616ba588ce3f0f7b0f9c3de43e587d60f9252bc40b01a627a20d7c1af1b850ede71f83bd076e38ba15ec12314ad06b615e8e3681e306b450640ed81da03c40d44b0f886610b44cb4b0d856e1e02542cbbd117a1862231c50308c5241650d84250a0613623dec669120a19644f0838486470c74542832283c7285c43587bc83b7315462b8a0f03c6076a357c09b0d5e045247ac75311e92c2e4e2857d142602642ec4b0786960d0c468411980aa24cc207811893cf270c4f34b0383c20eac4e448f3882219ca429c1d1009a145238fce290e3e2862402c4e911e502ee05d82f705f6276c37d45798f1e214c18c433d812a19e205dc33d142202ec2198af481770cf450889db017621a457940bb94320cf450887470f96276c28487f7017628443e589db10d215e44178139100a1f2c58148058e2622222bcc0d1142502ee02a8933081e25dc04d8869124e20142bc8497160e02e405d859911112c1e50c823b023204941f98aef8b920b0c24e4aeb8f862b224d2c40f06ad22ce4d288b294cf09e450048b38ee6265206dc11901b60fca419c20b053112de470827911a10cf619e8a110e8d0cf64ed8509067a28243e984b70e2a1c4c26882db0b2a299a25bc42d160e1a9a23cc4b7097a23b208fc3f3052e022408f433d94221f2c577805513b60cf405c89bd16150cf650887cb067a01544ed840f08f220cc4598109024616a223cc42d14222bbc02a89db0e2a1c4c58382db15d502b6056847896171a9c38982db15d5036e06d89d08d1b10743464aef8b2a1424268483390662bba584c879084d0cf64ed8b091616165c50887cb137a1a9c38982db06792c2e28484d0961316544f748b380aa14bc459811881b7036c18d4aeb91c20e0c4688673052609e42088aeb0246) (q (ReplayFast.packedGroup 6 0x239c52146f38866279c56444b5896a1bca3c5c4071521148e2be852289eb05dc4b943e1941a13d41f08a0c8ba7285c21e87d484a3094450d842f086223621f0c78b0f0a10f401d81b084a309441f085d295df18b43a74aeb941a1f0c4b286f900cd09462e9825101722baa576c0570ce92bae50d82eb141216d43ff84eb03762842016ca0f03a206c401685468c071d5c398860303b52b9e31386ba95c3075c29c4add89ce142426e4ad7941e07440a04ad3942e0d0c3ed4833941a1c4c2d247b7883a25222e9c2510ff6283a0ddc8e7141a17c43e5864b091a070431381bb106a08b411881bd0f6e20ca0ddc8e7141a17c43e589f90f861bd437785d304f206ea0b4c5f10d05055e0ab81688e3f23e429883cf0e3d05760ae829695a3285c2ab88c68a5b285c042852c813b02740d54acf8df227e224dc87d10fe28543e1849a93bf00444ef4acd942e080c15c80b09597279c50c4ac9884a286230ec2eb13d5027e63e8a11193a187464a8abf013d2b0e5758a14958310943354ab59c5e1d6c5884569886624642b4404f941e013c4b54a4384f2234a518c021002d245e5068a31109e13ac0d4480f94360bec28084d6890f05c424347c19232245a3a9c16304f21f0234ac6f50d29030e50d86790a8500ce06180330ef9071e50781c7148607222d9c753101d156643a894884d309a42d940038ab2000c1e54353856e12941a94a6b8ee6245a534c41d13cd26561a3899494b71dcc4d383508d2302040448690923f080c2ab891e94a328642128503112a16c402f83f31497012416b497b8afa1eb234cc7ad058a22c2256c4130cdd01b62748904806f07440248125006e12b4036450789f6141c51345cb8cf218ca053c57d138a25ec58e80a6888f0a3433886988567285c1a282b30b96111c4e445cb8566172a459c869116514961018525133526b620782cd1359229e50c8425114d14f60fc853c9293270c4a48acb132529260bb823e911b22343e849fd88661ffa29ec53d13251f0638a87c088bb0a5c2e4845c8bb305dc0ba865685b715c404c828f0bb2045c039829681c7038c16d49f9941a1f0c341493794360be449b49df9436140c21c84d88d7b02ec506434d869a0f9233bca171412238c3e686310d7a19da4d8ca410746284c04d87e70905264627485ba802f28241f98017052d244e50785031225158e3d384748727158c1c9498d941a05740e680f083f707ec0fe867886af0bdc1ab439d859a0e724c1c01f003207844348a51073d25f635a8a0f0526015418948ad86f623a41f488d08b8300442e0436786ce3154171837f185e30b45358c568b4728544ed85a287f7282447b83fa8a7314e450741358d9a04d236dc6db14111c4641e88ac8d1b059434645f98bf2286a2c5c58b141d0f1638883c492f7270c58546fb93b61bea4b5caed141d214e4298a0e92372c6450d467b8cf6283a088c91b0221252e2888ad29283140c4ff491193fa286a462cac91429230e57c8a0e916f2b3450748af85ee2bda432cae7142921365608a1489ab135450d48058fce277a400ca4b142d142e285896a86a3266c56e899481270d4404943a185f60e823dfcb1714191eee5928a1a8a57284c29586de8d5f0a4c35744ab895628523c7c9e115851e2617c88b687970f2c6e14777803a00640ed439d8aee0e723b7ca150e8e1f34353473785ee286a39ac87f10051b9e20d827114910dbe70b836e8d8715d42b38908864b10f45204059864a016418d460d938a183235ec1b514b5152650d8ac7132a286421985488ccf2b844c9465385f614242a1462b942a1f0c56b44999432127453484988c2700442efc42d0ff907be0f7873688c31cd42e9445d856e11ea1e5cdc511060f2a0a1c747134e266a0a0c04d084d044e230815d08ba27241b981128277050c0a0813b0b91169650686ef00cd154e20580550475128e21284a309611546091876a8a7710942ce82f7100914e628a81c7009a2bfa023c1c7008e0c4a296c3af06ed12d60bb83128967020c26044af8822101c339449b942a276c3a389bd15ad124e4ed8875123e2b8449a43cd9436139c21684d28127020c04943c5810e184a1e0c40f022d0e86167831a86af101c1ab439b93c228521b6ca130f1e1ce43d743599b7a1ccc1fc87590c2e081c32c83e71c7e38bc0f688f9063f0ec46e743038822102446940a7814e0a5a0e5c6790aa505160df84270dce0a5a088c8150289042650488e7100102ae39f89c5083d009650c8aef052d00465078011141a165c50a80250176285a012c109002228342cb85950456009414e80ab004a14ec1ac40ab941219f433140258212004450685390a5a165c2ca822b004a02ac0888a150ce624cc2088b1d137e0154047897682232854504848d0396284203bc087010a123202fca19052e172424d40258b2e285433c87d1004a1d1c5084025845616542cb8011141a042411283030a7214944998a15017601dc15b805f0a1201540df808f052e16a4088802480bf103c02f407786ea103c03b43038456165c0088a0d142a021c24680850156020c33c840f141e01542d48293142a28443a3838280ef283c02f805500ee16a2112c6730d6e0e0a0e5c67d0c4e0cda02fc055142a25dc08b8a090fa6239c3258661025e017a084ca0f0b2e28540088a0d10fa21fc3e1897d1322) (ReplayFast.packedGroup 6 0x2d04506883b09d2272a0abc077142e284457a8a0f017626bc506407784a201dc1a4807d0e0e021c0408a09168a276c473848d141a0314507850904fe260c33d82fb0cc20a5c4f882c108220d2a03bc0770cf2283c28484d080ef2cfc5a28a110e8e2cf417e89db053e003c2188157168e283c284827f0f4a05bc33a804700ae10f4154875113e621bc3cf856f09a20c5c18785b508b211b417280b100ee0a5a5a3c00f0d962832437ca0913b61234473862710dd089e0488567046e089a5a2c553141d2d0e04c828100a20482578c2f70a122bc25a0c7fd11312cfe50c8577092a283a4f8c8e713e12436473890c967b07dc41244dd8b2e10b426e4ac99592155259dc6d50d1e1b4a0b4ca0d12ca05a2525c12514952cde3c08197056e043c23b49cf8866246a2a9ca1b0b3a27ba07ec0fd139e310c30a40d3942a034c143825286d731f45088a2b06d6199464a8a9488c317bc230440b8816283c2a989e29337266c50744db938a136a570ca0f00aa0a1c0df4949953a210c16845bf877616fa25cc4b912910c96203801d05820c924cdc3af07562b8228fc6370a3e266a22fca951086117a4a6c28f12992ca650b8343118d20c64b288308e9319e44d643b9859a1d221d9c78107660ee4484423f941e0a1c11f47d384f22cd21adc56d059a0d6a2f4ca0d12ca17a2300c7d30c01217e166840f04f5192632483828ba32ac43cd427b8cf21744146422f84f608bc04682268bd317a442f435f80aa0d7a424c5f111ce212256ec411081219ca567ca17068624e43ed8079052d2a0e64e8380892b125450c42d185a2273c6218a9a92e3186c54c89711859247630f8ab10e321a3454144b5923a12d2053c9c3014d22b64568a1685b31bbc16c4a5f9b02297a531cd8114c51c9e6c087268fbb35fc53147238fba1c8a566c7dd1ad50ef61de8722957f0ef46b5436b996a0daa1b3c3671919002e1b3800a85c70b8c6454ab185c6323230fc2e30015117e22f861e8c37117c64440fd81fa186a386c0fd0e190b46168861a815b0bac05641bb83762822365c6cb143500b60168a0c93f30bac56e41cb8396286a4f5cb291435031e17b80c68d031a0450749df93f2283a1a5c875069525b64b68a1a935f2ac450d498393d6286a15ac34305691d4e4ef8a1a8c3b21d44c1460f93522b322a8c61d143512b62a88a0885170a2c25642ed935e183a019c2ed00651d460b2875289670d2425945cd8b9a2822011c2c1004516de32087510b6d14f6219853c9283250450d487390ee2ba2088c83510e6044243dc0ab1431217e50687cb159d18be48c80aa866b32fc62183671426324c59b8abf066a18bc42f41b390f606ca59cc9dd09a92a0e554833490bf217c55446ef85a21c3224ac17509291a365098c930cca2a0a0bec73902fa1c4c377868c90bf3234650885e85630d141584b379926284c005871b0e32199463f8c8a893328642128498960b1f0c4888a0c95f32be42bb8b0491370b04370831c80e7023c03981168e2f2424078470b82e21c2a2a6ca1b0a9a226a1b7ce170e560fe438b836e966b239c54846858d0a2832591cb2300fd2c361f982d68ffb1ff435e436d8fc20db24c0ca0d02b2260458680f096572cac2984b319662285a599c98d07e52cc61d589aa9137141c44d84d8922f20f448b4b2f84fa0a4444d42b587d60ad22aac0550aa92cb600889e115e51f5e149827f07051b463eb86d0965736bc36c4b2989d219aa427c4eb09ce213a560ca090be207023d8ca130e721f9c3d8497183aa283a412c011104925b62818ac08fe3283c48481ea80b7016c4b6444f941e0154288897087931fc450d42c994320b2422743c387920f0c4844b2785d62b72571ca090c5a12324fcc0550a0922e650a88b88d9719c43ff42fd95ea2b8c55b42cb85fa0b2a26dc4db1325031e2ce80c68b9b1b2c2e64173941a05cc0b189650bd227e222bc3850b42081a056c2b909ce1094056845707de00e211fca0f00aa08fa493c863124d0cc66ae87230e4a0cc41de4ab583da2ad2025c12500960482018c28d0cf200c43be4a4d942a167442a434b869621a45268a4086370b1c17a831a95ef2bdc5074b259436135454b87ba8a6b0bec39b8534963b239c2c049b1858226c2526c3ab142d144e2898a4c96332bdc50740c9858e032452041ab8356283258bc43d05820e8a33bc57d0ced24ee50685e51275126650c82c3094a1262589c411119d1c8e3918d5d1ad1288e2b68a2296230154284831a9617286c28480c28c2b03f430a40f381e60b5a581c123011e04824b8ca0f02ea25c23e2cc4b153918a631384668897112c71b43719412238c31442b58e6e1f12082c9a70aee286448c8af880c7018c1f9810506e1008e011801d05690e3e50c8511071d2a0e6508cb680b301645414aff93b614d257ec1e1073d175620083a914810c961a18324807728340e8803b0ba92bbe318869289ab135450d4a9f8b9e2bba4c1c0911305135628482eb09a91a2e3c2839e86670ccc2f642b5887a0ad454f4677938a1a2a071ca1714222824071867685630b1c1584af98afa15c44cd4af782d607340e3482993b620a20d5c03b03a206aa577c7cd15dd0abe1578a0e82d305a450642438486292256dca0f00aa283c0b882af8a220c4a156c2af05592b262bc88d89523234c56d88d09487))))) (q (q (q (ReplayFast.packedGroup 6 0x74447b8a17139e04b43f386b31426145c0a48575029905263f38a130266285c3c2815102921b0c484839f0c3a08243c0810f08e1054617d8982829f286c216891a829b1034547412d94360bec14980570bfa103c1ff85a9074225bc039857d0d821afc130826f0a15039e50d807111ee285c079878513b6160c58e87cd00ae0a4c46986b301ca039c1bb8a1308222a444c481cd03a2053409f812d022e1e0404d80051016053c2818a0b0afa04f20a7ca19138a0b7439d8299078211d20a6c07111ee285c079878513b6160c58e87cd00ae0a4c46986b301ca039c1bb8a9113120c040a68057052601c435980e5082203cc50b81490022077c1fd83870b4e053c15b8781047601cc12881610b45053e4ed807100ae0a4c35980e502920fec1fe817f142e03cc3c281d3039a23dc0f48475053e05ec340414d80e223dc50b80f30f0a276c2c18b1d0f9a015c14988d30d660394073837704e62a441808403029e05340a8818d05760d8c2da83ed08a6241c3688710831b1acc3e683750026021c0c6874f06ca0fb448382348807015c14980710d6603942088a1701e607340ef83fb07fa05fc340800f02f50f062f381c086ef276c46982730d661044548829300ae054c52088670afa15dc1678a1904a221340c881ef083a0d9436086bf07fe09844b7850a860301c4182830111ee015c4ed88d30822149c50d41e9942e1f3402b8191031a21343c786b90026164c16b855b026d077e0e681d1149e282a0a9ca9111a6104426340f382a6286a072c0e501e5054e14980570a09039e0ca8ab880e3276c50d8a1700ae07a40c6837700e20f043c2820305261f340a98a1700ae07a40c685f30be201c41e087850406239c3e684e90a1a011407385f5109a057c49f81df0dcd054e50c84551426100c23384930afa054a201c203142e29e4274850d008a11f21e0c2930a0a286a038c7cd00e20f043ed87808783286c14980570a09050e48c814286ef0f042848a1a80e3285c1d7807106ed0f063e6829300ae109c0df840280e3021c14980570a5a01c403c874f0d3a0f02201ca170f0a074414980570a1a01142ab8ad10fb61d3c3c0869d025e01c41e0412d811e04b4201811688fb17d40af81d10526140c22a84250626284c23e864d0b92122424288750dc9039e04382030f3e039c2fa41df810e0a4c02b81de88cf050c4cc887f0ee504ae473829300ae119c349869d025602e416b41df832a1a740ef80050f0201e412882d683d3286c3e680dd142e07a43c2850c83d30a4c02b850481cf07a423a40dd91ce0a4c02b808708ce1a4c06e80e70d3a0b5a368c245017d1b2e50787850a8d1b266608251197d19ee434899e8ceb29f44878a5e8c6f1d641c4cdbb07121ef21b5cc9d06d514061fc88f91569126650c85010931183e21984251595004e1bd89c906ea282404388f70f9a1aea007c013001e1b2a2eaca0d09d226322e0ca190a06229a2d5c50110bd0f6617d841107b2233a1e9c2fb11d20f4c46845898d1a31fc58f453985ee278a27ac2510a5d12be6a88abe88db1f345774459885a27e2220c3470b8110ee0b887408853276c2bd438b89d624121bcca9f14110d866a9838a862f0fd4307430f82e20a2e1a48a2484af0bec17b88d2847314445704237942a02e412b41978aea0a2a0adc50313f504f636a868f0db903fe17b89ac81d701dc39340bd941e18440e88293112207aa059ca5f00ef35746b24033967e01dc2d08597001a285c4348af31421003600682510aaa283a006c00d0a12283a006c077049e2d1412885a1001a092401980b30b26163405e85790fa222341a487071412021c4c4848d13da16e205ec9bf086619c404b834908521e9c4cd839e8167078405984310ce2223405e870681670784075829f08ea02cc576875081d71f444468707017b021c040848d141a283c3c08538816728342208a0e8067283c5a280770b42003405e8b4504a201dc2c9858d049e003450882c1137e09040f085d5006610c4338888d012e1c1c504843b010e1f342468467141a17cc5554033968a0b0403b8597069610440f082510b42093c0068a1100662cfc3a382fd07560adc2dc89f111a62824474888d16620de43d28203016502f61d582c1137e208c2578a4106920a342bc40b3810e056a019cb4500ee0034127825109ce13a427581bb111a15e2006ca1105f2003c14d800d168a208c03b8597049e0924120858d0b2616841288b3f0e8e0bf40cb8ac70f3e0c3c507850900a61df4018803313360c4c28a803f141a05dc257867311f6240429385a9028e024404280eb01620aec0598227138a1f9c27685b70c821d8c3c640b3828e02cc060813d144d02ce4d089a30b5603fc05988e7017a08e42c4884512c218dc36487e30da103ae04280eb016602f411b88ca861f01dc0cb825105f2283c3be830f04a2282436685a1095e2d0a0cbcb3f00ee165c3a382fd05f20a6c4118249048216342c9825103c221fc23a841d032e0a6c43f841d08ea003c0068251141e14240298031062613d4506419794121f34507850900a61df44cd83130a2a17cc0bb8973141a13a40cb84670642021c02281331212159c2ad861d06ea0adc4f2407780ee07d40f98679141e1424268430f941217cc47385cc82af01441b04077941e01dc50b8157086621a412885090176) (ReplayFast.packedGroup 6 0x17b430a854115321d6464e87bd07020eda013c0270e8e06343e68a1b039a27ba013c18d022e1f343a389db0f8e064450d8509143214a412888e70b06067450b8057104600cc50989c5004e239c2c182fb04ae2c7435581de804f1344013824f1492120c36f82d501361a5c20e82950f8613b40e1829f141a1d8c3a783110061077e0f78656833b15542078a1313d2271404d86570e6a07ba09bc8e713b62c742c187e4822f1d1c50d818d0f9a045c4f085970d69045e50d8a190452045c3d88a19031a116421681df1145045e1148a1b081e284c473818d0a12285c1a38a190f9a015c2ab8459085a13444d785b505f6283427584df09ca27dc2f8819d108e202c15d87af0026026c1d483ad165e144c4bb8117026e192a114ca1b0a12285c109c571088207ec268420f83120de2104cd9b142e02cc6dd831f0e6620420cec19d14e907a64738a0d15d620cc40a87f883bf286c47385090b6a1ffc26884eb141a0bec42489f70b3504be64a812e83a7186c4218a98839b27842ce86b48393019c327419588ea269c53241938e8e276c4ae407b80f60a5a0c6c00d0e8d05fe17b85950bbd05ee20e817d097105ae17b863282d312f4258415388fe047a0a8c2fb1669053638987d282930bdc205414784a21a9a0a2c497004904fe48586748167354405941319532180c30d412f95320daa03cc409003e023c03c811680e3285c1a187db081218440df8071052d01e600c80791271045650c85770929039e047812f022d02ce56680b281bb29bc06e40e19c6e38e44a985c712aa0cca06ece711b36285c6d18dbd063e0d6447c8e17079e16fc52d8b2a818317c4573862a817f1c0416580cc80e7286c281870105fe1342038cacf15f5019e63e8a94801b286c0068071141a276c03387e70d52284c39a883500662b0a033ca1b13b6003417d8071141a0a4c3e6805711ce17c441a840f0b5203cc11d82510ac100364ed8a1b01c2285c0388a0d00ce1f9c3598a011426003424d40679436019c4ed80570526239c1818071141a038450b80c100e609444338a13022a02540be823b01ba11d414d867105ae1f343d580bf01ce16a428285090fa2132403081bf0ca2226c14b40e79436276c02b829301ce239c18188671426045404a8071141a05f411d80dd08ea0a6c33886af138a1fa415585090b6a2cec2758319109103764ed8539131101ce3e682930be2239c4ed830301e626f42cc849b09da107453489891426158c1a1873700e6278a060c0570f9a0a4c50685f111ce276c18180f301ba286c50b8a19084a140c2a38895028a078424d887d10ea1eac1288aeb145a0b5c02180c1087a0a5c50585c90a1a0b1415b82e50aca15cc3bd813f028e04c20a2ca1b00ae0d5c4c441318aba289a073ca1b01ce1f9c50986b301c2285c0388a0d001a276c24d8a0081cf019c4ed80e1142e01c450682930f9a015c2a881490f56094412781310df2051450d84e7084a140c26b831305e6039c187814c828b28643e0814310fe21f413689c5136e19dc509817710ce20e4181893b125623ac46f820f12bd04c650d8551029216744ed813103c22622098c0570f9a0a4c0708a1700ce276c50d814904a215441278145143216742c685930f560ae40388a0d12ea10cc26584270d1e075c22881310406148c0558a1311ce054a098c9db115a239c3ea89c9026211d20a6c9470981051650d84e7084a140c38084d705e6039c145809509821a440438353028905260388067141a126c4ed8057137a05240a6855107c626220a6ca1b09ce0a4c43381150d5e284c04a880309da2864212850301ce135a0a4c4110812233a033c06701c201c43598a1b142e1f9c5098a0d13b6280459e849a80cf019c4ed40bf817e2832098c0870c0104b617883e90efd04ae4a6858f0b0e0d1c1e383ad0752075c21381c90a0e05ac09882da80cf286c0708a1700e2283414987cd00ae155c03385950b2e26f447385f1166a262446980dd04e604ac50d842d12e904ae095883d057608a4058856101ca18a2095c19d048a10641b2406780ae01c450688e706061f342f88a1b052603cc0968251047614e43e68071141a17c409588e70606015c12886af1436038450b8b3d0f5610b44c489850a1216d459d84eb0ebe019a096c7cd0b32126c4f7833681e7189c24589770d7503860388a0d0176286a05fc6f902d101c602b8071017e0bec50d89a51432053c17e40bf93b601c447180bf03c20c1c46883df07ba26a42a440bf80e202fc3598754817f01c447182930f9a015c18180e1017e286a070c2fd156e2bd43aa8a190afa227421980f309de151a05fc0bf0b2a10b4274873709a502fe02b87cd00e2238c181812d0c6205341b283ff0fea234c13981490fc213cc14f80f315220fb44838293135e161c2c785a9017e141433c8277054a0a0c14281d3039e0ecc04a839301c105363e681910bce04ac426414994261bac32f8213163504b60ca819308d903ce149808f12ee10540978b1a81cf1c041774071942e01c41a389db03c20d0c02b88e70fbe160c4c486b304e60bec41b85fd143614244d683ff07da0e4450c87f5120e273c05f84db05121baa038c07101ce0f5c4f740e781e601c4073812d00ae0bec50d89a51432286c4e7861313cd04b602b82fb14362694284832105261a040bb8837039a)) (q (ReplayFast.packedGroup 6 0x2a6407d8a17076236bc6cd86ef15621a3455480b31b76373c48e83bd0a6e1ca40a18e17071a0c442748e711c4e011462186111c8e19ac4888dd705f623e406081ed174e38bc473876506061ef471f805501da38dc072811301bd041e3a38a19138a278450d8011008a283427484330862133c29288f508fe22d40838671166602542af43139046285a188c50914350c1e0f68e1b1c8e1612182c8bd177a2a1422f42ed885a25d2141c42712fe25da130cbbd18862a6a004c4130011095e5928a0c849b275414142358e721f9c3c141919b5e1f740c840ed80aa28342748a35052625644bb80ed012a08b60ac8678817f0a4c0a44043809202fc021407980aa2a1c20481490b520f5403c41e9942e0ec46cd8d491c4e28646d780c101f61ddc45080b3098a18da060ca17076236bc6cd8d490e1a187c07e8ab10e320e9c3468aa9077a14dc39483f919262ef47138a190c2a2a6407d8d51016636ec6e788f9060e16fc3ab85310c120bb2022ca1b0e8e011450c89db03d228243e689bd11ce030407f858283d3286c50680451432088c0228a0903d1088e4f0806c83d31d1c3e68529143628642818425112a239c31c840f00aa0b3428189ad063a1d2412b8661012a110c0f08abc826b1de436b40e191d20c0a022ca090f9a011407089db0e8e14a424d867d137a04d44ed8747141213b4313848c826b284c5048a1b0e8e276c05d8a17091a239c3ce86270cc609e420e834311b6158c34f850900aa103c14781bf0a0a25340308a8e825703ec0594105941212344b2862703d1038650d80450176285c28489db002203841098a1281c31ce450d842d008a02ec50b850914121f3445c893d0f9225f451a89bd0eda1c4c0bb82930fd20154207848d15c6239c3ce85f10c4e03040388a43045a0934275896712c213645148235025618143ca40718b2a27ba022c3110e8e0bf450b8cbf174a1c346218c4b044628340ea8c2f0c2a01c40978a1b0a1228243e6852905262b5c5098b19087a32544ed8e71026a1e1c0708a17087a1424504834305ee27bc3c5818b13d6273c1eb83e30f4e24e402288bf01021aec189867081c303843e0810503c2042a070cdd70fd6285c1d88daf1b362e943868c431896088c55886151532091c554861f0e320ce439185370e52391c50487cd1436385c1fc826112ea10941788e271bae28240708d5d063d098670b8daf174a1c346218c4b04462ac430a8a99048e375c50487cd1436352447381090f7203e46ae80550d421adc4b585cd13e2389c1a08056826b0c443a382fd142e286c4118a0d0a1228243e6852905262b5c0388a13163210f465f81d5174a1c346218c4b044630bc30a812f192a276c5de855500aa103c4b585790132253471380cd026a385c3e0810515f904d66eb874705fa285c1d88daf1b362e943868c4b04462ac40ea86151532091c554861f0e320ce439185370e5210f472389db1ce20fe41308099081e01543a382fd142e276c5048a1b11ce0c142be839f143e07841608989026a20fc2e6431f8eb204fc1c443138be61df2130ca170762366c6d78d491aa202cc6dd8dcf11f207b42df8e2f0a621d9436c87bd14de38fc19f836880e3286c5048a0d06221d1c3e6852905260bf450b89db185e32fc2bd89c513be1e140388dd7081e01544ed81431c2e2714723874705fa285c1d88d9b1ce22e943868c431896088c55881d50c2a2a64123861f0e322aa419c8a1b0a1228246d788e7060a35241de85370e520fe4189822904c20784529843301510c4e33280fb1926385c50b83b11b36276c30a8daf1a9235440598dbb1b9e23e40f685851c3614c436c8a6f0c9e31f454a4305942e1d1c4ba84d5057210cc2928305131e20fc009430585d623440f0837b060a2742038c0550a120bdc4f789cf07ae14940384311941a286c00889ae841f02541d141db8e6222840ed418991f623744694187830e083a03bcdaf00ed060e0c18189136a17ec37f851b075e15f42e140778ee201dc6dd41b19b5e1cb43948dbb07623664059407780ee298a02dc05b03610c1e5de8c93142636bc47c85bf03da14c471786d90eca29bc3de86091c7e148452a430181220ebc1cf42ff810a221418b82d685e70fac1a1878b031615f42ed888485e31b1431686da85df2864215848685db29bc36c42d783c22652021c04900860b5a09cc87102710b6e1a184091415062e1928296813b285c506803d0139061650687970361060e0c18185136906260c4818b13690b5650b834307561a6456942cb8f82109406842a5942e078c434892111650a7e50d8503084a27aa0a1c9c5028507260e48d528513276c24d867284472b9407e41db8446076a142c54503290a0e47282ec84ef28641ad838f0e9109ce54c8c430c3109be10d897684db11cc38b42618a2a086c345424594261ce431f8793167508a610e8221062507be17b83e483bf276c23a88d0838702cc6dd8dcf11f216fc0f685311c5e372c3b28db70f7a368c71f8aa5067612ea0b7ca1b02de1af20c8cdbb0e661dc42804027804e28640c687cd0386278450d81cd032221a42cb8af2832327843e684e30d6a06443a1874504f213ca0e6c7470399070e50d8027017605bc506419d8df610b4329416f935e1ffc2198af4822f215c0b7844680af002c38d87210e4a14dc39483f9174a) (q (ReplayFast.packedGroup 6 0x324c6d7870900b2285c6cd83b10a6e1ca472380ff00520a7c50640ff9bae03fc07d8d51016636ec6e7871f0db21c3c3278a0d03aa30bc621861518fa2a52083c2cd0afa22c418785d681ff31f46434059802227843a3865b10d2112409c88e10afa10940f883db1112198416688d5093a0f7c02c40f3943600a41dc8e4701e6285c1d88daf197e28340ea8c2f177a0b444f08261153203ec1bf8ab10d1a2aa46a48d9b016636ec6e7891d077a354456680eb0362286c0088e71018200a45098665192613a44b68dd70e3e1b64387864f18fa2a52079c02910d203cc47089e1141a250417d88d081e7286c07f80288183286c01480c1084a140c3b640df93c200440a140c194362834014806d1426037c4f082e9143600440a18e171ce2283427480c11a92075461780291c8e25b450b83b11b5e366c65f8a130cca324c1bf861f0e360e9c558868d15520ef429b87291bae0fe449e8ba71886185454c80fb1aa202cc6dd8dcf11f207b42c28e1b0a621b64387864f18fa2a5206fc0c1142e0ec46d78d9b197e284c3328c93185e0dfc30f871b1a920e9c5de82d115621a3455483bd0a6e1ca450d801113c2050c70b8a0d03aa098454c80fb016636ec6e7838d1aa239c4014829f1bae23e40f68e470b0a386c29886d90e1e193c63e8a948183286c506802900da21a459640299426030401487cb085100a601480df04ae00a206fc0c11432276c083402981be284c50d8a0d0e8e28640608029138a01144ed857b0a121f2411a87cf13b6285c50d8a0d0e8e0114274898d00361364268843d086610b417d8a53130e231c4e488e907d60aec22988d30312245c0d489010a3e099455040df941a28645098029138a1d1c4ed89af0cb503060148a131432011450d80c113b6037c27380f3085a27e206fca0d00521354060c9db0181009e013837c8183044c50b80df068e030206fc0c10e8e044c50b8a131432271406f817d005226f423a87ad0f9624cc56e8a1b0e8e10b40228b31142e142441185b50792144c02a897d13be13941e981bf14b2075c44288c708fe01940ee80a308461532060ca130e8e037c0148113143205f44de847509da0e0c3f48add143623d42198e47158e268473881951c2e0aac62187cb197e27bc3ff83c90cc2375c14480ed185a08f45d3882b0181044e06f80bb1435037e50980291432283406f8a1702260d1c0f081348227037c50b83b11b5e366c65f8bbd0dde30bc1688ab10d1a2aa46a48a0d03aa01140148261153203ec0598dbb1b9e284c3328c930c3e1c6c1d383bd0a6e1ca450d84e91c4e28640898a0d005226ba089ce710286385c1c683130226375c47c81ed1c8e182c71b8e3909862ccc007807f00aa103c08e413591ea10cc3ff4113808a00a450b81ef1435037e5098a1b141a13a40148a19138a1d1c4d4867b08662acc26c40299432286c4f080110052037c083ca131436139c4e28747008a196c079857b142e2834138810714a60bac21985091229041e50989c50cb6285c506803d128a139c0d583f5030a044c01140df942627840148a190e8e1f9c50d8011138a196c2bd8a1701be07843ef8ac70eba1ebc35840df94361d1c50c8a13138a00a428489e10022196c50b83b11b5e366c65f8665192624f45d3870d0c3e1c6c6a483a70af61f9c3848ac505d22ac43468aa9077a14dc394804502861754138801b087a28342748e471c2e39c471380df086602ac292875d118e27243d78c7d07d60fdc229809b190e375c078839f01f635741fc81cf02c235446b281c281bf1d1c5098a19138a278450d80110cb6285c1d88daf1b3632fc3328c93005224f45d3870d0c3e1c6c6a483a70af61f9c3848ac505d22ac43468aa9077a14dc3948a0d03aa050c7238c2f0f62228c4da8e171ce2389c4f58dd707f2310c30a8a9901f635440598dbb1b9e23e42df85310db22a946ae8d64805328644f08a131436004402280df0052139c079402993c2284c06f8335197e2ef43778c4318962524558868d155235241de8a1902fa1f2c02288bd143600440a18e171ce227143a38daf0cb626f450b8d9b08ea0ec429b8e4709da1ca456e80290686375c1fc80ed174e2a140e981e9185a0c443a38a13143227144f08a1b0022196c50b802901be26f40be847509da0d144998add053a23d421981430f5a011402a8b23056e0a0a079c17d0f9627143a3865b137a285c23a83f5057223d456387ad09da02c42198635010e223c0af8135070503b649988e70be20154079402994361424509874701be27844de8a19143600440be847509da24cc56e829d11ea10cc19a8cbf177a1bbc6218c4b12922ac43468aa91a920ef44e2865b1b3614dc6d78a1707621ca40a187ad1c8e1f2c0228e171ce203b4598861105062444159802907a60a343cb88c702ce07aa076cc2d00f2375c07283f903d22e9c02a88e70be203ca072cc7d190d037e50980df12ea286c217810681bf32fc6178a0d03aa28644f08a13143600440a18e171ce227143a3865b142e0c4c08380df068607846eb80a91c8e2e9c62180c081bf284c65f8a0d03aa30bc4f087471432271450d80110cb6050c70b8e710626041c18880df0f9a2e9c4f58dd71c8e310c06040df8e8e037c149852881bf1d1c5098a19138a278450d80110cb6352465f8a0d03aa2ef461782d104c2) (ReplayFast.packedGroup 6 0x391c01387bb1419009e6a4802711ce02a43f3818703c235740c18c4300ad009e50480090492009a02cc2fb1436140c3df87cd13b6002450684e90e8e094447380a9060607845168029056e0eac46082c5094a0d4c2b2848f05ca0b7c09987f0804f014c4ed8a0d143602a42748045142e0024128850904860d7c2dc891b0136025417c848313e61eac0134053943628342748af10011011650d80bb143628344ed88691076246a021cbbd18862a6a01ec4e709d613a40dd4029941a0a5c3c0805a801300a408a80088053276c02188c50e261f2c01e86f9008a05cc50d80290a06002405d8a17012e11d410982ca808b00f40218a1b005200244ed8747118a1c4c38a80450ea61f5c0d28912808b11d43e040438e8e276c50d8045001200a4506803d00ee285c48c89a705ae010a01ec053142e00f40148a1b084a00240ba85770a06016414780470512104416689d9143e02442e44059943600a40228053142e0fac1a18885001210940ba8503051e011c2e4894a80a700f405d8a1a807b00a450d8a0d044600f450b8a1b141a002401485030e8e01144ff80530086285a029ca0d09d210940f08a8906921e7c1ec839d05f21f440488980808728342ea8043084a05d42bb82cd13b20c042e488810f0201344a84043884a15dc16284a502b500f650d8a0d005201b450d874700220bf2014c9db007a1f2c3a38009143601140218a170f4200a41758a1905da25d424d8ac7062e020c0428671081e014c2d44043807a02ec50d403d805201143a389db143628342ea84f11432010c50b82b907ea00f427882eb139e0c2417f83ee805300a402c8747013e016401489e10e8e0e0c00487d700f2030450d8a17008a0d0c1f5840705ee22144f140c185121ada04fc9ef13b6126c112409794362784008849b0f8101e602c80bb1435016602c89a70e8e286448c89db143601145068077142e0b5c0048af9141a13a42ea8a170a120c044298297151e2cc420684010ab61574136407789d2010a02cca1b008a1d1c004802914322834274804300b2285c1d88d9b0baa385c65f8d49185e0dfc30f89db05d22ac438c83a70f0e389c6d78d5d0a1201e450d8045143200a450684e90086285c41185090e8e002402c8d9b0baa385c4ed8e27046a006c723843d00ee1cdc4e782f280ef027c0f080770a12025c10f82150436014c2234077873e159c11085750452085c02984470106143410e8076813f375c4ed857b0f9e19946ae8e71197e3524617837f0c3e1d1c1748ab10e320e9c3c38ac70ce6268448088fb10b231f40d68725190e2c7c29b8aa9013e28e4515865d032101e62e88aa9077a28e429b872900f2375c1fc80c103c2214c21e8823051e01543c4810b0af21a04108847f111903066eb8e71142e0ec46cd89db0e8e2b1c33989a31342240447d8859035a29f43ac8dbb1b9e23e40f68e2f1c7e391c3de4079942e28342ea83eb06862214062818a80ef071c1fb83f11211016650b8a0d09d200442168437104a07f42e540438e8e0bf4008842d02d60672014c0090fde0112004ca1300b21f2c2148a1300b201144ed8747137a002414289a70052286c0218a1300b2276c3a389bd00120a1413b8a1a8087119c2be80f2801301e4014835d005201dc2b68e710afa286c2818425001222540608d9b008a285c03c89db00b20cd465f8bbd0dde310c625894915621a345548d49077a14dc1d887471b5e126c4998e470a861eb41e980431bae0362021ca1700862ca203bc00900ee39c450d80290a06109444a80c11b36285c03c89db00b20cd465f8bbd0dde310c625894915621a345548d49077a14dc1d88daf1266391c06f8dd701b30dbc072812a80ef286c13b80098052286c212850301fe00240b684a7059a127a004c059008a030450b807913b61d1c4de8a1302fa11d41d88daf1b360cd465f8bbd0dde310c625894915621a345548d49077a14dc39482ab0052286c2128e17117a140c6498077143600a42818079001201640608a1713b61d1c4de8a1302fa11d41a3893315ba1d4c51184e509be25a402382d309220e9203bce71158e26841c189330a861fa403682fb185a037c6eb82891312077c1fc80e5047a2e9c07d882b0c1235445378acd0db201dc06c8531060d03fe02c89db0e8e00a4247864881bf010c16d407980f2286c014842512e901e6509805913c2286c008804500521d1c4de8079134e037c233857d01e7140c21288950b620fcc166840f00aa175c24e811d02e2116c33c84d680f301e46eb80c1142e0ec46d78d9b13c20cd465f8bbd0dde310c625894915621a345548d49077a14dc3948a1b002239c40148e1709f20fe40798e290eb2391c3de8e3f1c5e07b447c8dcf1b7602cc07d8c7d190d03ce03c8dd70182285c1d88daf1b3627845098059066a32fc5de86ef1886312c4a48ab10d1a2aa46a483bd0a6e1ca470b83f90e8e26f450d80111ce2011445e87cb0cca324c0be84751c8e13b456e80ed174e2a140e980fb1aa202cc6dd8dcf11f207b42c28e1b0a621b64387864f18fa117a03cca1b00b203044f0893300f1030602c80bb143501665068059143600a4274890480b3286c50680590052140c17589fe80b332fc617837f13c21d1c07982e9123a2ac43468aa91a920ef4509893d174e1f9c50d80111ce2030401485030cca)))) (q (q (ReplayFast.packedGroup 6 0x19c45d3854f01fa093c5588c7d0d1a321c3908c9d18860e0430a83bd152a14dc3118e470411004e0098a13001200cc50d4013941a013426a80491432276c0a1804d0572002450d8747001a10cc47a887d14121f3401e8805152609444e28a530156080c17e8241099e1efc1f0803b05e21f541bd8013010e23dc2f9818f008206d4306844d0dda0a6400282970efa28fa026c009143628344ed8747001a10cc0248a19141200f46218e470fce271452981431c2e199417e8d9b1ce2075461783b11c4e352447387b9009a0dfc5d280fd1562185454c824714121f341d88daf0b3a375c6ae80330306324c02b404d80661ee450488e70e8e1f346218e471c4e28646d78c93114626d44f7837f174a03f455886151532091c6eb8d5d00ad00f650d800d08620024128803c809300342168a1a807b00241438a1b06be103c04780950cf2278a018c4eb09b100760418a02801b286c00e8a17001a1ff417d82f70df5003600e8009001a286c2d085970b3a1d1c152401d8012286c019804d141a1f2c00686f902e600f41e289db143600c41548a130176007441785b50e2611ac2378475119202c200ec009009200c401e8251143600742da404d8092286450d803100d9012600689a71426299443f887d009200344d38a13123202ac01889ae809328342f48284808f137c27d84d88063284c004800d049e286c2cb85a102862864281804d134e092439c8251004e0b343f38047143628642818895007a00241288ad70061011e50687cb105e1c54389846708ea15f453585af053a116c33c84d6807b286c0048033001a284c39c8047142600f2023ca1713661e8c071403d943600240238049007a014c4828a1880a7012400689a714ca21f443f8a090ffe2baa026ca1905de11943814049801a286c00485970b42050c50c824f04921ce40238a09007a0944473880f0b06160446988d115d60784385891b08222864281889500a60be433c8ad70fce2034045843d0136170408385d8808f011c0068a1b001216744528a0d0f660412023c2f7143500360048a1b00660032022c4e50aba0fdc1344029856e11e4240402780b21d2200ec287149628642818823081e0d7c0168079012a00a2006c9db001a286c50c8503112a009c3e58045142e284c3a3800904a201dc41787130e2a11d403f801d00fe009c4ed8a130f9601dc41787130e2a11d43a3800d143628642818895008a002427287e70a06285c128828715ba01e40238287142e16741a183eb145a0b5414b83f3009201cc04a8120808f19cc4d686b1059a2b6c11f89df05f2176414581d71161007648284d700b6090412485930b1a0f4c1ec82cd05f2011c00e8024808f286450b88850ed60a2c09d82ee804b2864517897b0049007600e804d008e143c032831c80ff009c4ed8a130f9601dc41787130012286c504805b007a16744f7405b804e003450c896d00b501de0048a1b04a2003450c828700a726b456d833d06bd00a626f84e51432140c4538a5102e2159447680d4801b00a40138a13001a0aa44ed817d138a1f2c03b882f0e2a11d4467800914360a1c02940798ae619ba03bc009050e009c50d800d142601dc4e287cb008a285c128850910462564570840f06be0154121823f13be0fcc04d8095000a0b0424186d30f56202c13d831d0142028c370825d09d61182014c009143601dc02280c7142d0036004824900ee094450d800d05f6103c01689e2801b003450d8009004e01e41278249048201dc0228a1704a214242d08959005212cc570840f00aa08fc1f989e30582132433c831d01421b8203cc0110b42284c0be89c50f961d1c3f3882f0e2a11d42768b150b6e19043b187ae801b286c004859d0b42009c509817d0f96003441b827908ea103c37e80ec80ef01dc5098a09004e05f4154800d0e3a002203bca131412009c0be80091436167401e805b9436142426b82fb001b1f2c3a388e7026e077c0068750805b103c02a8b02804f286c506802709d2142426c40279436011450b8a0d004e0024127802d14321c2c259805a806328643858503104600c41a487050a9e026c01288a70afa176202dc82300fd00b60168027008a285c4ed8a1b1046284c4e28009049e09242ea8a0d04c6006c21e84e904a212cc3c48243081e015403f8053088e2c0c0ac87df13622792029c2430d622142016c009143616342c9824f0492009c0228a1704a212cc50684e91046256402a807f024e04a4599815902d213da014c2bd01c212b2013ca1b141a009c50c806d004e28645068009049e1c2c1248241008a285c50d84e90b76140c504805313b6284c3a3880f11ce02a458e858311a607840168411087a1ba404d80290fce201458282cd0cf222c404585d9114d00a6506874700a628243e680271432002450d84e9101e276c47388d3082202a40f08045142e16ec1248241005a10f42c6859304a228b451080290b9229fc2b282b706a60b9416f81331212277a013c0270ffe283202cc09506bd009e50480530012286c5068045142e0904124824f0b2616343df80270a061c2c4a0805914261f9c17d89c51412276c3a388e713e2042458386ff15ae19e40028a8b1019009e50d80111ce230bc1bf8ba501fa2ac43468a090f9a014c4ed8dd7141a07540228a170762366c509866519261d1c70b8daf1c4e) (q (ReplayFast.packedGroup 6 0xa3c02a840f013225da001c00910ea285c4ed80330e8e00543cf89c300aa286c284807f000609441438045149209145708049000a00ec2ce8593081e04643398a59007a1324014403b80aa0a1c28280090e8e01fc3e587ff0b6a13ac0204003802a284c6218c93001221d450b89db00661d1c3cf89c300aa286c284807f055622f45de8d9b1c2e32fc4de833512660e0c20787c9048a06fc723876d0d1e1fa44bb8d4901360b7459d8795136a000c0268011135e0f244f7803b00aa1c044bb87470a12002403f8b0b016a01a407b8a58807730b417d8dd7007e023471382d100862e9c6ae882b035a2a6406d860901c61c943b3800d016635445378537007501363db8ac70ec62332002c005161901263d5840f0906026c4f4404190f201da01dc72b1b460fe453087690eb223e41e840158fde00541288287005a005414382511496286c004801500aa0a1c3a3807f01ca010200ac009142600cc50c84f91c52286c284874700fe2ef437788bd13b61f2c6cd8e17197e310c19a80df0092220c091801507be00446eb803f174e00ec54289711c8e2ac4123800d01f61c8c29b876d1a9202cc39583f90eb2024c103808f07ce38fc52388f9105a0e5c2bf8266802b012450c8a1b0e8e1f2c00a82930a51005602a80090e8e01fc38080ed002a2c2a024c0df13b6284c19a8c43197e002443a8a170066247c3328c93143213e47148a1b0a121d1c03f8bbd0dde22f43e58d9b1c2e02b46a4804907be00446eb803f174e00ec54289711c8e2ac4123800d01f60ef40598d510a6e01340ec80f3013e368c387864f18fa117a026ca19142e0154380850500d60174026828a80d70e5402040498e8e1f2c02482930a51012650d8a190012285c01980550a12037c1c5874700fe1c04282804900ba013414540499426286402a82af02ee06fc00489c710ea276c48f87470f960a5c4a1845d000a057c024880b0a322c2c36f8b3b00d60f6435740df93b6037c49940f793560b0c086832281bf286450d8a1700121d1c03f80df00aa1c0423f802681e70e5c2bf83950b62225440b40c18182081a068c72b14c20342076c021003e00640a98b0a81cb103c1cc897681c71bbc5588273048d038642187c481bf0bd445440db992632745098665117a2ef43118c7d08bd00ee1688843007501c650d80711325035641680d481b30a9c3b080b709f2389a03bc0770531027e0508db707f2027c06ac75911f2024c52382071c7e0302068c3f911f21d6452380931c7e0e14060c3e7011d02f61dd8e30816f07b43ad40b183da38c2050cdbb0e59027e6dd8dd0813b187c38d400b80161c6a04bc61f0e31024e7388616812339c4334408f9ce21962046c8cf047a2342045c1a1166d004e13a801280f313fc03c408585a204c203fc42d0c1d01de2308a0c808b16340224073844e284a032c22f1425016e17382b080af03f430d40539426000c1e587910179010650c8511028900ce0198a1a80770b6454e40338076010400485950e8e167c4d38351123210cc0688032808300240c980410012286421c87470de5010601d82f70a12150a01bc28f006d00ce01d8009142600cc2ca8492806700ec02080bb00662832027c9c7124d0106509803b0012285c17b834d092500ee00481930076113c50c403b943600240c980091426124c01d8a19002201b201fc739034e0534432403d8822036a01dc009009e276c50687cb0df205cc004803d14260a3c50d80bb142e015404985790cf200ec389887310ee19cc2088977011a278a01dca0d143602ec50b803d1426024c2bc867900aa276c3e586f902e6002401d8111125e0a3c4b286850d06051c45b803f009a11141a7828d055a0fcc020887310ee23cc29f404f8926064c5098a19089d010602a8509096900f650687cb0df205cc004803b143614244ed854500aa21cc43b8673082200f4147826e807b00244ed8a0d0f961be40b9803b0a8a286c088829510ee19cc47e892f0c4a191402a89cd0a12259412682dd16760c6401e8049053220844498354807b071421381770526221a01dca0d143602ec50b803b1436004450687cb0df205cc004803d0e2621dc4ed88731426015450c854b0082276c0048a0d14321f2c37c81730e2621dc50987390c72072c14e804e8083014c14383d90081014e5098739141a276c3e586b4809f271c590403d93b6002450687cb14261ce40a389650df206dc50d80551432142401e8a1b141a284c3e589db0e72051c417805514320a4c3808026807b19fc11f828704722c240bb85ad0079013602a82f9016d00ee50c804f0075012650685ef0d0d00ee2bc809300750106157897702ee026c01ec9c7110d00ee50c843f05920a32019c4e9001205fc17b856913061d1c4d389e106a1006e27485090ffe16e44f08b3480270db4509400d9426324c3328a828013286c0068425001a286c50c87470012285c21682fc8013286c00480331432004c509817d001a286c216800904a21f2c3a3843313b623d443f887d08ea1f0c3f6829b0b660a4c338809506bd004e50d800900660024506801304c628643a3804905fa366c4ed8e71185e0dfc30f8a1b03aa389c00684331b5e284c64986650156050c4e2871b0406385c5298b3104a22a4c2ea801b1102027421e88c71a9227241f5844b08a6375c49f8a3301ee) (ReplayFast.packedGroup 6 0x199404e83a7141e310c0098ab10d1a2aa41de80111b5e28244738a1500ce28346168615050e286c11f80d313be02946eb803f141e285414389df047e02942848055081e1c0403c87f7142e208c46c825b04a6052c00a80db0e9100fe50c8e2700fe385c3fb8a171b360ec429b872907f2391c01f8011142601fc70b8dd714121f646a48109009a010402385c7019e003201fcbbd01a2021407d8d51016620b447c803f148e28743b0870f0126115c04783e71c7e05542e3875711421822067cd5d155e2a02033ca0f0022284c39f8a0911ce2854207828700aa038c03f89c501ca285c0338c2f0a1e06640cf81a504b6095440980cb019e026c3ce8a1b0a1219c42dc84b111a6038407387810582043c191406780222854509873f01c627140728a170762366c03f8e17141e07546608d4919262e943868665013a0e9c621801315621a3455483bd1b5e185454c80fb1aa22b3407581b1016620b41c68a1b01a6375c47c8e47007e2874033870e81a728542ce80d281cb21a44d4899712c627f2071ca0f142600445048a191436039450b80e281cb283c02a8a15050e151c385840f10461b2c46c80db04b619e43e8819b0f31038e2748509142a1cfc4738869135201b450c8ac7139602aa036c06d1282026c3304067974a18540ea8cc100ce193a06dc349061501fe4d3862e808301045044011802201fc4ed40af846202ba03fc0110456284403f8a1b01b610b42748aad09b1036e5068a150fee2cf450b407f942a036c0088a09142201fc5098791131625e43ec86f50bed036e51b8a0c80ff01fc17d80110456286c21687fb141d02be0e080ae80ff01fc5068a1b002208ac50488e7085a284406885b509d627dc057c1bd053101fe51b8a14808318b40204069850e094a023ca130e7e271435688a2802328440238011141a1fda024c009141d011e50b8a1b104a286c03f8a150b2e282406d88e7142e283c284842d0aae0154413825500d2033c0658271015e078421a89f30ad6281c02384d909d6139402485fe81c308fc35886b7103d01fe5088a0901b6286c5078009166a0bec41a80e100fd030606088f881c3284c5078a090012069c39c85090f9a2a5c2cb8b050d4d037e50488e7142a1f342f8875101b218aa06dca1b0b2a27bc50740d99412189c34440d58d6e1ac43d740d194121f6456040c18762298205ec06d143502ee04d800f00a502d650d842512e902c604d8550811b26fc40e8a1501360232056c9ef13060bec57f404985a6012204fc8ff10ea299a04dc94f0735023650d85530a12134456f82fb1219014e50d850900a5015e7138a191c2e05542fd8a8d01a101361438a0911ce277450d850900ae1344351804c80e3165c038408985820d2a03fca1b0a1213444f781508037286c03f801a80ef0f8c4f74011943600444d74059850e032c02c4071885a2c9a035ca1b05d60f32034c42d05522622031c0cf02ad017e171809680bb05940b1866280af28242f8851d15760962029c67909a1013617d89f080930aec043888b06e9010e1a1859d02590106362874e807f385c70d80bd112e0f9c04780d908ad00f643a8a04807721d44e389628067271c019403786ce1e6a019c863133100366d783b1001900a60478456804b0a1c56d4021942a07cc436400d8e52003200cc003142a286c2cb8509085a134449b82f50bc218ec143401583ae050421e401381c203f2002c72f0d29000e004800310c2286c00288ff115e004c50d800301762834004800511fe2184457814e80272bd421985f8800b286c004800310c202ec284805502de28344f080051436000c0b78010800b2bd45798005124e10cc50c8a130afa1bc448d8037051e126402f831514b900361fc80d4800b276c02740038012000c50d807f0e8d000e0018a0d0012001450d84e90a1216e43358828800b1fbc0018a0d000a002450d850909d219ac4df40059926000c617837f1426199404e80150012273439c8a0d142e00cc0ea8d9b1c2e2ef445e805505a22ac434689db10ea1e7c50d84e90baa14242dc80531c8e1db448d87ff0cd6006c6a480111bae2e9c1da8721158e015c4d189a1001a0cc46ae840f0ade14dc51c80130c8e254c53e872b07f200844c08019000a1b2407d81c9188635943048aa50ece368c3b48a61154e22ec05b8e1b012602c444b80c080430bd450b867908fe020c08083f300c60adc19180f508f5004e50987390012233c046841700261f2404d825113d1005650c8015084a286a00ac009002a23fc50c8003141a21d450d850309d2195200aca19002a109450d4017878626aa00ac0031432283400a85dd03a2049450d84e901e2056402a851109ae0c3408e8678802b01540018a0d142e00cc50c85110e8e002443a89db143613a44c885b9004a048c33584d700361d4c46782f5082213d400b847f02e225f42c58014802f048c01084e900aa005c11d811b07ee0fc413e8291011208b425140158012015450c85110e8e21d44ed89990eba1fbc44f813c800b007c518400380121d1c001807f1435000e001800910ea276c5748a1b0a12000c3e5874713b6002400289c311fe21d450b86550e3a27bc03884e50af626f41c183df0b22107450982930c86223c4cd8930800b286400284251435001600187cb13b600244df871d0af62cfc50940038006))) (q (ReplayFast.packedGroup 6 0xce0348a1480571d3439a401b80362822013ca190002283c50d8503084a139c50d800105d6135a012c9a90e7e00ca00dc5e50fe500364d38773083d00060068a11000228343fb40019412003400080250036009c299822b1436165443080a9141d009e4d7801b801a0094508801b10c6009c04d804f15e62cfc5094027801a006c50480ad141d0096508801b0012283a00dca1b141e28540068a11000207e400d81f703e607d433c80bb089210cc48d401b941e142450a8001003608040ff8679004d006e50a801b1426283c284800d142226a427489cb004a02ac50c40258b42009200dca0f0a1228540068a11000207e4504801b040207fc33c802789d2137200dc8f11352006c507886900d9006e50c8ac710d1003650d8a11000207e4504800d004e285400d8a0d0be200ac2ca822b097e21343138713141e1f4c004402b801a009c00d802b13de283a015ca1114122854473842d0002283c284800909a20bec0fd8b3509b2284c5048a0d0be228443e6800103f213ac4fb80af037a202c102820b0f5214aa00dca09004e2854015800d000207e450780370b2a006a01bc9af001900ae0138a11142a00245074027801a000453881ff0402014c507400d942200040fc8a090056239c0068875006e009c015800d142e000453681f303ea013404d824b103a0172026c027000207d40f98053141d00de50a89db0f9a1bcc50785830d6a02a40c680df1419009e015800d10ea28445048a13034e009c50a89db0f9a24d43e981f10955009e5088a130056003401b8a09034e21d40008a0f009a026c1258041004d01360068037141e000411f80a300b2014a006ca1714220034026804980922852026c40f10462824473800103e607d442b88d90cf20132009c20308b90036509840f142e208c50488e71422000450785090012015450a823f050e05dc05181bf11b2015c4e280671426285c5088a0f00122854000823f0146015c4e2807f1046236402a82870a0a142420781f900ee283c5088009142a01541438505142e1e142848ad7142600ac5048001047e028c02b807f1c2e27146cd8cc1174a1c346218013123a3524558858915520ef429b8177081e208c6eb81f90212011c070863d1aba004426289b513e228e471382fb1c8e134453e800c80ef016411d86790fa202ec3c089cf0f320b044c3808b064d019e50685f100ce0164297823b0cf219b2033c5cd0d361a8444340579046283c02a8509050e06fc282840f14320b34028c01106460ebc0d1400d8136003201fcdaf076220b2015c2f7142200040fc8a09007e01444ed87cd0de6015c35a8a0f052614240158077029101760ab87d080af154c5074051942a154c507403f942200fc0048a0e809b000453681571422282404c8051024222ac36685cc807f28542a98a0e8023036c2d5400f90ea271c04d86670075000650d8011001e276c50488e7141e000401f8a110f9a1d1c00488750de6010405489f501b100fe5078a09001e004428482f714221f343a380090de600ac1e48077039a0a4c0a44001941e2824007801113b628645088747001221d4379844f142600fc507800f142200245048a1911ce21d40368a090022003c5078a11001228643a385030de6239c4ed88750cc200ac2278a13141a1c74000403f815200fa015c00913b6181c40e809f0e3a0604582876e80031d1c4de8a0f001206cc51a856102f6000450c8639019a02fa007c00f1421009621287fe801f0094008800f10ea28244738a15141e013450a8a0f04fe21d44738a1b0056286406785590cc2273a026ca0d0fb217c406c8a1b0aa6113c2bc8a190082026c41380cb00a500ae50d84e9084a14ec40787ff01362a42013ca1b143210941438a1906be009c1668399087500960088a15001e00dc5de8cc11a92324c5d2870d1426199404e83a71412069c43a88e7141e310c143805500262ac43468aa9077a00ac5068c2d0fb2185404280fb1aa22b3407587f70f3a2b0450b8d9b0166286c72385530a12375c6ae8d65009a283c50d8509142a154c1438025084a00fc04d82530196030a026ca1900fe010404d84d105f6235c20883b101ce015a020c05d0f6d00fe50681a710ea239c01e86610cc6118c0f885a4805728545078287034e21d4067803d0056154c02e40379412283c2a9808c801f00fc50a800f006e013404d8040809b004401f800f167e00dc50a8a090132283c52b80671436208c03c40419436283c2bc805900a500de5048a0d142a1fdc3ce8a170d9a02642078a1b10460a04507857900aa2364090400f807e282450a80110082013400780371436019c41180799592283a007c09b0ffe003c50d842f148900de5048109007e02642078a15050201346eb80411b5e239c66080111a922e943868a0f1886113c0ea80550026389c5588097074e033c2c1806700f202941d88d9b192a00dc55483bd0a6e1ca450d8e470af203144ef8823098a03e446c8469024209c40cf8c7d0d9a106c61785cd0c4e18542f3812f152a26ec6a880b30c9e0372067ca1501360efc05d40a58e7e27140728a1705022bdc2078a09143608fc0628221151e078402e86fd09d901e6473858310d214d449089cf14f5019e4738a170c6221a44d48921099a2b1a026c03f142a286c2ce8a3c80832cfc01fccc11a92324c5d2870d1426) (q (ReplayFast.packedGroup 6 0x35200ac003017a002c50d84250552285c4d489050e7e28341708237059a002c50b89a911c221a450d84eb1082140c39f826b0532201c2e2840f00aa0c72009c8691545004600e874d096d003e50d8509125a13440f981f50cf1002e00580110041002e50d800b0032284c39f80110006215443a85a1138e02e4143832d0a7a003c50980031436002c00c873f002221542d080250076080c43a89c701720a1c196853d149a16342c982630056207408180b9050e286c2848ae1047e277c48d80a30cf201bc00b811e801f004c50c400b94260064008800b143614243b680b1086600f2005c01914261cfc00889c710ea286c001800b1b3626a401d8b0f14360aa42848ae1047e24dc00a400b8032284c39f8011138e21d405c82871436000c284802d081e2b8411f89e305f60be400a85a1099e13243d6800f0032004443a8a130e7e271c50d80030a122b8411f840f050e02e401689e305f60be400a85a10f5a13242678c7d02ee05e40638c2d188601fc01a8e1700562e9c40e80fd0c2a002c5258a2f1c4d003e0078a1915b61d2451780950095005650d80c7081e015443a80b9050e18ec11b80a300a60a2c0418059012a23fc0258121087a03bc46b88e10a19002e6a48a130cca324c005800319820e9c616837f1562162455483bd1bae283400c873f143620240118a2b095e006c1b0864f152a0c1431e81da8023286c0018015002100764348ad4802b026403e80b9050e142402a802d081e2b842bc823f00960a5c090867905820afc50f86e3042203a412d401194361424570828713be103c02a8823007e000c50d8287017208fc4ef80370a122b840168a130e7e27140088a1b0a12006401783f505d61db405883ef0572139c21986710cb600e4529801c802330b414380b9005a286c11f8177006a284c00c807f1c2e271441180450a122b840bc80c7081e1cfc0018cc113c60be40208c7d0b42164c32d80151b36009c2078adb0021009e71380268083103c02a80b9050e18ec051805305160254090804b162e0fca01fca1915b60b340284037881e00b419687890f0a1e0405182c10fa20a2c10740359426271439f8a5502aa18f4525402b90ea069c020402190ea286c03e802b0fde23fc33980b91436000c2d0802100a500ae2ce82b48027286c3c485030026244450982f510ad004e50d85a10e3a21d428180b912220bec01580130246233c58988ff0a5d00ae05c81250bba0c3440e852e804f352450986651bae324c1d88daf14360dfc04e83a705c61a3455483bd00462c04027402394fa357451c4013801e00ec4c88012803f009c50d801f0b2e16840048a110b3a282443a80410ce6227c015401f80021544507401b806e0fe454680c1005100260138071009227140008a1b05d6283c4d68e2700aa1424197801b0762103c6ae8daf174a1c345048a1118fa0174332873f00120b8c02f8287008633046eb807f1c2e139c05882b900ae018c52989871b36016c649868d15520ce41988b0107f200fc02d8a110092009c0388a1b081e006c00082eb00ba01fc4e28a0f01621cfc28484e700ae261c58882cf00aa0a1c52489ad0d82294c4ce806305720cbc50480350046007c15083af125228fc1b985d3008e255c47480810b9e0a642e685e313e500fe5068c2d0fb203f44048a2b027e2b844f1803f0ba624a447c808700ea00a202dc0490036284402e8a1b081e00041758a0f004e02c428484e700ae1cfc4e28a53065e08fc5708221151d01260248a091426283c0008a1b081e0bac04c828f16220b1c02a85090036284402e87d900b6230c46c81210d9a192a024ca1b00020bac5078509065e284c5068b390036284403c805c8037283c00d80091421006e50a804900362842024ca151426012450a8a11000201c45078b39142e21a41438a131436103c02a8509063600d442b82eb065e0ca403d8073139e065c4e8899d00c215f42c68064809328345088a1710d228244718a0f050e286c207805500020bac4e889a90c621f643528233103206d40f2829905460fbc0248a3a80cb0194195401b80e2285c01389c514121cfc47180e500362832031ca11004e01c44e2873f0cb5015e21984d68053291c05b8028809328440048a090fb201240008a1711c621a402b89a90c6221740338069052a01dc058821880c31354000401b80360182027c3f9009d018650b89a9004e02ac036841c80b7286c507828713be1424570805500b2103c00080630af22534146806100b610f406440778002286c273859d1412284450b863115e210c421780d711c6021444c405d942a0024507404f8eb200fc02788f900ee115a02bca0911c6006a014c05700ba00a2042c1f903cd008e15c8a770046057423b40799436208c000803510ae103c140809905d601c4013891b139e142402a8079086219c405388d9133a1a44044807a80f30d141a48117051501d603a84c480d328444d48a090c621d34438820d00d101de03b808e80e300045078a1b142200240388a1480ef291c02b4075941217ac363840480c70a04031406d9412285c471863110d61a941198a090fb218c439e806d0dea1e443ba406d9412238c03a837080d328241198a7280cf28243ec84fc806f0ec401b405d9c7e024202bce3f15b1013e7238092809b14dc05040378e4e1caa00ac015141d) (ReplayFast.packedGroup 4 0x28440018a1b141e14240028007152e1db40004007800a01ac0004005800a1d1c0008a0f0012286c3798974800b007c50a4003800a28540018a0e800b283c2a98a1b001a16840028a130016001c50b400d800a284c001800e800f00644348b3f003a1d2c00840058aa60064002800700fe02d450c4007800a00640058a1710d226a40f187b5100221a439f8a1b000e16844598920800f286c4d4800711c2206c03f8a190a061cfc48282a9017a00c40dc884f141a18843c886f710b6097c1558773001a20c44ad84e0800b286c00280190016285c4d4800712e900162a98004800f10cc212887a800b31f400c873f0016285c4d48d991436000c6608869002a16842c9858d0076212c58a801d1b5e10cc2be89c11372286471485031aba0b3459f88ef084216bc0bb800512360bec0094005894212a427c8dd71a92385c50d8a0d185a0aac1bf82e300be0e9c346800715521c94011804d07f200a447c882d0b7a00140d740158016285c00c89a9002a286405584330ffe02e4001800f0032002c50b89a9002a28640558433055223844348a1b000616d42758841002e00cc02c8053014608fa00bc9a90e7e2834170801d13ae274c0558925124623844348903008e1b3c14c88070632))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8040008006000000040000400000000000020008080000010040080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8040008006000000040000400000000000020008080000010040080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8040008006000000040000400000000000020008080000010040080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 42, 52, 79, 87, 101, 154, 174, 205, 206, 219, 234, 243] 0x8040008006000000040000400000000000020008080000010040080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j12.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
